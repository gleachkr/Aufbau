const helpers = @import("../../../tactic/tests/helpers.zig");
const search_helpers = @import("./helpers.zig");
const std = helpers.std;
const search_tactic = search_helpers.search_tactic;
const types = helpers.types;
const source = helpers.source;
const ProofScript = helpers.ProofScript;
const apply = helpers.apply;
const tunables = helpers.tunables;
const miss_mod = search_helpers.miss;
const tactic = @import("../../../tactic/api.zig");
const tunable_chain_mm0 = helpers.tunable_chain_mm0;

fn testParam(name: []const u8, value: u64) ProofScript.SearchParam {
    const zero = ProofScript.Span{ .start = 0, .end = 0 };
    return .{
        .name = name,
        .name_span = zero,
        .value = value,
        .value_span = zero,
        .span = zero,
    };
}

test "search tunables apply valid params and skip invalid ones" {
    var gen = search_tactic.GenerateOptions{};
    const defaults = search_tactic.GenerateOptions{};
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{
        testParam("depth", 8),
        testParam("depth", 0), // below range: skipped
        testParam("nodes", 400), // a conversion? parameter: skipped
        testParam("unknown", 3), // unknown: skipped
        testParam("budget", 12),
    });
    try std.testing.expectEqual(@as(?usize, 8), gen.max_depth);
    try std.testing.expectEqual(defaults.forward, gen.forward);
    try std.testing.expectEqual(
        @as(?u64, 12 * search_tactic.params.ticks_per_budget_unit),
        gen.global_budget,
    );

    // `budget: 0` disables the per-call cap entirely.
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{testParam("budget", 0)});
    try std.testing.expectEqual(@as(?u64, null), gen.global_budget);

    // `cuts: 1` lifts the limits on a passed cut, `cuts: 0` keeps them,
    // and it takes no other value.
    try std.testing.expect(!gen.relaxed);
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{ testParam("cuts", 1), testParam("cuts", 2) });
    try std.testing.expect(gen.relaxed);
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{testParam("cuts", 0)});
    try std.testing.expect(!gen.relaxed);

    // `new: N` is how many new statements in a row forward saturation
    // keeps; `new: 0` is legal and keeps none.
    try std.testing.expectEqual(@as(usize, 10), gen.forward.max_new_in_row);
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{ testParam("new", 1), testParam("new", 65) });
    try std.testing.expectEqual(@as(usize, 1), gen.forward.max_new_in_row);
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{testParam("new", 0)});
    try std.testing.expectEqual(@as(usize, 0), gen.forward.max_new_in_row);
}

test "exact? takes only the budget of the search parameters" {
    var gen = search_tactic.GenerateOptions{};
    const defaults = search_tactic.GenerateOptions{};
    search_tactic.params.apply(&gen, &search_tactic.params.exact_specs, &.{
        testParam("depth", 8),
        testParam("cuts", 1),
        testParam("budget", 5),
    });
    try std.testing.expectEqual(defaults.max_depth, gen.max_depth);
    try std.testing.expectEqual(defaults.relaxed, gen.relaxed);
    try std.testing.expectEqual(
        @as(?u64, 5 * search_tactic.params.ticks_per_budget_unit),
        gen.global_budget,
    );
}

test "search tunables validate names, values, and placeholder kind" {
    try @import("../../../tactics.zig").require("conversion");
    const allocator = std.testing.allocator;
    var tactics = try tactic.Registry.initBuiltin(allocator);
    defer tactics.deinit();

    const issues = try tunables.validateSearchParams(allocator, tactics.find("auto?").?, &.{
        testParam("depth", 8), // valid: no issue
        testParam("depht", 8), // typo
        testParam("depth", 0), // out of range
    });
    defer {
        for (issues) |issue| allocator.free(issue.message);
        allocator.free(issues);
    }
    try std.testing.expectEqual(@as(usize, 2), issues.len);
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            issues[0].message,
            "unknown auto? parameter 'depht'",
        ) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            issues[0].message,
            "depth, budget",
        ) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, issues[1].message, "'depth' must be between") != null,
    );

    // exact? takes a budget and none of auto?'s other parameters.
    const exact = try tunables.validateSearchParams(allocator, tactics.find("exact?").?, &.{
        testParam("budget", 5), // valid: no issue
        testParam("depth", 8),
    });
    defer {
        for (exact) |issue| allocator.free(issue.message);
        allocator.free(exact);
    }
    try std.testing.expectEqual(@as(usize, 1), exact.len);
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            exact[0].message,
            "unknown exact? parameter 'depth'",
        ) != null,
    );

    // conversion? accepts its own parameter set.
    const conv = try tunables.validateSearchParams(allocator, tactics.find("conversion?").?, &.{
        testParam("iters", 32), // valid: no issue
        testParam("depth", 8), // auto?-only name
    });
    defer {
        for (conv) |issue| allocator.free(issue.message);
        allocator.free(conv);
    }
    try std.testing.expectEqual(@as(usize, 1), conv.len);
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            conv[0].message,
            "unknown conversion? parameter 'depth'",
        ) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, conv[0].message, "iters, nodes") != null,
    );
}

fn tunableChainSuggestions(
    arena: *std.heap.ArenaAllocator,
    proof_src: []const u8,
    options: search_tactic.TunedOptions,
) !types.SourceSuggestions {
    const offset = std.mem.indexOf(u8, proof_src, "auto?") orelse
        std.mem.indexOf(u8, proof_src, "exact?") orelse
        return error.MissingNeedle;
    return search_tactic.suggestionsTuned(
        arena.allocator(),
        tunable_chain_mm0,
        proof_src,
        offset,
        options,
    );
}

test "auto? per-call depth parameter narrows one search" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // Default depth finds the two-level chain.
    var found = try tunableChainSuggestions(&arena,
        \\t
        \\----
        \\l1: $ R $ by auto?
    , .{ .generate = .{ .enabled = true } });
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);

    // `(depth: 1)` cuts generation below the chain: the same goal misses,
    // and the detail names the effective depth and suggests raising it.
    var narrowed = try tunableChainSuggestions(&arena,
        \\t
        \\----
        \\l1: $ R $ by auto? (depth: 1)
    , .{ .generate = .{ .enabled = true }, .status_detail = true });
    defer narrowed.deinit();
    try std.testing.expectEqual(@as(usize, 0), narrowed.items.len);
    try std.testing.expectEqual(types.SearchStatus.miss, narrowed.status);
    const detail = narrowed.status_detail orelse
        return error.MissingStatusDetail;
    try std.testing.expect(
        std.mem.indexOf(u8, detail, "no proof found within depth 1") != null,
    );
    // Raising depth spends more of the shared budget, so the budget grows
    // with it (the default ~6.3s rounds up to 7 units).
    try std.testing.expect(
        std.mem.indexOf(u8, detail, "Try 'auto? (depth: 3, budget: 6)'") != null,
    );
    // The retry edit rewrites the placeholder's own parameters.
    const retry = narrowed.retry orelse return error.MissingRetry;
    try std.testing.expectEqualStrings("Retry with depth: 3, budget: 6", retry.title);
    try std.testing.expectEqualStrings("auto? (depth: 3, budget: 6)", retry.replacement);
}

test "auto? retry keeps the parameters it does not raise" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by auto? (budget: 0, depth: 1)
    ;
    var narrowed = try tunableChainSuggestions(
        &arena,
        proof_src,
        .{ .generate = .{ .enabled = true }, .status_detail = true },
    );
    defer narrowed.deinit();
    try std.testing.expectEqual(types.SearchStatus.miss, narrowed.status);
    const retry = narrowed.retry orelse return error.MissingRetry;
    try std.testing.expectEqualStrings(
        "auto? (budget: 0, depth: 3)",
        retry.replacement,
    );
    // The edit covers the keyword through the closing parenthesis.
    try std.testing.expectEqualStrings(
        "auto? (budget: 0, depth: 1)",
        proof_src[retry.replace_span.start..retry.replace_span.end],
    );
}

test "auto? miss detail is opt-in" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // A miss without the flag carries no detail (the bench/programmatic
    // path stays untouched).
    var plain = try tunableChainSuggestions(&arena,
        \\ts
        \\----
        \\l1: $ S $ by auto?
    , .{ .generate = .{ .enabled = true } });
    defer plain.deinit();
    try std.testing.expectEqual(types.SearchStatus.miss, plain.status);
    try std.testing.expectEqual(@as(?[]const u8, null), plain.status_detail);
}

test "exact? miss detail reports pool coverage and suggests auto?" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var miss = try tunableChainSuggestions(&arena,
        \\ts
        \\----
        \\l1: $ S $ by exact?
    , .{ .status_detail = true });
    defer miss.deinit();
    try std.testing.expectEqual(types.SearchStatus.miss, miss.status);
    const detail = miss.status_detail orelse return error.MissingStatusDetail;
    try std.testing.expect(
        std.mem.indexOf(
            u8,
            detail,
            "no rule application closes this goal",
        ) != null,
    );
    try std.testing.expect(
        std.mem.indexOf(u8, detail, "auto? can additionally synthesize") != null,
    );
    // A larger budget cannot help a one-step search that tried every rule.
    try std.testing.expectEqual(@as(?types.SourceSuggestion, null), miss.retry);
}

const unsearched_mm0 =
    \\delimiter $ ( ) $;
    \\--| @hole _wff
    \\provable sort wff;
    \\sort obj;
    \\term im: wff > wff > wff;
    \\infixr im: $->$ prec 25;
    \\term all {x: obj} (p: wff x): wff;
    \\prefix all: $A.$ prec 30;
    \\term P (a b: obj): wff;
    \\term Q: wff;
    \\term R: wff;
    \\def every {.y: obj} (a: obj): wff = $ A. y (P a y) $;
    \\axiom all_intro {x: obj} (p: wff x): $ p $ > $ A. x p $;
    \\axiom all_with {x: obj} (p: wff x): $ Q $ > $ p $ > $ A. x p $;
    \\axiom px (a b: obj): $ P a b $;
    \\axiom rq: $ R -> Q $;
    \\axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
    \\theorem hidden (a: obj): $ every a $;
    \\theorem open: $ Q $;
;

fn unsearchedDetail(arena: *std.heap.ArenaAllocator, proof_src: []const u8, counters: *types.SearchCounters) ![]const u8 {
    var missed = try search_tactic.suggestionsTuned(
        arena.allocator(),
        unsearched_mm0,
        proof_src,
        std.mem.indexOf(u8, proof_src, "auto?") orelse return error.MissingNeedle,
        .{ .generate = .{ .enabled = true }, .status_detail = true, .counters = counters },
    );
    defer missed.deinit();
    try std.testing.expectEqual(types.SearchStatus.miss, missed.status);
    try std.testing.expectEqual(@as(?types.SourceSuggestion, null), missed.retry);
    return try arena.allocator().dupe(u8, missed.status_detail orelse return error.MissingStatusDetail);
}

test "auto? says when a slot's goal holds a variable a definition hides" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // The slot's goal is `P a y`, with the `y` that `every a` hides, and
    // with a hole in a binding the line is not searched whole.
    var counters = types.SearchCounters{};
    const detail = try unsearchedDetail(&arena,
        \\hidden
        \\------
        \\l1: $ every a $ by all_with (p := $ _wff $) [?, auto?]
    , &counters);
    try std.testing.expectEqual(@as(?types.CoreDeclined, .hidden_variable), counters.core_declined);
    try std.testing.expect(std.mem.indexOf(u8, detail, "nothing was searched") != null);
    try std.testing.expect(std.mem.indexOf(u8, detail, "a definition hides") != null);
}

test "auto? says when it searched an open slot by one step only" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // The slot's goal is `?a`, and with a hole in a binding the line is not
    // searched whole.
    var counters = types.SearchCounters{};
    const detail = try unsearchedDetail(&arena,
        \\open
        \\----
        \\l1: $ Q $ by mp (a := $ _wff $) [?, auto?]
    , &counters);
    try std.testing.expectEqual(@as(?types.CoreDeclined, null), counters.core_declined);
    try std.testing.expect(counters.open_slot_alone);
    try std.testing.expect(std.mem.indexOf(u8, detail, "only proofs of one step were tried") != null);
    try std.testing.expect(std.mem.indexOf(u8, detail, "auto? can additionally") == null);
}

test "only a search with no budget gets a default depth limit in the core" {
    try std.testing.expectEqual(@as(?usize, null), (search_tactic.GenerateOptions{}).coreDepth());
    try std.testing.expectEqual(@as(?usize, 3), (search_tactic.GenerateOptions{ .max_depth = 3 }).coreDepth());
    try std.testing.expectEqual(
        @as(?usize, search_tactic.GenerateOptions.default_depth),
        (search_tactic.GenerateOptions{ .global_budget = null }).coreDepth(),
    );
    try std.testing.expectEqual(search_tactic.GenerateOptions.default_depth, (search_tactic.GenerateOptions{}).defaultDepth());
}

test "auto? names the core's depth with no limit when it spends the budget" {
    const counters = types.SearchCounters{
        .work_budget_exhausted = true,
        .core_ran = true,
        .gen_last_depth = 9,
    };
    const detail = (try search_tactic.buildStatusDetail(
        std.testing.allocator,
        "auto?",
        .auto,
        .budget_exhausted,
        &counters,
        .{},
    )) orelse return error.MissingStatusDetail;
    defer std.testing.allocator.free(detail);
    try std.testing.expect(std.mem.indexOf(u8, detail, "ran out at depth 9") != null);
    try std.testing.expect(std.mem.indexOf(u8, detail, "depth 9 of") == null);
}

fn budgetDetail(counters: types.SearchCounters) ![]const u8 {
    const gen = search_tactic.GenerateOptions{
        .max_depth = 6,
        .global_budget = 6 * search_tactic.params.ticks_per_budget_unit,
    };
    return (try search_tactic.buildStatusDetail(
        std.testing.allocator,
        "auto?",
        .auto,
        .budget_exhausted,
        &counters,
        gen,
    )) orelse error.MissingStatusDetail;
}

test "auto? budget truncation names the budget and where it ran out" {
    // The budget ran out in the core at depth 4, after it had lifted its
    // limits on a passed cut. The budget is raised; depth is not, since the
    // core never got near the depth limit.
    const detail = try budgetDetail(.{
        .work_budget_exhausted = true,
        .core_ran = true,
        .core_relaxed = true,
        .gen_last_depth = 4,
        .core_end = .budget,
    });
    defer std.testing.allocator.free(detail);
    try std.testing.expect(std.mem.indexOf(u8, detail, "ran out at depth 4 of 6") != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        detail,
        "the per-call work budget (~6s of work)",
    ) != null);
    try std.testing.expect(std.mem.indexOf(u8, detail, "try 'auto? (budget: 12)'") != null);
    try std.testing.expect(std.mem.indexOf(u8, detail, "depth: 8") == null);
}

test "auto? budget truncation past every core depth suggests more depth" {
    // The core searched depths 1–5 in full, then the budget ran out at
    // the limit.
    const detail = try budgetDetail(.{
        .work_budget_exhausted = true,
        .core_ran = true,
        .core_relaxed = true,
        .gen_last_depth = 6,
        .core_end = .budget,
    });
    defer std.testing.allocator.free(detail);
    try std.testing.expect(std.mem.indexOf(
        u8,
        detail,
        "Every depth below 6 was searched",
    ) != null);
    try std.testing.expect(std.mem.indexOf(
        u8,
        detail,
        "try 'auto? (depth: 8, budget: 12)'",
    ) != null);
}

test "miss retry is null when no parameter can help" {
    const gen = search_tactic.GenerateOptions{};
    // The guards are safety bounds; no parameter raises them, and these
    // searches had already lifted their limits on a passed cut.
    for ([_]types.CoreEnd{ .nesting, .memory }) |end| {
        try std.testing.expectEqual(@as(?miss_mod.Retry, null), miss_mod.retryFor(
            miss_mod.MissReport.of(&.{ .core_ran = true, .core_relaxed = true, .core_end = end }),
            gen,
        ));
    }
    // The memory guard stopped a search under those limits: the search
    // without them is the larger one.
    try std.testing.expectEqual(@as(?miss_mod.Retry, null), miss_mod.retryFor(
        miss_mod.MissReport.of(&.{ .core_ran = true, .core_end = .memory }),
        gen,
    ));
    // The search core never ran (an exact?-style miss).
    try std.testing.expectEqual(@as(?miss_mod.Retry, null), miss_mod.retryFor(
        miss_mod.MissReport.of(&.{ .work_budget_exhausted = true }),
        gen,
    ));
    // A clean miss already at the depth maximum.
    try std.testing.expectEqual(@as(?miss_mod.Retry, null), miss_mod.retryFor(
        miss_mod.MissReport.of(&.{ .core_ran = true, .core_end = .depth_limit, .gen_last_depth = 64 }),
        .{ .max_depth = search_tactic.params.max_depth_value },
    ));
    // Only forward saturation was cut short, and no auto? parameter
    // bounds it.
    try std.testing.expectEqual(@as(?miss_mod.Retry, null), miss_mod.retryFor(
        miss_mod.MissReport.of(&.{ .forward_saturation_exhausted = true, .core_ran = true }),
        gen,
    ));
}

test "miss retries alternate between lifting the limits on a passed cut and raising the budget" {
    const budget_stop = types.SearchCounters{ .work_budget_exhausted = true, .core_ran = true, .core_end = .budget };
    var lifted = budget_stop;
    lifted.core_relaxed = true;

    // The budget stopped the search before it lifted the limits: the same
    // search without them comes first.
    var gen = search_tactic.GenerateOptions{};
    try std.testing.expectEqual(
        @as(?miss_mod.Retry, .{ .cuts = 1 }),
        miss_mod.retryFor(miss_mod.MissReport.of(&budget_stop), gen),
    );
    // So does it when the nesting guard stopped it.
    try std.testing.expectEqual(
        @as(?miss_mod.Retry, .{ .cuts = 1 }),
        miss_mod.retryFor(miss_mod.MissReport.of(&.{ .core_ran = true, .core_end = .nesting }), gen),
    );

    // That search missed too: back under the limits, with the larger
    // budget.
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{testParam("cuts", 1)});
    try std.testing.expectEqual(
        @as(?miss_mod.Retry, .{ .budget = 6, .cuts = 0 }),
        miss_mod.retryFor(miss_mod.MissReport.of(&lifted), gen),
    );

    // So does a search asked to start without them that the budget stopped
    // in the proofs of one step, before the core lifts them: the report
    // never suggests the marker it was given.
    try std.testing.expectEqual(
        @as(?miss_mod.Retry, .{ .budget = 6, .cuts = 0 }),
        miss_mod.retryFor(miss_mod.MissReport.of(&budget_stop), gen),
    );

    // And when that misses, without them at that budget.
    search_tactic.params.apply(&gen, &search_tactic.params.specs, &.{ testParam("cuts", 0), testParam("budget", 6) });
    try std.testing.expectEqual(
        @as(?miss_mod.Retry, .{ .cuts = 1 }),
        miss_mod.retryFor(miss_mod.MissReport.of(&budget_stop), gen),
    );

    // A search that lifted the limits by itself, having run out of
    // alternatives under them, only has its budget raised.
    try std.testing.expectEqual(
        @as(?miss_mod.Retry, .{ .budget = 6 }),
        miss_mod.retryFor(miss_mod.MissReport.of(&lifted), .{}),
    );
}

/// `R` follows from the hypotheses by two modus ponens steps, the inner
/// one on a goal that holds the outer one's cut, and `grow` gives every
/// goal a branch with no end.
const endless_branch_mm0 =
    \\delimiter $ ( ) $;
    \\strict provable sort wff;
    \\term im (a b: wff): wff;
    \\infixr im: $->$ prec 25;
    \\term n (a: wff): wff;
    \\prefix n: $~$ prec 40;
    \\term m (a: wff): wff;
    \\prefix m: $!$ prec 40;
    \\axiom ax_mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
    \\axiom grow (a: wff): $ ~ a $ > $ a $;
    \\axiom mk (a: wff): $ a $ > $ ! a $;
    \\theorem t (P R S: wff): $ P -> ! S -> R $ > $ P $ > $ S $ > $ R $;
;

test "a search that never runs out of alternatives is retried without the limits on a passed cut" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // Every pass is cut short along `grow`'s branch, so the search never
    // lifts the limits by itself, and the budget stops it.
    var counters = types.SearchCounters{};
    var missed = try search_helpers.suggestionsAtNeedle(&arena, endless_branch_mm0,
        \\t
        \\----
        \\l1: $ R $ by auto?
    , "auto?", .{
        .generate = .{ .enabled = true, .global_budget = 20_000_000 },
        .status_detail = true,
        .counters = &counters,
    });
    defer missed.deinit();
    try std.testing.expectEqual(types.SearchStatus.budget_exhausted, missed.status);
    try std.testing.expect(!counters.core_relaxed);
    const detail = missed.status_detail orelse return error.MissingStatusDetail;
    try std.testing.expect(std.mem.indexOf(u8, detail, "try 'auto? (cuts: 1)', which searches without it") != null);
    const retry = missed.retry orelse return error.MissingRetry;
    try std.testing.expectEqualStrings("Retry with cuts: 1", retry.title);
    try std.testing.expectEqualStrings("auto? (cuts: 1)", retry.replacement);

    // Without the limits the proof is two steps deep.
    counters = .{};
    var found = try search_helpers.suggestionsAtNeedle(&arena, endless_branch_mm0,
        \\t
        \\----
        \\l1: $ R $ by auto? (cuts: 1)
    , "auto?", .{
        .generate = .{ .enabled = true, .global_budget = 20_000_000 },
        .counters = &counters,
    });
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    try std.testing.expect(counters.core_relaxed);
}

test "miss retry leaves an uncapped budget uncapped" {
    const retry = miss_mod.retryFor(
        miss_mod.MissReport.of(&.{ .core_ran = true, .core_end = .depth_limit, .gen_last_depth = 6 }),
        .{ .global_budget = null, .max_depth = 6 },
    ) orelse return error.MissingRetry;
    try std.testing.expectEqual(miss_mod.Retry{ .depth = 8 }, retry);
}

test "a search core miss that ran out of alternatives gets no retry" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // No rule concludes `S`, so the core runs out of alternatives at depth
    // 1, with and without the limits on a passed cut, and no limit hid a
    // proof.
    var counters = types.SearchCounters{};
    var missed = try tunableChainSuggestions(&arena,
        \\ts
        \\----
        \\l1: $ S $ by auto?
    , .{
        .generate = .{ .enabled = true },
        .status_detail = true,
        .counters = &counters,
    });
    defer missed.deinit();
    try std.testing.expectEqual(types.SearchStatus.miss, missed.status);
    try std.testing.expectEqual(@as(?types.CoreEnd, .exhausted), counters.core_end);
    const detail = missed.status_detail orelse return error.MissingStatusDetail;
    try std.testing.expect(std.mem.indexOf(u8, detail, "ran out of alternatives at every depth") != null);
    try std.testing.expect(std.mem.indexOf(u8, detail, "Try") == null);
    try std.testing.expectEqual(@as(?types.SourceSuggestion, null), missed.retry);
}

test "a search core miss at the call's depth limit suggests more depth" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // The chain to `R` takes two steps, so depth 1 cuts it short.
    var counters = types.SearchCounters{};
    var narrowed = try tunableChainSuggestions(&arena,
        \\t
        \\----
        \\l1: $ R $ by auto? (depth: 1)
    , .{
        .generate = .{ .enabled = true },
        .status_detail = true,
        .counters = &counters,
    });
    defer narrowed.deinit();
    try std.testing.expectEqual(types.SearchStatus.miss, narrowed.status);
    try std.testing.expectEqual(@as(?types.CoreEnd, .depth_limit), counters.core_end);
    const detail = narrowed.status_detail orelse return error.MissingStatusDetail;
    try std.testing.expect(std.mem.indexOf(u8, detail, "no proof found within depth 1") != null);
    const retry = narrowed.retry orelse return error.MissingRetry;
    try std.testing.expectEqualStrings("auto? (depth: 3, budget: 6)", retry.replacement);
}

test "the search core's nesting guard is reported, with a retry that lifts the limits on a passed cut" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // A guard of no nesting trips at the first premise.
    var counters = types.SearchCounters{};
    var stopped = try tunableChainSuggestions(&arena,
        \\t
        \\----
        \\l1: $ R $ by auto?
    , .{
        .generate = .{ .enabled = true, .guards = .{ .nesting = 0 } },
        .status_detail = true,
        .counters = &counters,
    });
    defer stopped.deinit();
    try std.testing.expectEqual(types.SearchStatus.budget_exhausted, stopped.status);
    try std.testing.expectEqual(@as(?types.CoreEnd, .nesting), counters.core_end);
    const detail = stopped.status_detail orelse return error.MissingStatusDetail;
    try std.testing.expect(std.mem.indexOf(u8, detail, "stopped by the nesting guard at depth 1:") != null);
    // The guard stopped the search before it lifted those limits.
    const retry = stopped.retry orelse return error.MissingRetry;
    try std.testing.expectEqualStrings("auto? (cuts: 1)", retry.replacement);
}

test "an exact? the nesting guard stops reports the stop, not an exhaustive miss" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // `qr` needs `Q`, which no reference states: the guard trips at that
    // premise before the one step is decided.
    var counters = types.SearchCounters{};
    var stopped = try tunableChainSuggestions(&arena,
        \\t
        \\----
        \\l1: $ R $ by exact?
    , .{
        .generate = .{ .guards = .{ .nesting = 0 } },
        .counters = &counters,
    });
    defer stopped.deinit();
    try std.testing.expectEqual(types.SearchStatus.budget_exhausted, stopped.status);
    try std.testing.expect(!stopped.end.exhaustive);
    try std.testing.expectEqual(@as(?types.SearchEnd.Stop, .nesting), stopped.end.stop);
    try std.testing.expect(stopped.cost.searched);
}

/// A chain of rules from `c7` down to `c0`, each a safe step.
const staged_chain_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\term F: wff;
    \\term an (a b: wff): wff;
    \\infixr an: $∧$ prec 35;
    \\term c0: wff;
    \\term c1: wff;
    \\term c2: wff;
    \\term c3: wff;
    \\term c4: wff;
    \\term c5: wff;
    \\term c6: wff;
    \\term c7: wff;
    \\--| @auto eager
    \\axiom ani (a b: wff): $ a $ > $ b $ > $ a ∧ b $;
    \\--| @auto eager
    \\axiom s0: $ c1 $ > $ c0 $;
    \\--| @auto eager
    \\axiom s1: $ c2 $ > $ c1 $;
    \\--| @auto eager
    \\axiom s2: $ c3 $ > $ c2 $;
    \\--| @auto eager
    \\axiom s3: $ c4 $ > $ c3 $;
    \\--| @auto eager
    \\axiom s4: $ c5 $ > $ c4 $;
    \\--| @auto eager
    \\axiom s5: $ c6 $ > $ c5 $;
    \\--| @auto eager
    \\axiom s6: $ c7 $ > $ c6 $;
    \\--| @auto eager
    \\axiom last: $ F $ > $ c7 $;
    \\theorem staged: $ F $ > $ c4 ∧ c0 $;
;

test "a proof taken from memory counts toward the nesting guard" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const proof_src =
        \\staged
        \\----
        \\l1: $ c4 ∧ c0 $ by auto?
    ;
    const offset = std.mem.indexOf(u8, proof_src, "auto?").?;

    // The search of `c4` nests 5 goals deep and that of `c0` as far as
    // `c4`, 5 deep too, where it takes the proof of `c4` it remembers: the
    // proof of `c0` nests 9 deep.
    var counters = types.SearchCounters{};
    var stopped = try search_tactic.suggestionsTuned(arena.allocator(), staged_chain_mm0, proof_src, offset, .{
        .generate = .{ .enabled = true, .guards = .{ .nesting = 5 } },
        .counters = &counters,
    });
    defer stopped.deinit();
    try std.testing.expectEqual(types.SearchStatus.budget_exhausted, stopped.status);
    try std.testing.expectEqual(@as(?types.CoreEnd, .nesting), counters.core_end);

    var found = try search_tactic.suggestionsTuned(arena.allocator(), staged_chain_mm0, proof_src, offset, .{
        .generate = .{ .enabled = true, .guards = .{ .nesting = 9 } },
    });
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
}

test "the search core's memory guard is reported, with no retry" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // A guard of no memory trips at the first goal.
    var counters = types.SearchCounters{};
    var stopped = try tunableChainSuggestions(&arena,
        \\t
        \\----
        \\l1: $ R $ by auto?
    , .{
        .generate = .{ .enabled = true, .guards = .{ .memory = 0 } },
        .status_detail = true,
        .counters = &counters,
    });
    defer stopped.deinit();
    try std.testing.expectEqual(types.SearchStatus.budget_exhausted, stopped.status);
    try std.testing.expectEqual(@as(?types.CoreEnd, .memory), counters.core_end);
    const detail = stopped.status_detail orelse return error.MissingStatusDetail;
    try std.testing.expect(std.mem.indexOf(u8, detail, "stopped by the memory guard at depth 1:") != null);
    try std.testing.expectEqual(@as(?types.SourceSuggestion, null), stopped.retry);
}

/// A chain of `n` safe steps from `c0` up to the hypothesis `F`, for the
/// goal `c0 ∧ c0`.
fn longChain(comptime n: usize) []const u8 {
    comptime {
        @setEvalBranchQuota(1_000_000);
        var text: []const u8 =
            \\delimiter $ ( ) $;
            \\provable sort wff;
            \\term F: wff;
            \\term an (a b: wff): wff;
            \\infixr an: $∧$ prec 35;
            \\--| @auto eager
            \\axiom ani (a b: wff): $ a $ > $ b $ > $ a ∧ b $;
            \\
        ;
        for (0..n) |k| text = text ++ std.fmt.comptimePrint("term c{d}: wff;\n", .{k});
        for (0..n) |k| {
            const above = if (k + 1 == n) "F" else std.fmt.comptimePrint("c{d}", .{k + 1});
            text = text ++ std.fmt.comptimePrint("--| @auto eager\naxiom s{d}: $ {s} $ > $ c{d} $;\n", .{ k, above, k });
        }
        return text ++ "theorem long: $ F $ > $ c0 ∧ c0 $;\n";
    }
}

test "a long proof is remembered without a copy for each goal above it" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const proof_src =
        \\long
        \\----
        \\l1: $ c0 ∧ c0 $ by auto?
    ;
    const offset = std.mem.indexOf(u8, proof_src, "auto?").?;

    // The proof of `c0` is 256 steps one under another, each remembered
    // when its goal is closed. Kept once, with the goals still open they
    // take under 1 MiB when the second `c0` is entered; a copy of each for
    // every goal above it would take over 4 MiB.
    var found = try search_tactic.suggestionsTuned(arena.allocator(), comptime longChain(256), proof_src, offset, .{
        .generate = .{ .enabled = true, .guards = .{ .memory = 2 * 1024 * 1024 } },
    });
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
}

test "the search core's budget stop at the depth limit suggests more depth" {
    const at_limit = try budgetDetail(.{
        .work_budget_exhausted = true,
        .core_ran = true,
        .core_relaxed = true,
        .gen_last_depth = 6,
        .core_end = .budget,
    });
    defer std.testing.allocator.free(at_limit);
    try std.testing.expect(std.mem.indexOf(u8, at_limit, "ran out at depth 6 of 6") != null);
    try std.testing.expect(std.mem.indexOf(u8, at_limit, "Every depth below 6 was searched") != null);
    try std.testing.expect(std.mem.indexOf(u8, at_limit, "try 'auto? (depth: 8, budget: 12)'") != null);

    const before = try budgetDetail(.{
        .work_budget_exhausted = true,
        .core_ran = true,
        .core_relaxed = true,
        .gen_last_depth = 5,
        .core_end = .budget,
    });
    defer std.testing.allocator.free(before);
    try std.testing.expect(std.mem.indexOf(u8, before, "try 'auto? (budget: 12)'") != null);
}

test "searchPlaceholders carries parsed search params" {
    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by auto? (depth: 8)
    ;
    const placeholders = try source.searchPlaceholders(
        std.testing.allocator,
        proof_src,
        null,
    );
    defer {
        for (placeholders) |placeholder| {
            std.testing.allocator.free(placeholder.params);
        }
        std.testing.allocator.free(placeholders);
    }
    try std.testing.expectEqual(@as(usize, 1), placeholders.len);
    try std.testing.expectEqual(@as(usize, 1), placeholders[0].params.len);
    try std.testing.expectEqualStrings(
        "depth",
        placeholders[0].params[0].name,
    );
    try std.testing.expectEqual(@as(u64, 8), placeholders[0].params[0].value);
}

// --- conversion? end-to-end ---------------------------------------------
