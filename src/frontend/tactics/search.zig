//! The search provider: `exact?` and `auto?`, on the search core
//! (`search/core/`), and the `@auto` directive that says how they may use a
//! rule.

const std = @import("std");
const tactic = @import("../tactic/api.zig");
const types = @import("../tactic/types.zig");
const source = @import("../tactic/source.zig");
const land = @import("../tactic/source/land.zig");
const session_mod = @import("../tactic/session.zig");
const InlineExpectedRef = @import("../tactic/source/inline_target.zig").InlineExpectedRef;
const ProofScript = @import("../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const entry = @import("./search/entry.zig");
const report = @import("./search/report.zig");
const Goal = types.Goal;
const Site = tactic.Site;
const SearchBudget = source.SearchBudget;

pub const auto_rules = @import("./search/auto_rules.zig");
pub const miss = @import("./search/miss.zig");
pub const params = @import("./search/params.zig");
const option_types = @import("./search/options.zig");
pub const GenerateOptions = option_types.GenerateOptions;
pub const CoreConfig = option_types.CoreConfig;
pub const TunedOptions = option_types.TunedOptions;
pub const buildStatusDetail = report.buildStatusDetail;

/// The provider. `config` is the host's settings for it, which must
/// outlive the registry; null takes the defaults.
pub fn provider(config: ?*CoreConfig) tactic.Provider {
    return .{ .name = "search", .ctx = config, .register = register };
}

fn register(registry: *tactic.Registry, ctx: ?*anyopaque) tactic.RegisterError!void {
    try registry.addState(&auto_rules.AutoRules.state_spec);
    try registry.addDirective(auto_rules.directive);
    try registry.add(.{
        .marker = "auto?",
        .summary = "search: multi-step proof",
        .doc =
        \\Search for a proof of this goal, synthesizing intermediate steps.
        \\
        \\The most capable and the most expensive of the placeholders. Bounded
        \\by a work budget, so it gives up rather than running forever.
        ,
        .params = &params.specs,
        .ctx = ctx,
        .run = runAuto,
    });
    try registry.add(.{
        .marker = "exact?",
        .summary = "search: one step from what is in reach",
        .doc =
        \\Close the goal with a single rule whose hypotheses are all discharged
        \\by the hypotheses (`#1`, `#2`, …) and earlier lines already in scope.
        \\
        \\Fast, and its answer is unambiguous. It invents no intermediate steps.
        ,
        .ctx = ctx,
        .run = runExact,
    });
}

const default_config: CoreConfig = .{};

fn coreConfig(ctx: ?*anyopaque) *const CoreConfig {
    const config: *CoreConfig = @ptrCast(@alignCast(ctx orelse return &default_config));
    return config;
}

fn runAuto(ctx: ?*anyopaque, site: *tactic.Site) anyerror!tactic.Outcome {
    return runCoreSearch(site, .auto, coreConfig(ctx));
}

fn runExact(ctx: ?*anyopaque, site: *tactic.Site) anyerror!tactic.Outcome {
    return runCoreSearch(site, .exact, coreConfig(ctx));
}

/// `suggestionsAtSourceOffset` with the search provider's own options set:
/// the entry for the bench and the search tests, which tune and observe
/// the core search itself.
pub fn suggestionsTuned(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    offset: usize,
    tuned: TunedOptions,
) !types.SourceSuggestions {
    var config: CoreConfig = .{
        .generate = tuned.generate,
        .counters = tuned.counters,
    };
    // The providers compiled in, with this one configured.
    var providers = @import("../tactics.zig").all;
    for (&providers) |*each| {
        if (std.mem.eql(u8, each.name, "search")) each.* = provider(&config);
    }
    var registry = try tactic.Registry.init(allocator, &providers);
    defer registry.deinit();
    const suggestions = try source.suggestionsAtSourceOffset(allocator, mm0_src, proof_src, offset, .{
        .max_results = tuned.max_results,
        .apply_at_offset = tuned.apply_at_offset,
        .tactic_result_limit = tuned.tactic_result_limit,
        .tactics = &registry,
        .work_budget = tuned.generate.global_budget,
        .counters = tuned.counters,
        .status_detail = tuned.status_detail,
        .work_allocator = tuned.work_allocator,
        .block = tuned.block,
        .known_bodies = tuned.known_bodies,
    });
    if (tuned.counters) |counters| {
        counters.cold_setup_ns += suggestions.cost.setup_ns;
        counters.warm_search_ns += suggestions.cost.search_ns;
        counters.trim_ns += suggestions.cost.trim_ns;
        counters.untrimmed += suggestions.cost.untrimmed;
    }
    return suggestions;
}

pub const CoreMode = enum { exact, auto };

/// What one core search runs with: the provider's settings with the
/// marker's parameters applied.
const CoreCall = struct {
    generate: GenerateOptions,
    counters: *types.SearchCounters,
};

/// `exact?` and `auto?`: the search core on the marker's goal. `auto?`
/// finds the one-step proofs `exact?` would too.
pub fn runCoreSearch(
    site: *Site,
    mode: CoreMode,
    config: *const CoreConfig,
) !tactic.Outcome {
    const work = site.work;
    const is_auto = mode == .auto;
    // The miss status is derived from the counters' exhaustion flags, so
    // the search counts into a local block when the provider was given
    // none. Search behavior never depends on the counters (they are
    // observe-only). `collect` times candidates, which only the detail
    // string reports; it stays off unless the host asked for it.
    var local_counters = types.SearchCounters{ .collect = site.options.status_detail };
    var call: CoreCall = .{
        .generate = config.generate,
        .counters = config.counters orelse &local_counters,
    };
    const counters = call.counters;
    // Per-call tunables (`auto? (depth: 8)`): overlay the valid parameters
    // onto this one call's generation options. Invalid entries are skipped
    // here — the placeholder notices report them — so a typo never
    // silently changes or blocks the search.
    if (is_auto) params.apply(&call.generate, site.params);
    var session = session_mod.SearchSession.init(site.context, .{
        .counters = counters,
        .query_shape_cache = call.generate.shape_cache,
    });
    // No `session.deinit()`, and no `deinit` of what the search returns:
    // the session, its rule and reference indexes, the query-shape cache
    // and the proofs found all live in `work`, which is freed whole when
    // the call returns. Walking the cached shape trees to free them node
    // by node first cost about 1.5% of a search (#446).
    var budget: SearchBudget = undefined;
    budget.init(site.compiler, call.generate.global_budget);
    defer budget.deinit();

    var fragments: std.ArrayListUnmanaged(tactic.Fragment) = .empty;
    if (site.path.len != 0) {
        try inlineFragments(site, &session, &budget, is_auto, call, &fragments);
    } else {
        const found = if (is_auto and call.generate.enabled)
            try entry.generateTopLevel(
                site.compiler,
                &session,
                site.line_goal,
                site.theorem,
                site.theorem_vars,
                call.generate,
                budget.get(),
            )
        else
            try entry.exactTopLevel(
                site.compiler,
                &session,
                site.line_goal,
                site.theorem,
                site.theorem_vars,
                call.generate.stack_guard_bytes,
                budget.get(),
            );
        try appendApplications(work, &fragments, found.applications);
    }

    counters.work_budget_exhausted = budget.exhausted();
    var outcome: tactic.Outcome = .{
        .fragments = fragments.items,
        .miss = report.searchStatus(0, counters),
        .cost = .{
            .ticks = if (counters.core_ran) types.weightedTicks(
                counters.gen_work_ticks,
                counters.gen_sym_ticks,
                counters.gen_walk_ticks,
                counters.full_try_candidate_calls,
                counters.gen_core_ticks,
            ) else 0,
            .candidates = counters.full_try_candidate_calls,
            .searched = counters.core_ran,
            .depth = counters.gen_last_depth,
        },
    };
    // What a miss reports. Built with fragments in hand too: none of them
    // may check.
    if (site.options.status_detail) {
        outcome.detail = try buildStatusDetail(
            work,
            site.marker.rule_name,
            is_auto,
            outcome.miss,
            counters,
            call.generate,
        );
        if (is_auto) {
            if (miss.retryFor(miss.MissReport.of(counters), call.generate)) |retry| {
                outcome.retry = try retry.params(work);
            }
        }
    }
    return outcome;
}

fn appendApplications(
    allocator: std.mem.Allocator,
    fragments: *std.ArrayListUnmanaged(tactic.Fragment),
    applications: []const RuleApplication,
) !void {
    try fragments.ensureUnusedCapacity(allocator, applications.len);
    for (applications) |application| {
        fragments.appendAssumeCapacity(.{ .by = .{ .application = application } });
    }
}

/// The proofs of a marker in a slot of its line's application: the facts
/// that fill the slot as they stand, then the search core's.
fn inlineFragments(
    site: *Site,
    session: *session_mod.SearchSession,
    budget: *SearchBudget,
    is_auto: bool,
    call: CoreCall,
    fragments: *std.ArrayListUnmanaged(tactic.Fragment),
) !void {
    // An inline marker is searched only with its slot's expectation.
    const expected = site.inline_expectation.?;
    const max_results = site.maxResults();
    try appendDirectRefs(site, session, budget, call.counters, expected, max_results, fragments);
    if (fragments.items.len >= max_results) return;

    // `auto?` in a slot generates as on a line, which finds the one-step
    // proofs too, but only when the slot goal is fully concrete. An open
    // slot goal (an undetermined rule argument) would reach
    // `generateTopLevel` as a meta-bearing expected ref; only a top-level
    // holey line is searched that way today (its holes become witness
    // variables of the search core), so an open inline slot stays
    // exact-only. See
    // docs/design_notes/inline_auto_open_slot_existential_gap.md.
    const found = if (is_auto and call.generate.enabled and !expected.has_placeholder)
        try entry.generateTopLevel(
            site.compiler,
            session,
            Goal{ .concrete = expected.query },
            site.theorem,
            site.theorem_vars,
            call.generate,
            budget.get(),
        )
    else
        try entry.exactTopLevel(
            site.compiler,
            session,
            site.goal,
            site.theorem,
            site.theorem_vars,
            call.generate.stack_guard_bytes,
            budget.get(),
        );
    try appendApplications(site.work, fragments, found.applications);
}

/// The pool refs that fill an inline slot directly, at most `max_results`.
/// Which of the candidates fit is found by checking each, so each check is
/// part of the search and spends from its budget.
fn appendDirectRefs(
    site: *Site,
    session: *session_mod.SearchSession,
    budget: *SearchBudget,
    counters: *types.SearchCounters,
    expected: InlineExpectedRef,
    max_results: usize,
    fragments: *std.ArrayListUnmanaged(tactic.Fragment),
) !void {
    const work = site.work;
    const ref_index = try session.getRefIndex(site.theorem, counters);
    const rule = &site.context.env.rules.items[expected.rule_id];
    if (expected.child_index >= rule.hyps.len) return;
    var lookup = try ref_index.lookupTemplate(
        site.theorem,
        rule.hyps[expected.child_index],
        rule.args,
        expected.bindings,
        counters,
    );
    defer lookup.deinit();
    for (lookup.indices) |pool_index| {
        if (fragments.items.len >= max_results) return;
        if (budget.get()) |search| search.spendCandidate() catch return;
        const ref = ref_index.entries[pool_index].ref orelse continue;
        const application = try land.applicationWithReplacedRef(
            work,
            site.line.application,
            site.path,
            ref,
        );
        if (!try land.validateReplacementApplication(
            site.compiler,
            site.context,
            application,
            site.line,
            site.line_goal,
            site.theorem,
            site.theorem_vars,
        )) continue;
        try fragments.append(work, .{ .by = ref });
    }
}
