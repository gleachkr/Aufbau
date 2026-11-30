const std = @import("std");
const ReclaimingAllocator = @import("../../reclaiming_allocator.zig").ReclaimingAllocator;
const types = @import("./types.zig");
const tunables = @import("./tunables.zig");
const miss = @import("./miss.zig");
const ConversionSearch = @import("./conversion.zig");
const timer = @import("./timer.zig");
const apply_mod = @import("./apply.zig");
const entry = @import("./entry.zig");
const session_mod = @import("./session.zig");
const tactic_mod = @import("./tactic.zig");
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const ProofScript = @import("../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Ref = ProofScript.Ref;
const Span = ProofScript.Span;
const CompilerContext = @import("../context.zig").CompilerContext;
const Check = @import("../check.zig");
const DiagnosticSink = @import("../diagnostic_sink.zig").DiagnosticSink;
const Goal = types.Goal;
const Context = types.Context;
const SourceSuggestion = types.SourceSuggestion;
const SourceSuggestionOptions = types.SourceSuggestionOptions;
const NameExprMap = types.NameExprMap;
const applyWithSession = apply_mod.applyWithSession;
const fixture_mod = @import("./fixture.zig");
const fixtureForSourceTarget = fixture_mod.fixtureForSourceTarget;
const parseGoal = fixture_mod.parseGoal;
const inline_target_mod = @import("./source/inline_target.zig");
const InlineExpectedRef = inline_target_mod.InlineExpectedRef;
const expectedGoalForInlineTarget = inline_target_mod.expectedGoalForInlineTarget;
const placeholders_mod = @import("./source/placeholders.zig");
const open_goal_mod = @import("./source/open_goal.zig");
const OpenGoals = @import("../check/open_goals.zig");
const findSearchLine = placeholders_mod.findSearchLine;
const applicationAtPath = placeholders_mod.applicationAtPath;
const report_mod = @import("./source/report.zig");
const buildConversionDetail = report_mod.buildConversionDetail;
const searchStatus = report_mod.searchStatus;
pub const buildStatusDetail = report_mod.buildStatusDetail;
const land_mod = @import("./source/land.zig");
pub const SourceSuggestions = types.SourceSuggestions;
pub const SearchPlaceholder = placeholders_mod.SearchPlaceholder;
pub const searchPlaceholders = placeholders_mod.searchPlaceholders;
pub const PlaceholderNotice = placeholders_mod.PlaceholderNotice;
pub const placeholderNotices = placeholders_mod.placeholderNotices;

pub fn suggestionsAtSourceOffset(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    offset: usize,
    options: SourceSuggestionOptions,
) !SourceSuggestions {
    const setup_start = timer.nanoTimestamp();
    // One per-call work allocator backs the ENTIRE search: the fixture (the
    // whole compiled environment — parser, env, registry, rule catalog, the
    // view/fresh/freshen maps, sort vars), the theorem context and its clones,
    // the label/checked/scratch/cache scaffolding, and every transient
    // allocation the search machinery makes through `context.allocator` below.
    // None of it escapes — the returned `SourceSuggestions` is deep-copied onto
    // the caller `allocator` at each real return site (`copyOutSuggestions`),
    // and the empty returns own no memory. Because the theorem interner and the
    // def_ops contexts all draw from `work`, the `internAppOwned` ownership
    // contract (shared allocator == interner allocator) holds uniformly.
    // Registered first so LIFO frees it LAST, after the `deinit` calls below
    // that still read through `work`-backed structures.
    //
    // It reuses what the search frees, so freed clones and scratch don't
    // pile up (a bump arena here held them all until the call ended: memory
    // grew with the work, to gigabytes on retried searches), and it releases
    // whatever is still live when the call ends, since the transient state is
    // spread across the parser, diagnostics, def_ops and inference layers and
    // not all of it is freed (the depth corpus once grew to ~20 GiB across
    // theorems from that).
    var work_state = ReclaimingAllocator.init(options.work_allocator orelse allocator);
    defer work_state.deinit();
    const work = work_state.allocator();

    const no_target: SourceSuggestions = .{ .allocator = allocator, .items = &.{} };
    const found = options.block orelse
        try ProofScript.blockTouching(work, proof_src, offset);
    const block = found orelse return no_target;
    const target = try findSearchLine(
        work,
        block,
        offset,
        options.apply_at_offset,
    ) orelse return no_target;
    var fixture = try fixtureForSourceTarget(
        work,
        mm0_src,
        proof_src,
        target,
        options.known_bodies,
        options.tactics,
    );
    var sink = DiagnosticSink.init(mm0_src, proof_src);
    var compiler = CompilerContext.init(mm0_src, proof_src, .none, &sink);
    // A result is checked in the whole line, where another placeholder may
    // still stand: the checker admits it as the goal it fills.
    compiler.allow_search_placeholders = true;

    var theorem = TheoremContext.init(work);
    defer theorem.deinit();
    try theorem.seedAssertion(fixture.assertion);

    const target_line = target.block.lines[target.line_index];
    const target_application = applicationAtPath(
        target_line.application,
        target.path,
    ) orelse return .{ .allocator = allocator, .items = &.{} };
    const is_open_goal = !options.apply_at_offset and
        ProofScript.isOpenGoalRuleName(target_application.rule_name);

    // Replay the lines before the target through the checker's own walk, so
    // the search plans against the context the checker builds. An
    // incomplete line ends the context, as in the analysis. A line the
    // checker rejects blocks a search, whose proof must not rest on it; an
    // open goal's actions only outline more of the proof, so for them the
    // line stands as written and the walk goes on, as in the analysis.
    const no_rules = std.StringHashMap(void).init(work);
    if (is_open_goal) compiler.keep_checking = .{ .invalid_rules = &no_rules };
    var walk = try Check.LineWalk.init(
        &compiler,
        work,
        &fixture.theory,
        fixture.assertion,
        target.block.lines,
        &theorem,
    );
    defer walk.deinit();
    try walk.solveUnknowns(try theorem.internParsedExpr(fixture.assertion.concl));
    for (target.block.lines[0..target.line_index]) |line| {
        const next = walk.step(line) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return .{
                .allocator = allocator,
                .items = &.{},
                .blocked_by = line.label_span,
            },
        };
        if (next == .stop) break;
    }
    // Only the replay goes past failures; the probes check as a search does.
    compiler.keep_checking = null;
    const theorem_vars = &walk.theorem_vars;

    const context = fixture_mod.searchContext(
        work,
        &fixture,
        &walk.labels,
        &walk.checked,
        &walk.diag_scratch,
        &walk.rule_unify_cache,
    );
    const line_goal = try boundGoal(&walk, try parseGoal(
        &fixture,
        &theorem,
        theorem_vars,
        target_line.assertion.text,
    ));

    // The catchment span for this target: any cursor offset within it resolves
    // to the same placeholder (mirrors `findSearchLine`'s match — the whole line
    // for a top-level placeholder, the nested application for an inline one).
    const match_span = if (target.path.len == 0)
        target_line.span
    else
        target_application.span;
    const target_kind: SourceSuggestions.TargetKind =
        if (is_open_goal) .open_goal else .search;

    // Everything from here on is the warm search, rendering included.
    const clock: Clock = .{
        .setup_ns = timer.elapsedSince(setup_start),
        .search_start = timer.nanoTimestamp(),
    };

    var inline_expectation: ?InlineExpectedRef = null;
    defer if (inline_expectation) |*expected| expected.deinit();
    if (target.path.len != 0) {
        inline_expectation = try expectedGoalForInlineTarget(
            &compiler,
            &context,
            target_line,
            line_goal,
            target.path,
            &theorem,
            theorem_vars,
        ) orelse {
            return .{
                .allocator = allocator,
                .items = &.{},
                .target_span = match_span,
                .target_kind = target_kind,
            };
        };
    }

    const search_goal = if (inline_expectation) |expected|
        Goal{ .implicit_whole_conclusion = expected.query }
    else
        line_goal;

    if (!options.apply_at_offset and
        ProofScript.isSearchPlaceholderRuleName(target_application.rule_name))
    {
        // The table the theory's directives were read with.
        const registry = fixture.theory.provider_states.registry;
        // A marker that names no tactic is not a search target; the
        // placeholder notices report it.
        const tactic = registry.find(target_application.rule_name) orelse
            return no_target;
        var site: Site = .{
            .work = work,
            .mm0_src = mm0_src,
            .proof_src = proof_src,
            .options = options,
            .params = try markerParams(work, options.param_defaults, target_application),
            .compiler = &compiler,
            .context = &context,
            .theorem = &theorem,
            .theorem_vars = theorem_vars,
            .walk = &walk,
            .block = target.block,
            .line = target_line,
            .path = target.path,
            .marker = target_application,
            .line_goal = line_goal,
            .goal = search_goal,
            .inline_expectation = inline_expectation,
            .match_span = match_span,
        };
        // The tactic finds proofs; the framework checks them and builds
        // the edits.
        const outcome = try tactic.run(tactic.ctx, &site);
        return try clock.finish(allocator, try land_mod.land(&site, outcome));
    }

    // What is left is the editor's own: the rules an open goal or a rule
    // name's goal matches. No tactic runs.
    var local_counters = types.SearchCounters{};
    const counters = options.counters orelse &local_counters;
    var session = session_mod.SearchSession.init(&context, .{ .counters = counters });
    // No `session.deinit()`: the session, its rule and reference indexes and
    // the query-shape cache all live in `work`, which is freed whole on
    // return.

    if (inline_expectation) |expected| {
        if (expected.has_placeholder) {
            return .{
                .allocator = allocator,
                .items = &.{},
                .target_span = match_span,
                .target_kind = target_kind,
            };
        }
    }

    var budget: SearchBudget = undefined;
    budget.init(&compiler, options.work_budget);

    if (is_open_goal) {
        // An inline open goal whose position fixes only part of its goal
        // returned above, so this one is concrete: it is probed as the
        // statement it is, which lets a rule leave premise binders open, as
        // on a line.
        const goal: Goal = if (inline_expectation) |expected|
            .{ .concrete = expected.query }
        else
            search_goal;
        const empty: SourceSuggestions = .{
            .allocator = work,
            .items = &.{},
            .target_span = match_span,
            .target_kind = target_kind,
        };
        // A `?` with bindings is malformed; its error is the only thing to fix.
        if (OpenGoals.hasBindings(target_application)) return try clock.finish(allocator, empty);
        // Every rule the goal matches is ranked by what the facts close, so
        // none is cut before the ranking, unless the budget runs out first.
        var results = try applyWithSession(
            &compiler,
            &session,
            goal,
            &theorem,
            theorem_vars,
            .{
                .max_results = null,
                .counters = counters,
                .budget = budget.get(),
                .premises = if (target_application.refs.len == 0) null else target_application.refs,
            },
        );
        defer results.deinit();
        counters.work_budget_exhausted = budget.exhausted();
        var suggestions = empty;
        suggestions.items = try open_goal_mod.actions(work, .{
            .proof_src = proof_src,
            .block_lines = target.block.lines,
            .line_index = target.line_index,
            .marker = target_application,
            .top_level = target.path.len == 0,
            .context = &context,
            .theorem = &theorem,
        }, results.candidates, line_goal);
        return try clock.finish(allocator, suggestions);
    }

    // What is left is an ordinary rule name under the cursor
    // (`apply_at_offset`): the rules whose conclusion matches its goal, each
    // as its bare name.
    std.debug.assert(options.apply_at_offset);
    var results = try applyWithSession(
        &compiler,
        &session,
        search_goal,
        &theorem,
        theorem_vars,
        .{
            .max_results = options.max_results,
            .counters = counters,
            .budget = budget.get(),
        },
    );
    defer results.deinit();
    const items = try work.alloc(SourceSuggestion, results.candidates.len);
    for (results.candidates, items) |candidate, *item| {
        item.* = .{
            .title = candidate.rule_name,
            .replacement = candidate.rule_name,
            .replace_span = target_application.span,
        };
    }
    return try clock.finish(allocator, .{
        .allocator = work,
        .items = items,
        .target_span = match_span,
    });
}

/// The wall time of one call: its setup, and its search from there.
const Clock = struct {
    setup_ns: u64,
    search_start: i128,

    /// `result`, which lives on the work allocator, as the caller's own
    /// copy with the call's times.
    fn finish(
        self: Clock,
        allocator: std.mem.Allocator,
        result: SourceSuggestions,
    ) !SourceSuggestions {
        var timed = result;
        timed.cost.setup_ns = self.setup_ns;
        timed.cost.search_ns = timer.elapsedSince(self.search_start);
        return try copyOutSuggestions(allocator, timed);
    }
};

/// The parameters `marker` runs with: the host's defaults for its tactic,
/// then its own.
fn markerParams(
    allocator: std.mem.Allocator,
    defaults: []const types.ParamDefault,
    marker: RuleApplication,
) ![]const ProofScript.SearchParam {
    var params = std.ArrayListUnmanaged(ProofScript.SearchParam).empty;
    for (defaults) |default| {
        if (!std.mem.eql(u8, default.tactic, marker.rule_name)) continue;
        try params.append(allocator, default.param);
    }
    if (params.items.len == 0) return marker.search_params;
    try params.appendSlice(allocator, marker.search_params);
    return params.items;
}

/// `suggestionsAtSourceOffset` with the search provider's own options set:
/// the entry for the bench and the search tests, which tune and observe
/// the core search itself.
pub fn suggestionsTuned(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    offset: usize,
    options: types.TunedOptions,
) !SourceSuggestions {
    var config: types.CoreConfig = .{
        .generate = options.generate,
        .counters = options.counters,
    };
    const providers = @import("./providers.zig");
    var registry = try tactic_mod.Registry.init(allocator, &.{
        providers.search(&config),
        providers.conversion,
    });
    defer registry.deinit();
    const suggestions = try suggestionsAtSourceOffset(allocator, mm0_src, proof_src, offset, .{
        .max_results = options.max_results,
        .apply_at_offset = options.apply_at_offset,
        .tactic_result_limit = options.tactic_result_limit,
        .tactics = &registry,
        .work_budget = options.generate.global_budget,
        .counters = options.counters,
        .status_detail = options.status_detail,
        .work_allocator = options.work_allocator,
        .block = options.block,
        .known_bodies = options.known_bodies,
    });
    if (options.counters) |counters| {
        counters.cold_setup_ns += suggestions.cost.setup_ns;
        counters.warm_search_ns += suggestions.cost.search_ns;
        counters.trim_ns += suggestions.cost.trim_ns;
        counters.untrimmed += suggestions.cost.untrimmed;
    }
    return suggestions;
}

/// The call a tactic runs in: the marker under the cursor, its goal, and
/// the theory, theorem and proof block the framework built around it.
/// Everything lives on `work`, which is freed when the call returns.
pub const Site = struct {
    work: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    options: SourceSuggestionOptions,
    /// The marker's parameters after the host's defaults for its tactic,
    /// so that a later entry wins. Not validated: a tactic skips those it
    /// does not accept (the placeholder notices report them).
    params: []const ProofScript.SearchParam,
    compiler: *CompilerContext,
    context: *const Context,
    theorem: *TheoremContext,
    theorem_vars: *const NameExprMap,
    /// The checker's walk of the block, stopped before the marker's line.
    walk: *Check.LineWalk,
    /// The proof block of the marker's line, and that line.
    block: ProofScript.ProofBlock,
    line: ProofScript.ProofLine,
    /// The path to the marker inside the line's application; empty when
    /// the marker justifies the line.
    path: []const usize,
    marker: RuleApplication,
    /// The line's goal, and the marker's own: the line's, or what its slot
    /// in the line's application expects.
    line_goal: Goal,
    goal: Goal,
    inline_expectation: ?InlineExpectedRef,
    /// The span in which any offset resolves to this marker.
    match_span: Span,

    /// The most proofs the host takes. A tactic may stop looking there.
    pub fn maxResults(self: *const Site) usize {
        const limit = self.options.tactic_result_limit orelse return self.options.max_results;
        return @min(self.options.max_results, limit);
    }
};

pub const CoreMode = enum { exact, auto };

/// What one core search runs with: the provider's settings with the
/// marker's parameters applied.
const CoreCall = struct {
    generate: types.GenerateOptions,
    counters: *types.SearchCounters,
};

/// `exact?` and `auto?`: the search core on the marker's goal. `auto?`
/// finds the one-step proofs `exact?` would too.
pub fn runCoreSearch(
    site: *Site,
    mode: CoreMode,
    config: *const types.CoreConfig,
) !tactic_mod.Outcome {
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
    if (is_auto) tunables.applySearchParams(&call.generate, site.params);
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

    var fragments: std.ArrayListUnmanaged(tactic_mod.Fragment) = .empty;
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
    var outcome: tactic_mod.Outcome = .{
        .fragments = fragments.items,
        .miss = searchStatus(0, counters),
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
    fragments: *std.ArrayListUnmanaged(tactic_mod.Fragment),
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
    fragments: *std.ArrayListUnmanaged(tactic_mod.Fragment),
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
    fragments: *std.ArrayListUnmanaged(tactic_mod.Fragment),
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
        const application = try land_mod.applicationWithReplacedRef(
            work,
            site.line.application,
            site.path,
            ref,
        );
        if (!try land_mod.validateReplacementApplication(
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

/// `conversion?`: the e-graph engine on a top-level line with a concrete
/// goal.
pub fn runConversion(site: *Site) !tactic_mod.Outcome {
    const work = site.work;
    // A slot whose goal still has unknowns, like every inline slot, has no
    // conversion.
    if (site.inline_expectation) |expected| {
        if (expected.has_placeholder) return .{};
    }
    // Top-level lines only: the chain found is one that ends in the line's
    // own statement.
    if (site.path.len != 0) return .{};
    var conv_options = ConversionSearch.Options{};
    tunables.applyConversionParams(
        &conv_options,
        site.params,
    );
    const goal_expr: ?ExprId = switch (site.line_goal) {
        .concrete => |expr| expr,
        else => null,
    };
    var conv_result = ConversionSearch.Result{};
    if (goal_expr) |expr| {
        conv_result = try ConversionSearch.run(
            work,
            site.context,
            site.theorem,
            expr,
            site.block.lines,
            site.line,
            conv_options,
        );
    }
    var outcome: tactic_mod.Outcome = .{
        .miss = switch (conv_result.stats.outcome) {
            // A saturated miss is a forced negative ONLY without
            // `@compute` rules (the directed fold reduces each redex
            // once in one order, so its fixpoint certifies nothing)
            // and with an exact alpha pass (the pairing filter is
            // approximate only when it actually resolved a comparison
            // conservatively — `alpha_filter_skips` counts those in
            // the final pass; merely enrolling an alpha rule does not
            // weaken a miss).
            .saturated => if (conv_result.compute_rule_count != 0 or
                conv_result.stats.alpha_filter_skips != 0)
                types.SearchStatus.budget_exhausted
            else
                types.SearchStatus.miss,
            .iteration_capped,
            .node_capped,
            .budget_fixpoint,
            => .budget_exhausted,
        },
    };
    if (conv_result.fragment) |fragment| {
        const fragments = try work.alloc(tactic_mod.Fragment, 1);
        fragments[0] = fragment;
        // A null `via` is the equation-goal path: the chain joins the
        // goal's own sides, no reference is cited.
        fragments[0].title = if (conv_result.via) |via|
            try std.fmt.allocPrint(work, "conversion from {s}", .{via})
        else
            "conversion joining the goal's sides";
        outcome.fragments = fragments;
        // The chain was found, so its search has nothing to report should
        // it not check.
        outcome.miss = .miss;
    } else if (site.options.status_detail) {
        outcome.detail = try buildConversionDetail(
            work,
            conv_result,
            conv_options,
            goal_expr != null,
        );
    }
    return outcome;
}

/// `goal` with the named unknowns the walk bound written as their values,
/// as the checker reads the line.
fn boundGoal(walk: *Check.LineWalk, goal: Goal) !Goal {
    const surface = switch (goal) {
        .holey => |surface| surface,
        .concrete, .implicit_whole_conclusion => return goal,
    };
    return switch (try walk.writeBoundUnknowns(.{ .holey = surface })) {
        .concrete => |expr| .{ .concrete = expr },
        .holey => |written| .{ .holey = written },
    };
}

/// The work budget of one search (none when `limit` is null), installed as
/// the compiler's for as long as it stands.
const SearchBudget = struct {
    compiler: *CompilerContext,
    budget: ?types.GlobalBudget,

    /// In place: `compiler.work_budget` points into `self`.
    fn init(self: *SearchBudget, compiler: *CompilerContext, limit: ?u64) void {
        self.* = .{
            .compiler = compiler,
            .budget = if (limit) |l| types.GlobalBudget.init(l) else null,
        };
        if (self.budget) |*budget| compiler.work_budget = budget.workBudget();
    }

    fn deinit(self: *SearchBudget) void {
        self.compiler.work_budget = null;
    }

    fn get(self: *SearchBudget) ?*types.GlobalBudget {
        return if (self.budget) |*budget| budget else null;
    }

    fn exhausted(self: *const SearchBudget) bool {
        return if (self.budget) |budget| budget.exhausted else false;
    }
};

/// Deep-copy `src` (built on the per-call work allocator) onto `allocator`, the
/// caller's allocator, so the result survives the work allocator's release. Only the
/// title/replacement strings are heap-owned; spans are values. On failure every
/// partial allocation is unwound so nothing leaks.
pub fn copyOutSuggestions(
    allocator: std.mem.Allocator,
    src: SourceSuggestions,
) !SourceSuggestions {
    const items = try allocator.alloc(SourceSuggestion, src.items.len);
    errdefer allocator.free(items);
    var filled: usize = 0;
    errdefer for (items[0..filled]) |item| {
        allocator.free(item.title);
        allocator.free(item.replacement);
    };
    for (src.items, 0..) |item, idx| {
        const title = try allocator.dupe(u8, item.title);
        errdefer allocator.free(title);
        const replacement = try allocator.dupe(u8, item.replacement);
        items[idx] = .{
            .title = title,
            .replacement = replacement,
            .replace_span = item.replace_span,
            .cursor = item.cursor,
        };
        filled = idx + 1;
    }
    const status_detail: ?[]const u8 = if (src.status_detail) |detail|
        try allocator.dupe(u8, detail)
    else
        null;
    errdefer if (status_detail) |detail| allocator.free(detail);
    var retry: ?SourceSuggestion = null;
    if (src.retry) |item| {
        const title = try allocator.dupe(u8, item.title);
        errdefer allocator.free(title);
        retry = .{
            .title = title,
            .replacement = try allocator.dupe(u8, item.replacement),
            .replace_span = item.replace_span,
        };
    }
    return .{
        .allocator = allocator,
        .items = items,
        .target_span = src.target_span,
        .status = src.status,
        .status_detail = status_detail,
        .retry = retry,
        .target_kind = src.target_kind,
        .cost = src.cost,
    };
}
