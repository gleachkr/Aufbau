const std = @import("std");
const ReclaimingAllocator = @import("../reclaiming_allocator.zig").ReclaimingAllocator;
const types = @import("./types.zig");
const timer = @import("./timer.zig");
const apply_mod = @import("./apply.zig");
const session_mod = @import("./session.zig");
const TheoremContext = @import("../expr.zig").TheoremContext;
const WorkBudget = @import("../expr.zig").WorkBudget;
const ProofScript = @import("../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Span = ProofScript.Span;
const CompilerContext = @import("../compiler/context.zig").CompilerContext;
const Check = @import("../compiler/check.zig");
const DiagnosticSink = @import("../compiler/diagnostic_sink.zig").DiagnosticSink;
const Goal = types.Goal;
const Context = types.Context;
const SourceSuggestion = types.SourceSuggestion;
const SourceSuggestionOptions = types.SourceSuggestionOptions;
const NameExprMap = types.NameExprMap;
const applyWithSession = apply_mod.applyWithSession;
const fixture_mod = @import("./fixture.zig");
const Analyze = @import("../compiler/pipeline/analyze.zig");
const fixtureForSourceTarget = fixture_mod.fixtureForSourceTarget;
const parseGoal = fixture_mod.parseGoal;
const inline_target_mod = @import("./source/inline_target.zig");
const ProofFit = @import("./source/proof_fit.zig").Fit;
const InlineExpectedRef = inline_target_mod.InlineExpectedRef;
const expectedGoalForInlineTarget = inline_target_mod.expectedGoalForInlineTarget;
const placeholders_mod = @import("./source/placeholders.zig");
const open_goal_mod = @import("./source/open_goal.zig");
const OpenGoals = @import("../compiler/check/open_goals.zig");
const findSearchLine = placeholders_mod.findSearchLine;
const applicationAtPath = placeholders_mod.applicationAtPath;
const land_mod = @import("./source/land.zig");
const candidate_mod = @import("./candidate.zig");
pub const SourceSuggestions = types.SourceSuggestions;
pub const SearchPlaceholder = placeholders_mod.SearchPlaceholder;
pub const searchPlaceholders = placeholders_mod.searchPlaceholders;
pub const blockPlaceholders = placeholders_mod.blockPlaceholders;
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
    var fixture = if (options.point) |point|
        fixture_mod.fixtureAt(point)
    else
        try fixtureForSourceTarget(
            work,
            mm0_src,
            proof_src,
            target,
            options.known_bodies,
            options.tactics,
        );
    // A theory the caller lends outlives the call; what the parser
    // allocates meanwhile, the proof's math, is the call's own.
    const parser_allocator = fixture.theory.parser.swapAllocator(work);
    defer _ = fixture.theory.parser.swapAllocator(parser_allocator);
    const sink: *DiagnosticSink = try .create(work, mm0_src, proof_src);
    var compiler = CompilerContext.init(mm0_src, proof_src, .none, sink);
    // A result is checked in the whole line, where another placeholder may
    // still stand: the checker admits it as the goal it fills.
    compiler.allow_search_placeholders = true;
    compiler.run_tactics = false;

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
    // The catchment span for this target: any cursor offset within it resolves
    // to the same placeholder (mirrors `findSearchLine`'s match — the whole line
    // for a top-level placeholder, the nested application for an inline one).
    const match_span = if (target.path.len == 0)
        target_line.span
    else
        target_application.span;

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
        fixture.theory,
        fixture.assertion,
        target.block,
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
                .target_span = match_span,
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
        &walk.unknowns,
    );
    const line_goal = try boundGoal(&walk, try parseGoal(
        &fixture,
        &theorem,
        theorem_vars,
        target_line.assertion.text,
    ));

    const target_kind: SourceSuggestions.TargetKind =
        if (is_open_goal) .open_goal else .search;

    // Everything from here on is the warm search, rendering included.
    const clock: Clock = .{
        .setup_ns = timer.elapsedSince(setup_start),
        .search_start = timer.nanoTimestamp(),
    };

    const is_marker = !options.apply_at_offset and
        ProofScript.isSearchPlaceholderRuleName(target_application.rule_name);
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
        );
        // A slot whose line says nothing of its goal is still a marker's to
        // try: a tactic may work from the line instead (`auto?`).
        if (inline_expectation == null and !is_marker) return .{
            .allocator = allocator,
            .items = &.{},
            .target_span = match_span,
            .target_kind = target_kind,
        };
    }

    const search_goal = if (target.path.len == 0)
        line_goal
    else
        Goal{ .implicit_whole_conclusion = if (inline_expectation) |expected| expected.query else null };

    if (is_marker) {
        // The table the theory's directives were read with.
        const registry = fixture.theory.provider_states.registry;
        // A marker that names no tactic is not a search target; the
        // placeholder notices report it.
        const tactic = registry.findAt(target_application.rule_name, target.block.span.start) orelse
            return no_target;
        var site: Site = .{
            .work = work,
            .mm0_src = mm0_src,
            .proof_src = proof_src,
            .options = options,
            .point = .{ .theory = fixture.theory, .assertion = fixture.assertion },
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
        if (expected.has_placeholder and !is_open_goal) {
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
        const empty: SourceSuggestions = .{
            .allocator = work,
            .items = &.{},
            .target_span = match_span,
            .target_kind = target_kind,
        };
        // An inline open goal is probed as a line that states it would be,
        // with a hole for each part its position leaves open. So a rule may
        // leave premise binders open, as on a line.
        const goal: Goal = if (inline_expectation) |expected|
            if (expected.has_placeholder) .{
                .holey = try walk.unknowns.asStatement(work, &theorem, context.parser, expected.query) orelse
                    return try clock.finish(allocator, empty),
            } else .{ .concrete = expected.query }
        else
            search_goal;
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
        if (goal == .holey and target.path.len != 0) {
            // The rest of the line may refuse a rule that fits what is known
            // of the goal, or be left with a variable nothing determines.
            var kept: std.ArrayListUnmanaged(SourceSuggestion) = .empty;
            for (suggestions.items) |offer| {
                if (budget.get()) |work_budget| work_budget.spendCandidate() catch break;
                if (try lineTakes(&compiler, &context, target_line, line_goal, target.path, offer.replacement, &theorem, theorem_vars)) {
                    try kept.append(work, offer);
                }
            }
            suggestions.items = kept.items;
        }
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

/// Whether `line` checks with `by`, a rule application as text, at `path` in
/// its application, but for the goals it leaves open.
fn lineTakes(
    compiler: *CompilerContext,
    context: *const Context,
    line: ProofScript.ProofLine,
    line_goal: Goal,
    path: []const usize,
    by: []const u8,
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,
) !bool {
    const application = try land_mod.applicationWithReplacedRef(
        context.allocator,
        line.application,
        path,
        .{ .application = try ProofScript.Parser.applicationOf(context.allocator, by) },
    );
    var attempt = candidate_mod.probe(compiler, context, application, line_goal, theorem, theorem_vars, .{
        .line_label = line.label,
        .assertion_span = line.assertion.span,
        .diagnostic_span = line.span,
    }) catch |err| switch (err) {
        error.OutOfMemory => return err,
        // It stopped at a goal that is open in part.
        error.UnfinishedLine => return true,
        else => return false,
    };
    attempt.deinit();
    return true;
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

/// The call a tactic runs in: the marker under the cursor, its goal, and
/// the theory, theorem and proof block the framework built around it.
/// Everything but the theory lives on `work`, which is freed when the call
/// returns.
pub const Site = struct {
    work: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    options: SourceSuggestionOptions,
    /// The theory the block is checked in, and the statement it proves.
    point: Analyze.BlockPoint,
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
    /// in the line's application expects, an implicit goal with no hint
    /// when that could not be read off the line.
    line_goal: Goal,
    goal: Goal,
    /// Null for a marker that justifies its line, and for one in a slot
    /// whose goal could not be read off the line.
    inline_expectation: ?InlineExpectedRef,
    /// The span in which any offset resolves to this marker.
    match_span: Span,
    /// The check of the rest of the marker's proof, once one was asked
    /// for (`land.Fitting`).
    rest: ?ProofFit = null,

    /// The most proofs the host takes. A tactic may stop looking there.
    pub fn maxResults(self: *const Site) usize {
        const limit = self.options.tactic_result_limit orelse return self.options.max_results;
        return @min(self.options.max_results, limit);
    }
};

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
pub const SearchBudget = struct {
    compiler: *CompilerContext,
    budget: ?types.GlobalBudget,
    outer: ?WorkBudget,

    /// In place: `compiler.work_budget` points into `self`.
    pub fn init(self: *SearchBudget, compiler: *CompilerContext, limit: ?u64) void {
        self.* = .{
            .compiler = compiler,
            .budget = if (limit) |l| types.GlobalBudget.init(l) else null,
            .outer = compiler.work_budget,
        };
        if (self.budget) |*budget| {
            budget.within = self.outer;
            compiler.work_budget = budget.workBudget();
        }
    }

    pub fn deinit(self: *SearchBudget) void {
        self.compiler.work_budget = self.outer;
    }

    pub fn get(self: *SearchBudget) ?*types.GlobalBudget {
        return if (self.budget) |*budget| budget else null;
    }

    pub fn exhausted(self: *const SearchBudget) bool {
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
        .end = src.end,
        .blocked_by = src.blocked_by,
        .status_detail = status_detail,
        .retry = retry,
        .target_kind = src.target_kind,
        .cost = src.cost,
        .line_searched = src.line_searched,
    };
}
