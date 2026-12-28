//! The search provider: `ref?`, `exact?` and `auto?` (the last two on the
//! search core, `search/core/`), and the `@auto` directive that says how
//! they may use a rule.

const std = @import("std");
const tactic = @import("../tactic/api.zig");
const types = @import("../tactic/types.zig");
const source = @import("../tactic/source.zig");
const land = @import("../tactic/source/land.zig");
const session_mod = @import("../tactic/session.zig");
const inline_target = @import("../tactic/source/inline_target.zig");
const InlineExpectedRef = inline_target.InlineExpectedRef;
const expectedGoalForInlineTarget = inline_target.expectedGoalForInlineTarget;
const ProofScript = @import("../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const parseBindings = @import("../compiler/check/bindings.zig").parseBindings;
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
pub const Mode = option_types.Mode;
pub const buildStatusDetail = report.buildStatusDetail;

const auto_marker = "auto?";

/// The provider. `config` is the host's settings for it, which must
/// outlive the registry; null takes the defaults.
pub fn provider(config: ?*CoreConfig) tactic.Provider {
    return .{ .name = "search", .ctx = config, .register = register };
}

fn register(registry: *tactic.Registry, ctx: ?*anyopaque) tactic.RegisterError!void {
    try registry.addState(&auto_rules.AutoRules.state_spec);
    try registry.addDirective(auto_rules.directive);
    try registry.add(.{
        .marker = auto_marker,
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
        .params = &params.exact_specs,
        .ctx = ctx,
        .run = runExact,
    });
    try registry.add(.{
        .marker = "ref?",
        .summary = "search: a line or hypothesis in reach",
        .doc =
        \\Fill a premise slot with a hypothesis (`#1`, `#2`, …) or an earlier
        \\line in scope that states what the slot needs. Applies no rule.
        \\
        \\As fast as looking up what is in reach. A line's own proof needs a
        \\rule, so it fills only a slot of a rule application.
        ,
        .slot_only = true,
        .ctx = ctx,
        .run = runRef,
    });
}

const default_config: CoreConfig = .{};

fn coreConfig(ctx: ?*anyopaque) *const CoreConfig {
    const config: *CoreConfig = @ptrCast(@alignCast(ctx orelse return &default_config));
    return config;
}

fn runAuto(ctx: ?*anyopaque, site: *tactic.Site) anyerror!tactic.Outcome {
    return runSearch(site, .auto, coreConfig(ctx));
}

fn runExact(ctx: ?*anyopaque, site: *tactic.Site) anyerror!tactic.Outcome {
    return runSearch(site, .exact, coreConfig(ctx));
}

fn runRef(ctx: ?*anyopaque, site: *tactic.Site) anyerror!tactic.Outcome {
    return runSearch(site, .ref, coreConfig(ctx));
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

/// What one core search runs with: the provider's settings with the
/// marker's parameters applied.
const CoreCall = struct {
    generate: GenerateOptions,
    counters: *types.SearchCounters,
};

/// `ref?`, `exact?` and `auto?` on the marker's goal. `exact?` finds the
/// references `ref?` would too, and `auto?` the one-step proofs `exact?`
/// would.
pub fn runSearch(
    site: *Site,
    mode: Mode,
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
    // Per-call tunables (`auto? (depth: 8)`, `exact? (budget: 5)`): overlay
    // the valid parameters onto this one call's generation options. Invalid
    // entries are skipped here — the placeholder notices report them — so a
    // typo never silently changes or blocks the search.
    params.apply(&call.generate, switch (mode) {
        .auto => &params.specs,
        .exact => &params.exact_specs,
        .ref => &.{},
    }, site.params);
    var session = session_mod.SearchSession.init(site.context, .{
        .counters = counters,
        .query_shape_cache = call.generate.shape_cache,
    });
    // No `session.deinit()`, and no `deinit` of what the search returns:
    // the session, its rule and reference indexes, the query-shape cache
    // and the proofs found all live in `work`, which is freed whole when
    // the call returns. Walking the cached shape trees to free them node
    // by node first cost about 1.5% of a search (#446).
    var found: Found = .{};
    // A proof for a line with holes must suit all that shares them.
    var fitting = land.Fitting.init(site);
    var fits: Fits = .{ .fitting = if (fitting) |*made| made else null };
    try search(site, &session, mode, call, &fits, &found);
    try checkProposed(site, call, fits.fitting, &found);

    var outcome: tactic.Outcome = .{
        .fragments = found.fragments.items,
        .miss = report.searchStatus(0, counters),
        .end = miss.MissReport.of(counters).end(is_auto),
        .cost = .{
            .ticks = if (counters.core_ran or counters.one_step_ran) types.weightedTicks(
                counters.gen_work_ticks,
                counters.gen_sym_ticks,
                counters.gen_walk_ticks,
                counters.full_try_candidate_calls + counters.rest_check_lines,
                counters.gen_core_ticks,
            ) else 0,
            .candidates = counters.full_try_candidate_calls,
            .searched = counters.core_ran or counters.one_step_ran,
            .depth = counters.gen_last_depth,
        },
        .line_searched = counters.line_searched,
    };
    // What a miss reports. Built with fragments in hand too: none of them
    // may check.
    if (site.options.status_detail) {
        outcome.detail = try buildStatusDetail(
            work,
            site.marker.rule_name,
            mode,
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

/// What a search found.
const Found = struct {
    /// What the call answers with, each checked.
    fragments: std.ArrayListUnmanaged(tactic.Fragment) = .empty,
    /// The proofs of `entry.exactTopLevel`, best first and not checked, to
    /// follow `fragments` (`checkProposed`).
    proposed: std.ArrayListUnmanaged(tactic.Fragment) = .empty,
};

/// The search of a call, within its budget.
fn search(
    site: *Site,
    session: *session_mod.SearchSession,
    mode: Mode,
    call: CoreCall,
    fits: *Fits,
    found: *Found,
) !void {
    const counters = call.counters;
    var budget: SearchBudget = undefined;
    budget.init(site.compiler, call.generate.global_budget);
    defer budget.deinit();
    defer counters.work_budget_exhausted = budget.exhausted();
    if (site.path.len != 0) {
        try inlineFragments(site, session, &budget, mode, call, fits, found);
    } else if (mode == .ref) {
        // A line's proof applies a rule, which a reference does not.
        counters.core_declined = .line;
    } else {
        const generates = mode == .auto and call.generate.enabled;
        const proofs = if (generates)
            try entry.generateTopLevel(
                site.compiler,
                session,
                site.line_goal,
                null,
                fits.accept(false),
                site.theorem,
                site.theorem_vars,
                call.generate,
                budget.get(),
            )
        else
            try entry.exactTopLevel(
                site.compiler,
                session,
                site.line_goal,
                null,
                site.theorem,
                site.theorem_vars,
                call.generate.guards,
                budget.get(),
            );
        counters.core_declined = proofs.declined;
        try appendApplications(
            site.work,
            if (generates) &found.fragments else &found.proposed,
            proofs.applications,
        );
    }
}

/// Check the proofs `found` proposes, best first, until the host has all it
/// takes, and add those that hold to its fragments. A check costs far more
/// than finding a proof does, and `exact?` can find hundreds. The checks
/// have a budget of their own, so a search that spent its whole budget
/// still has what it found checked.
fn checkProposed(site: *Site, call: CoreCall, fitting: ?*land.Fitting, found: *Found) !void {
    if (found.proposed.items.len == 0) return;
    const counters = call.counters;
    var budget: SearchBudget = undefined;
    budget.init(site.compiler, call.generate.global_budget);
    defer budget.deinit();
    defer if (budget.exhausted()) {
        counters.work_budget_exhausted = true;
    };
    const wanted = site.maxResults();
    // Two proofs that differ only in their bindings may be offered as one,
    // without those the checker can infer, so they count as one here.
    var distinct = found.fragments.items.len;
    for (found.proposed.items) |fragment| {
        if (distinct >= wanted) return;
        const proof = fragment.by.application;
        counters.full_try_candidate_calls += 1;
        const fits = fitsLine(site, &budget, counters, fitting, fragment) catch |err| switch (err) {
            // As at the search's own nesting guard.
            error.CheckStackExhausted => return entry.endOneStep(counters, .nesting),
            else => return err,
        };
        if (!fits) {
            if (budget.exhausted()) return;
            continue;
        }
        const known = for (found.fragments.items) |other| {
            if (other.by == .application and
                entry.sameApplication(other.by.application, proof, .steps)) break true;
        } else false;
        if (!known) distinct += 1;
        try found.fragments.append(site.work, fragment);
    }
}

/// Whether the line of `site` checks with `fragment` in it, and, by
/// `fitting`, the rest of the proof with that line. The checks spend from
/// `budget`; false once that has run out.
fn fitsLine(
    site: *Site,
    budget: *SearchBudget,
    counters: *types.SearchCounters,
    fitting: ?*land.Fitting,
    fragment: tactic.Fragment,
) !bool {
    if (budget.get()) |limit| limit.spendCandidate() catch return false;
    const application = if (site.path.len == 0 or fragment.whole_line)
        fragment.by.application
    else
        try land.applicationWithReplacedRef(site.work, site.line.application, site.path, fragment.by);
    if (!try land.validateReplacementApplication(
        site.compiler,
        site.context,
        application,
        site.line,
        site.line_goal,
        site.theorem,
        site.theorem_vars,
    )) return false;
    const made = fitting orelse return true;
    const checks = made.site.block.lines.len;
    counters.rest_check_lines += checks;
    if (budget.get()) |limit| limit.spendCandidates(checks) catch return false;
    return made.admits(fragment.by, fragment.whole_line);
}

/// What a search asks of each proof it finds, beyond its goal: that the
/// rest of the marker's proof still checks with it.
const Fits = struct {
    fitting: ?*land.Fitting,
    whole_line: bool = false,

    /// For a search whose proofs are the marker's or, as `whole_line`, its
    /// line's whole application; null when there is nothing to ask.
    fn accept(self: *Fits, whole_line: bool) ?entry.Accept {
        const fitting = self.fitting orelse return null;
        self.whole_line = whole_line;
        return .{ .ctx = self, .func = admits, .checks = fitting.site.block.lines.len };
    }

    fn admits(ctx: *anyopaque, application: RuleApplication) error{OutOfMemory}!bool {
        const self: *Fits = @ptrCast(@alignCast(ctx));
        return self.fitting.?.admits(.{ .application = application }, self.whole_line);
    }
};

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
    mode: Mode,
    call: CoreCall,
    fits: *Fits,
    found: *Found,
) !void {
    const fragments = &found.fragments;
    const is_auto = mode == .auto;
    const searches = switch (mode) {
        .ref => false,
        .exact => true,
        .auto => call.generate.enabled,
    };
    // A slot goal the rest of its line leaves open (an undetermined rule
    // argument) shares what is unknown in it with the line's other slots,
    // so a proof of the slot alone would guess what they need, and beside
    // such a slot no proof of another checks in the line. `exact?` and
    // `auto?` search the line whole instead, to the outline it already
    // gives, which holds what is unknown to what the line allows (a
    // context its conclusion splits, say), and the proof replaces the
    // line's whole application, unless another marker stands in it
    // (`lineFragments`).
    const open = if (site.inline_expectation) |expected| expected.has_placeholder else true;
    var path: std.ArrayListUnmanaged(usize) = .empty;
    const whole = searches and
        (open or try holdsOpenSlot(site, site.line.application, &path));
    // The references that fill the slot come first, and then the line's
    // proofs. With several `auto?` on the line one proof fills them all, and
    // a reference for one slot could be wrong for the others.
    const shared = is_auto and countLike(site, site.line.application) > 1;
    if (whole and shared and try lineFragments(site, session, budget, mode, call, fits, found)) return;
    // Without its slot's expectation there are no references to try, and
    // the marker is searched only with its line.
    const expected = site.inline_expectation orelse {
        if (whole and !shared) {
            _ = try lineFragments(site, session, budget, mode, call, fits, found);
        } else if (!whole) call.counters.core_declined = .no_goal;
        return;
    };
    const max_results = site.maxResults();
    try appendDirectRefs(site, session, budget, call.counters, expected, max_results, fits.fitting, fragments);
    if (mode == .ref or fragments.items.len >= max_results) return;
    if (whole and !shared and try lineFragments(site, session, budget, mode, call, fits, found)) return;

    // `auto?` in a slot whose goal is concrete generates as on a line,
    // which finds the one-step proofs too. An open slot whose line the
    // core cannot search whole stays exact-only.
    const generates = is_auto and call.generate.enabled and !expected.has_placeholder;
    const proofs = if (generates)
        try entry.generateTopLevel(
            site.compiler,
            session,
            Goal{ .concrete = expected.query },
            null,
            fits.accept(false),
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
            null,
            site.theorem,
            site.theorem_vars,
            call.generate.guards,
            budget.get(),
        );
    // A goal that holds a variable a definition hides has no statement
    // outside its line, where the definition is unfolded, so it is
    // searched with the line whole too.
    if (searches and !whole and proofs.declined == .hidden_variable) {
        if (try lineFragments(site, session, budget, mode, call, fits, found)) return;
    }
    call.counters.core_declined = proofs.declined;
    call.counters.open_slot_alone = is_auto and call.generate.enabled and expected.has_placeholder;
    try appendApplications(site.work, if (generates) fragments else &found.proposed, proofs.applications);
}

/// The proofs of the line of `site` as a whole, to the outline it gives
/// with a hole at each of its markers like the site's, each to replace the
/// line's whole application, or, when that holds another marker, what each
/// puts in the site's slot: `auto?`'s first, or every proof `exact?`
/// finds in one step at each hole whose marker is filled by more than a
/// reference (`appendDirectRefs` offers those). False when the core does
/// not search the line so.
fn lineFragments(
    site: *Site,
    session: *session_mod.SearchSession,
    budget: *SearchBudget,
    mode: Mode,
    call: CoreCall,
    fits: *Fits,
    found: *Found,
) !bool {
    const outline = (try lineOutline(site, site.line.application)) orelse return false;
    const proofs = if (mode == .auto)
        try entry.generateTopLevel(
            site.compiler,
            session,
            site.line_goal,
            &outline,
            fits.accept(true),
            site.theorem,
            site.theorem_vars,
            call.generate,
            budget.get(),
        )
    else
        try entry.exactTopLevel(
            site.compiler,
            session,
            site.line_goal,
            .{ .outline = &outline, .hole = site.path },
            site.theorem,
            site.theorem_vars,
            call.generate.guards,
            budget.get(),
        );
    if (proofs.declined != null) return false;
    // `exact?`'s hole is its own slot; `auto?`'s outline is the line's.
    if (mode == .auto) call.counters.line_searched = true;
    const into = if (mode == .auto) &found.fragments else &found.proposed;
    const alone = holdsOther(site, site.line.application);
    for (proofs.applications) |application| {
        const filler = entry.fillerAt(application, site.path);
        if (mode == .exact and filler != .application) continue;
        try into.append(site.work, if (alone)
            .{ .by = filler }
        else
            .{ .by = .{ .application = application }, .whole_line = true });
    }
    return true;
}

/// Whether `application` holds a marker unlike the site's, a tactic call or
/// an open goal. The search leaves its slot to it, so what the proof takes
/// for what the slots share is only one choice, which must not be written
/// into the line: the proof goes in the site's slot alone.
fn holdsOther(site: *const Site, application: RuleApplication) bool {
    if (isOther(site, application.rule_name)) return true;
    return for (application.refs) |ref| switch (ref) {
        .application => |child| if (holdsOther(site, child)) break true,
        .hyp, .line => {},
    } else false;
}

/// How many markers like the site's `application` holds, itself included.
fn countLike(site: *const Site, application: RuleApplication) usize {
    var count: usize = @intFromBool(std.mem.eql(u8, application.rule_name, site.marker.rule_name));
    for (application.refs) |ref| switch (ref) {
        .application => |child| count += countLike(site, child),
        .hyp, .line => {},
    };
    return count;
}

fn isOther(site: *const Site, name: []const u8) bool {
    if (std.mem.eql(u8, name, site.marker.rule_name)) return false;
    return site.compiler.isMarker(name) or ProofScript.isOpenGoalRuleName(name);
}

/// Whether `application`, at `path` in the line of `site`, holds a marker
/// like the site's in a slot whose goal the rest of the line leaves open.
fn holdsOpenSlot(site: *Site, application: RuleApplication, path: *std.ArrayListUnmanaged(usize)) !bool {
    for (application.refs, 0..) |ref, idx| {
        const child = switch (ref) {
            .application => |child| child,
            .hyp, .line => continue,
        };
        try path.append(site.work, idx);
        defer _ = path.pop();
        if (!std.mem.eql(u8, child.rule_name, site.marker.rule_name)) {
            if (try holdsOpenSlot(site, child, path)) return true;
            continue;
        }
        var expected = (try expectedGoalForInlineTarget(
            site.compiler,
            site.context,
            site.line,
            site.line_goal,
            path.items,
            site.theorem,
            &site.walk.theorem_vars,
        )) orelse return true;
        defer expected.deinit();
        if (expected.has_placeholder) return true;
    }
    return false;
}

/// What the line of `site` already says of its proof at `application`, on
/// `site.work`: each rule it applies with the bindings it gives, each
/// reference it cites, a hole for each marker like the site's, and any
/// other marker as it is (`holdsOther`). Null when one like the site's
/// stands inside another, which alone knows its goal, or the application
/// names no rule, or writes a binding that does not parse or has a hole of
/// its own, which a search would be free to break.
fn lineOutline(site: *Site, application: RuleApplication) !?entry.Outline {
    if (std.mem.eql(u8, application.rule_name, site.marker.rule_name)) return .hole;
    if (isOther(site, application.rule_name)) {
        return if (countLike(site, application) > 0) null else .{ .other = application };
    }
    const context = site.context;
    const rule_id = context.env.getRuleId(application.rule_name) orelse return null;
    const bindings = parseBindings(
        site.compiler,
        site.work,
        context.parser,
        site.theorem,
        &site.walk.theorem_vars,
        context.sort_vars,
        context.assertion.name,
        &context.env.rules.items[rule_id],
        application,
        .{ .label = site.line.label, .application = application, .assertion_span = application.span },
        &site.walk.unknowns,
    ) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => {
            site.compiler.restoreDiagnostic(null);
            return null;
        },
    };
    // A written value with a hole is left out of `bindings`.
    var written: usize = 0;
    for (bindings) |binding| written += @intFromBool(binding != null);
    if (written != application.arg_bindings.len) return null;
    const premises = try site.work.alloc(entry.Outline, application.refs.len);
    for (premises, application.refs) |*premise, ref| {
        premise.* = switch (ref) {
            .hyp, .line => .{ .ref = ref },
            .application => |child| (try lineOutline(site, child)) orelse return null,
        };
    }
    return .{ .step = .{ .rule_id = rule_id, .bindings = bindings, .premises = premises } };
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
    fitting: ?*land.Fitting,
    fragments: *std.ArrayListUnmanaged(tactic.Fragment),
) !void {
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
        const fragment: tactic.Fragment = .{ .by = ref_index.entries[pool_index].ref orelse continue };
        const fits = fitsLine(site, budget, counters, fitting, fragment) catch |err| switch (err) {
            error.CheckStackExhausted => false,
            else => return err,
        };
        if (fits) try fragments.append(site.work, fragment);
        if (budget.exhausted()) return;
    }
}
