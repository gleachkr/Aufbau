//! The `auto?` and `exact?` entries: set up the search core's run on a
//! clone of the theorem (forward saturation), run it, and
//! copy the proof it finds out of the transient state (see
//! `search/ARCHITECTURE.md`).

const std = @import("std");
const ArenaAllocator = @import("../../arena_allocator.zig").ArenaAllocator;
const types = @import("../../tactic/types.zig");
const forward = @import("./forward.zig");
const core = @import("./core/root.zig");
const session_mod = @import("../../tactic/session.zig");
const expr_mod = @import("../../expr.zig");
const TheoremContext = @import("../../expr.zig").TheoremContext;
const ProofScript = @import("../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Ref = ProofScript.Ref;
pub const Outline = core.Outline;
pub const Accept = core.Accept;
pub const sameApplication = core.sameApplication;
const CompilerContext = @import("../../compiler/context.zig").CompilerContext;
const AutoRules = @import("./auto_rules.zig").AutoRules;
const Goal = types.Goal;
const Context = types.Context;
const NameExprMap = types.NameExprMap;
const GenerateOptions = @import("./options.zig").GenerateOptions;

/// Generated full proof trees for a goal. The trees are owned by `arena`
/// and stay valid until `deinit`. A caller that hands them on lets them go
/// with the session's allocator instead.
pub const GeneratedResults = struct {
    arena: ArenaAllocator,
    applications: []const RuleApplication,
    /// Why nothing was looked for, when nothing was: the goal, or its
    /// line's outline, is outside what the core searches, or the depth
    /// allowed is none.
    declined: ?types.CoreDeclined = null,

    pub fn deinit(self: *GeneratedResults) void {
        self.arena.deinit();
        self.* = undefined;
    }
};

/// Top-level entry for `auto?`: a proof of `goal` by the search core. A
/// holey goal is searched with a meta in place of each hole, so the proof
/// found fills the holes too (`auto?` on `g ⊢ t : _` infers a type). An
/// implicit whole-conclusion goal gets no search. With `outline`, the goal
/// is a line's and the proof found fills that outline of it
/// (`core.Outline`).
pub fn generateTopLevel(
    compiler: *CompilerContext,
    session: *session_mod.SearchSession,
    goal: Goal,
    outline: ?*const core.Outline,
    accept: ?core.Accept,
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,
    options: GenerateOptions,
    budget_ptr: ?*types.GlobalBudget,
) !GeneratedResults {
    var arena = ArenaAllocator.init(session.allocator);
    errdefer arena.deinit();

    // The search call's cost budget (`budget_ptr`, from
    // `options.global_budget`) spans forward saturation and the core. The
    // caller installs it as `compiler.work_budget` for the whole call.
    const ticks_start = expr_mod.work_ticks;
    const sym_ticks_start = expr_mod.work_ticks_sym;
    const core_ticks_start = expr_mod.work_ticks_core;
    const walk_ticks_start = expr_mod.work_ticks_walk;
    // The checker's stack guard measures from here, for the candidate
    // checks the search makes.
    const saved_stack_base = compiler.stack_base;
    if (saved_stack_base == null) compiler.stack_base = @frameAddress();
    defer compiler.stack_base = saved_stack_base;

    switch (goal) {
        .concrete, .holey => {},
        .implicit_whole_conclusion => return .{ .arena = arena, .applications = &.{}, .declined = .unread },
    }
    if (options.max_depth == 0) {
        return .{ .arena = arena, .applications = &.{}, .declined = .unread };
    }

    var work_theorem = try theorem.clone();
    defer work_theorem.deinit();

    // Forward saturation over the ref pool before the core runs, on the
    // same budget. Skipped entirely (no cost) when the theory declares no
    // `@auto forward` rules.
    var derived_pool: ?types.DerivedPool = null;
    defer if (derived_pool) |*dpool| dpool.deinit();
    const auto_rules = AutoRules.of(session.context.provider_states);
    // With `@auto trigger` rules the forward rules start from each goal's
    // own parts as well: the core runs them itself, goal by goal.
    const seed = auto_rules.forwardCount() > 0 and auto_rules.triggerCount() > 0;
    if (auto_rules.forwardCount() > 0 and !seed) {
        derived_pool = try saturateForward(session, theorem, &work_theorem, options, budget_ptr);
    }

    const counters = session.effectiveCounters(null);
    var applications = std.ArrayListUnmanaged(RuleApplication).empty;
    const declined = try runCore(.{
        .compiler = compiler,
        .context = session.context,
        .theorem = &work_theorem,
        .theorem_vars = theorem_vars,
        .pool_theorem = theorem,
        .pool = try session.getReferencePool(theorem, counters),
        .derived = if (derived_pool) |*dpool| dpool else null,
        .forward = options.forward,
        .seed = seed,
        .ref_index = if (seed) try session.getRefIndex(theorem, counters) else null,
        .goal = goal,
        .outline = outline,
        .accept = accept,
        .max_depth = options.coreDepth(),
        .relaxed = options.relaxed,
        .guards = options.guards,
        .budget = budget_ptr,
        .counters = counters,
        .out = arena.allocator(),
        .scratch = session.allocator,
    }, &applications);

    if (counters) |c| {
        // Mirror the forward layer's meta-store activity into the bench
        // counters.
        if (derived_pool) |*dpool| {
            c.universal_metas_created += dpool.store.stats.universal_created;
            c.meta_assignments += dpool.store.stats.assignments;
            c.meta_rollbacks += dpool.store.stats.rollbacks;
        }
        // Per-call cost observability: ticks consumed by this whole call.
        c.gen_work_ticks = expr_mod.work_ticks -% ticks_start;
        c.gen_sym_ticks = expr_mod.work_ticks_sym -% sym_ticks_start;
        c.gen_core_ticks = expr_mod.work_ticks_core -% core_ticks_start;
        c.gen_walk_ticks = expr_mod.work_ticks_walk -% walk_ticks_start;
    }

    return .{ .arena = arena, .applications = applications.items, .declined = declined };
}

/// A line's outline for `exact?` to search in, and where in it the marker
/// whose proofs are ranked stands (a path of premise indices).
pub const LinePlan = struct {
    outline: *const core.Outline,
    hole: []const usize,
};

/// `exact?`: a proof of `goal` in one step by the search core, a rule
/// whose premises pool refs and rules with no premises close
/// (`core.Request.one_step`). A holey
/// goal's holes and an inline slot's unknowns are the core's to fill.
/// With `plan`, the goal is a line's and each proof fills its outline,
/// one step at each hole, ranked by what fills `plan.hole`.
/// Every proof found is returned, best first, and none is checked: there
/// may be hundreds, and the caller offers a few.
pub fn exactTopLevel(
    compiler: *CompilerContext,
    session: *session_mod.SearchSession,
    goal: Goal,
    plan: ?LinePlan,
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,
    guards: types.SearchGuards,
    budget: ?*types.GlobalBudget,
) !GeneratedResults {
    var arena = ArenaAllocator.init(session.allocator);
    errdefer arena.deinit();
    var work_theorem = try theorem.clone();
    defer work_theorem.deinit();
    const counters = session.effectiveCounters(null);
    var found = std.ArrayListUnmanaged(RuleApplication).empty;
    const declined: ?types.CoreDeclined = if (core.run(.{
        .compiler = compiler,
        .context = session.context,
        .theorem = &work_theorem,
        .theorem_vars = theorem_vars,
        .pool_theorem = theorem,
        .pool = try session.getReferencePool(theorem, counters),
        .goal = goal,
        .outline = if (plan) |line| line.outline else null,
        .max_depth = 1,
        .one_step = true,
        .collect = &found,
        .guards = guards,
        .budget = budget,
        .counters = counters,
        .out = arena.allocator(),
        .scratch = session.allocator,
    })) |result| switch (result) {
        .abstained => |why| why,
        .missed, .found => ran: {
            if (counters) |c| c.one_step_ran = true;
            break :ran null;
        },
    } else |err| switch (err) {
        // Out of budget or past a guard: what the search found so far, and
        // the limit that stopped it for the miss report. The deepening
        // search did not run (`core_ran`), so only the end is recorded.
        error.SearchBudgetExhausted => stopped: {
            endOneStep(counters, .budget);
            break :stopped null;
        },
        error.SearchNestingExhausted => stopped: {
            endOneStep(counters, .nesting);
            break :stopped null;
        },
        error.SearchMemoryExhausted => stopped: {
            endOneStep(counters, .memory);
            break :stopped null;
        },
        else => |e| return e,
    };
    // Those citing only references first, then as the rules are declared,
    // then by fewer premises.
    const rank: Rank = .{ .context = session.context, .hole = if (plan) |line| line.hole else &.{} };
    std.mem.sort(RuleApplication, found.items, rank, Rank.lessThan);
    return .{ .arena = arena, .applications = found.items, .declined = declined };
}

/// The order `exact?` offers its proofs in, by what fills the marker at
/// `hole`: a reference first.
const Rank = struct {
    context: *const Context,
    hole: []const usize,

    fn lessThan(self: Rank, lhs: RuleApplication, rhs: RuleApplication) bool {
        const l = switch (fillerAt(lhs, self.hole)) {
            .application => |app| app,
            .hyp, .line => return fillerAt(rhs, self.hole) == .application,
        };
        const r = switch (fillerAt(rhs, self.hole)) {
            .application => |app| app,
            .hyp, .line => return false,
        };
        const l_nested = nestedSteps(l);
        const r_nested = nestedSteps(r);
        if (l_nested != r_nested) return l_nested < r_nested;
        const l_rule = self.context.env.getRuleId(l.rule_name).?;
        const r_rule = self.context.env.getRuleId(r.rule_name).?;
        if (l_rule != r_rule) return l_rule < r_rule;
        return l.refs.len < r.refs.len;
    }

    fn nestedSteps(app: RuleApplication) usize {
        var count: usize = 0;
        for (app.refs) |ref| if (ref == .application) {
            count += 1;
        };
        return count;
    }
};

/// What stands at `path` in `app`, a proof of a line that keeps the steps
/// the line writes above `path`.
pub fn fillerAt(app: RuleApplication, path: []const usize) ProofScript.Ref {
    var at: ProofScript.Ref = .{ .application = app };
    for (path) |idx| at = at.application.refs[idx];
    return at;
}

/// The search core's run on `request.goal`, recording in the counters how
/// it ended. A proof it finds is appended to `applications`. Why the core
/// abstained, when it did.
fn runCore(
    request: core.Request,
    applications: *std.ArrayListUnmanaged(RuleApplication),
) !?types.CoreDeclined {
    const result = core.run(request) catch |err| switch (err) {
        error.SearchBudgetExhausted => {
            endCore(request.counters, .budget);
            return null;
        },
        error.SearchNestingExhausted => {
            endCore(request.counters, .nesting);
            return null;
        },
        error.SearchMemoryExhausted => {
            endCore(request.counters, .memory);
            return null;
        },
        else => |e| return e,
    };
    switch (result) {
        .abstained => |why| return why,
        .missed => |missed| endCore(request.counters, if (missed.exhausted) .exhausted else .depth_limit),
        .found => |found| {
            if (request.counters) |c| {
                c.gen_last_depth = found.depth;
                c.core_ran = true;
            }
            // A derived fact's recipe lives in the derived pool, freed
            // with the call.
            try applications.append(request.out, try cloneApplication(request.out, found.application));
        },
    }
    return null;
}

/// Record how the core's run ended without a proof, for the miss report.
fn endCore(counters: ?*types.SearchCounters, end: types.CoreEnd) void {
    const c = counters orelse return;
    c.core_ran = true;
    c.core_end = end;
}

/// Record what stopped a search of one step, for the miss report.
pub fn endOneStep(counters: ?*types.SearchCounters, end: types.CoreEnd) void {
    const c = counters orelse return;
    c.one_step_ran = true;
    c.core_end = end;
}

/// Bounded forward saturation over the theorem's ref pool.
fn saturateForward(
    session: *session_mod.SearchSession,
    theorem: *const TheoremContext,
    work_theorem: *TheoremContext,
    options: GenerateOptions,
    budget: ?*types.GlobalBudget,
) !types.DerivedPool {
    const ref_pool = try session.getReferencePool(
        theorem,
        session.effectiveCounters(null),
    );
    const ref_index = try session.getRefIndex(
        theorem,
        session.effectiveCounters(null),
    );
    return forward.saturate(
        session.context,
        work_theorem,
        ref_pool,
        ref_index,
        options.forward,
        budget,
        session.effectiveCounters(null),
    );
}

/// Deep-copy a `RuleApplication` (recursively, through inline refs) into `arena`
/// so it outlives the core's transient state. Leaf data
/// (rule/label name slices) point into the stable env/source and are aliased;
/// explicit-binding strings (derived recipes render these into the
/// transient derived pool's arena) are duplicated.
fn cloneApplication(
    arena: std.mem.Allocator,
    app: RuleApplication,
) anyerror!RuleApplication {
    const refs = try arena.alloc(Ref, app.refs.len);
    for (app.refs, 0..) |ref, idx| {
        refs[idx] = switch (ref) {
            .hyp, .line => ref,
            .application => |child| .{
                .application = try cloneApplication(arena, child),
            },
        };
    }
    const zero_span = ProofScript.Span{ .start = 0, .end = 0 };
    const arg_bindings = try arena.alloc(
        ProofScript.ArgBinding,
        app.arg_bindings.len,
    );
    for (app.arg_bindings, 0..) |binding, idx| {
        arg_bindings[idx] = .{
            .name = try arena.dupe(u8, binding.name),
            .name_span = zero_span,
            .formula = .{
                .text = try arena.dupe(u8, binding.formula.text),
                .span = zero_span,
            },
            .span = zero_span,
        };
    }
    var copy = app;
    copy.refs = refs;
    copy.arg_bindings = arg_bindings;
    copy.binding_list_span = null;
    copy.rule_span = zero_span;
    copy.refs_span = if (refs.len == 0) null else zero_span;
    copy.span = zero_span;
    return copy;
}
