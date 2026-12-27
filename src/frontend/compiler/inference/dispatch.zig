const std = @import("std");
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RewriteRegistry = @import("../../rewrite_registry.zig").RewriteRegistry;
const RuleDecl = @import("../../env.zig").RuleDecl;
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
const DefOps = @import("../../def_ops.zig");
const AssertionStmt = @import("../../parse_recovery.zig").AssertionStmt;
const UnifyReplay = @import("../../../trusted/unify_replay.zig");
const InferenceSolver = @import("../../inference_solver.zig").Solver;
const CompilerViews = @import("../../views.zig");
const ViewDecl = CompilerViews.ViewDecl;
const CompilerDiag = @import("../../diag.zig");
const CheckedIr = @import("../../checked_ir.zig");
const CompilerContext = @import("../context.zig").CompilerContext;
const FreshSelect = @import("../fresh_select.zig");
const Emit = @import("../emit.zig");
const Context = @import("context.zig");
const Diagnostics = @import("diagnostics.zig");
const Validation = @import("validation.zig");
const Strategies = @import("strategies.zig");

const HiddenWitnessFreshContext = Context.HiddenWitnessFreshContext;
const InferenceContext = Context.InferenceContext;
const RuleInferenceContext = Context.RuleInferenceContext;
const buildInferenceFailureDiagnostic =
    Diagnostics.buildInferenceFailureDiagnostic;
const buildMissingBinderDiagnostic = Diagnostics.buildMissingBinderDiagnostic;
const addInferenceNotes = Diagnostics.addInferenceNotes;
const firstUnsolvedNamedBinder = Diagnostics.firstUnsolvedNamedBinder;
const traceInferenceAttempt = Diagnostics.traceInferenceAttempt;
const traceInferenceFailure = Diagnostics.traceInferenceFailure;
const validateBindingExpr = Validation.validateBindingExpr;
const buildViewSeedSetup = Strategies.buildViewSeedSetup;
const inferBindingsTransparentFromStrictFailure =
    Strategies.inferBindingsTransparentFromStrictFailure;
const inferBindingsByRuleMatchSession =
    Strategies.inferBindingsByRuleMatchSession;
const inferBindingsByMatchSeedState = Strategies.inferBindingsByMatchSeedState;
const maybeAddStructuralAmbiguityWarning =
    Strategies.maybeAddStructuralAmbiguityWarning;
const tryConcreteStructuralSolver = Strategies.tryConcreteStructuralSolver;
const tryConcreteRuleMatchSessionFallback =
    Strategies.tryConcreteRuleMatchSessionFallback;
const hasOmittedStructuralBindings = Strategies.hasOmittedStructuralBindings;
const hasOmittedStructuralMember = Strategies.hasOmittedStructuralMember;

const StrictReplayFailure = struct {
    err: anyerror,
    partial_bindings: []const ?ExprId,
    mismatch: ?Context.ReplayMismatch = null,
    /// Every part of the rule matched, and the first binder left open is in
    /// none of them: no other reading of the same parts can fix it.
    unmentioned: ?usize = null,
};

const StrictReplayResult = union(enum) {
    complete: []const ExprId,
    failed: StrictReplayFailure,
};

fn clonePartialBindings(
    allocator: std.mem.Allocator,
    bindings: []const ?ExprId,
) ![]const ?ExprId {
    return try allocator.dupe(?ExprId, bindings);
}

/// Trace, then run the concrete structural (ACUI-aware) solver.
fn attemptStructuralSolver(
    self: *CompilerContext,
    context: *const RuleInferenceContext,
    line: anytype,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
    fresh_context: ?HiddenWitnessFreshContext,
) ![]const ExprId {
    try traceInferenceAttempt(
        self.debug,
        context.allocator,
        context.theorem,
        context.env,
        context.rule,
        .structural_solver,
        partial_bindings,
        partial_bindings,
    );
    return tryConcreteStructuralSolver(
        self,
        context,
        line,
        partial_bindings,
        ref_exprs,
        line_expr,
        fresh_context,
    );
}

fn inferBindingsNoView(
    self: *CompilerContext,
    context: *const RuleInferenceContext,
    line: anytype,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
    fresh_context: ?HiddenWitnessFreshContext,
    prefer_structural: bool,
) ![]const ExprId {
    const allocator = context.allocator;
    const env = context.env;
    const registry = context.registry;
    const theorem = context.theorem;
    const assertion = context.assertion;
    const rule = context.rule;

    const has_structural = try hasOmittedStructuralBindings(
        env,
        registry,
        rule,
        partial_bindings,
    );
    const cached_unify = try context.cachedUnify();

    try traceInferenceAttempt(
        self.debug,
        allocator,
        theorem,
        env,
        rule,
        .strict_replay,
        partial_bindings,
        partial_bindings,
    );
    const strict_result = try strictInferBindingsDetailed(
        self,
        allocator,
        env,
        registry,
        theorem,
        assertion,
        rule,
        line,
        partial_bindings,
        ref_exprs,
        line_expr,
        cached_unify,
        fresh_context,
    );
    switch (strict_result) {
        .complete => |bindings| return bindings,
        .failed => |failure| {
            defer allocator.free(failure.partial_bindings);
            self.restoreDiagnostic(null);
            try traceInferenceFailure(
                self.debug,
                allocator,
                theorem,
                env,
                rule,
                .strict_replay,
                failure.err,
                partial_bindings,
                failure.partial_bindings,
            );

            // A preferred structural solve goes first, so it ranks the
            // ACUI-compatible completions before a greedy fallback commits
            // to one. Finding none is not the last word: `g` given in
            // `g , h ⊢ a` prefers it, yet a premise it cannot read (a
            // substitution redex) is still the fallbacks' to solve, as it
            // is when `g` is omitted. Its failure is reported if they fail.
            var structural_failure: ?struct {
                err: anyerror,
                diag: @TypeOf(self.getDiagnostic()),
            } = null;
            if (prefer_structural) {
                if (attemptStructuralSolver(
                    self,
                    context,
                    line,
                    partial_bindings,
                    ref_exprs,
                    line_expr,
                    fresh_context,
                )) |bindings| {
                    return bindings;
                } else |err| {
                    if (err == error.OutOfMemory) return err;
                    structural_failure = .{ .err = err, .diag = self.getDiagnostic() };
                    self.restoreDiagnostic(null);
                }
            }

            {
                try traceInferenceAttempt(
                    self.debug,
                    allocator,
                    theorem,
                    env,
                    rule,
                    .transparent_fallback,
                    partial_bindings,
                    failure.partial_bindings,
                );
                if (inferBindingsTransparentFromStrictFailure(
                    allocator,
                    env,
                    theorem,
                    rule,
                    partial_bindings,
                    failure.partial_bindings,
                    ref_exprs,
                    line_expr,
                )) |bindings| {
                    return bindings;
                } else |transparent_err| {
                    try traceInferenceFailure(
                        self.debug,
                        allocator,
                        theorem,
                        env,
                        rule,
                        .transparent_fallback,
                        transparent_err,
                        partial_bindings,
                        failure.partial_bindings,
                    );
                    self.restoreDiagnostic(null);
                }

                const seeds = try DefOps.BindingSeed.fromOptionalBindings(
                    allocator,
                    partial_bindings,
                );
                defer allocator.free(seeds);
                if (try tryConcreteRuleMatchSessionFallback(
                    self,
                    context,
                    line,
                    seeds,
                    fresh_context,
                    ref_exprs,
                    line_expr,
                    partial_bindings,
                    failure.partial_bindings,
                )) |bindings| {
                    self.restoreDiagnostic(null);
                    return bindings;
                }
            }

            if (structural_failure) |failed| {
                self.restoreDiagnostic(failed.diag);
                return failed.err;
            }
            if (has_structural) {
                return try attemptStructuralSolver(
                    self,
                    context,
                    line,
                    partial_bindings,
                    ref_exprs,
                    line_expr,
                    fresh_context,
                );
            }

            // Every structural-sort binder is given, but one inside a
            // member of an ACUI region is not: `a` in `g , a ⊢ b` with `g`
            // given, even as the unit, or in a rule's `i1 a , b` against a
            // line's `i1 b , a`. The tiers above are ACUI-blind, so only the
            // structural solver can read it out of the line. It runs before
            // strict replay's bindings are deferred to validation: replay
            // pairs bag members by position, so having bound every binder
            // does not make its bindings right.
            if (try hasOmittedStructuralMember(env, registry, rule, partial_bindings)) {
                if (attemptStructuralSolver(
                    self,
                    context,
                    line,
                    partial_bindings,
                    ref_exprs,
                    line_expr,
                    fresh_context,
                )) |bindings| {
                    return bindings;
                } else |err| {
                    if (err == error.OutOfMemory) return err;
                    self.restoreDiagnostic(null);
                }
            }

            // Strict replay may fail on a hypothesis-vs-ref or conclusion
            // mismatch that theorem-application validation can still bridge
            // (normalized or transparent conversion — e.g. a rule hypothesis
            // containing a substitution redex cited with the already-reduced
            // instance).  Inference's job is solving binders: when the failure
            // snapshot has already solved every binder, defer the mismatch to
            // validation instead of rejecting the application here.
            if (failure.partial_bindings.len == rule.args.len) complete: {
                for (failure.partial_bindings) |binding| {
                    if (binding == null) break :complete;
                }
                const bindings = try allocator.alloc(ExprId, rule.args.len);
                for (failure.partial_bindings, 0..) |binding, idx| {
                    // A binding that captured a holey-hint placeholder is not
                    // actually solved: deferring it would bypass the fallback
                    // paths that treat hint placeholders as wildcards and
                    // re-derive the binder from the refs.
                    CheckedIr.validateNoPlaceholderExpr(
                        theorem,
                        binding.?,
                    ) catch {
                        allocator.free(bindings);
                        break :complete;
                    };
                    validateBindingExpr(
                        env,
                        theorem,
                        rule.args[idx],
                        binding.?,
                    ) catch {
                        allocator.free(bindings);
                        break :complete;
                    };
                    bindings[idx] = binding.?;
                }
                self.restoreDiagnostic(null);
                return bindings;
            }

            if (failure.err == error.MissingBinderAssignment) {
                for (failure.partial_bindings, 0..) |binding, idx| {
                    if (binding != null) continue;
                    self.setProof(
                        try buildMissingBinderDiagnostic(
                            allocator,
                            env,
                            theorem,
                            assertion,
                            rule,
                            line,
                            .strict_replay,
                            partial_bindings,
                            failure.partial_bindings,
                            idx,
                            fresh_context,
                        ),
                    );
                    return failure.err;
                }
            }
            self.setProof(
                try buildInferenceFailureDiagnostic(
                    allocator,
                    env,
                    theorem,
                    assertion,
                    rule,
                    line,
                    .transparent_fallback,
                    failure.err,
                    partial_bindings,
                    failure.partial_bindings,
                    fresh_context,
                    failure.mismatch,
                ),
            );
            return failure.err;
        },
    }
}

fn concreteBindingsToOptional(
    allocator: std.mem.Allocator,
    bindings: []const ExprId,
) ![]const ?ExprId {
    const optional = try allocator.alloc(?ExprId, bindings.len);
    for (bindings, 0..) |binding, idx| {
        optional[idx] = binding;
    }
    return optional;
}

fn inferOptionalBindingsFromViewSeed(
    self: *CompilerContext,
    context: *const RuleInferenceContext,
    line_expr: ExprId,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    fresh_context: ?HiddenWitnessFreshContext,
    view: ViewDecl,
) !?[]const ?ExprId {
    const allocator = context.allocator;
    var view_seed_overrides: ?[]DefOps.BindingSeed = null;
    defer if (view_seed_overrides) |seeds| allocator.free(seeds);

    if (fresh_context) |fresh| {
        view_seed_overrides =
            try FreshSelect.seedRecoverHolesFromVarsPool(
                allocator,
                fresh.parser,
                context.theorem,
                fresh.theorem_vars,
                fresh.sort_vars,
                line_expr,
                ref_exprs,
                partial_bindings,
                view.num_binders,
                view.binder_map,
                view.arg_infos,
                view.concl,
                view.hyps,
                view.derived_bindings,
            );
    }

    var pool_fresh: ?FreshSelect.PoolFreshVar = if (fresh_context) |fresh|
        .{ .fresh = fresh, .theorem = context.theorem }
    else
        null;
    var seed_setup = switch (try buildViewSeedSetup(
        self,
        allocator,
        context.env,
        context.registry,
        context.theorem,
        context.rule,
        view,
        .{ .concrete = line_expr },
        ref_exprs,
        partial_bindings,
        view_seed_overrides,
        if (pool_fresh) |*pool| pool.freshVar() else null,
    )) {
        .concrete => |bindings| {
            defer allocator.free(bindings);
            return try concreteBindingsToOptional(allocator, bindings);
        },
        .setup => |setup| setup,
    };
    defer seed_setup.deinit(allocator);

    const seeded = seed_setup.seeded_bindings orelse return null;
    return try allocator.dupe(?ExprId, seeded);
}

pub fn inferBindings(
    self: *CompilerContext,
    context: *const RuleInferenceContext,
    line: anytype,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
    fresh_context: ?HiddenWitnessFreshContext,
    maybe_view: ?ViewDecl,
    use_advanced_inference: bool,
    prefer_structural_solver: bool,
) ![]const ExprId {
    const allocator = context.allocator;
    const env = context.env;
    const registry = context.registry;
    const scratch = context.scratch;
    const theorem = context.theorem;
    const assertion = context.assertion;
    const rule_id = context.rule_id;
    const rule = context.rule;

    if (maybe_view == null) {
        return try inferBindingsNoView(
            self,
            context,
            line,
            partial_bindings,
            ref_exprs,
            line_expr,
            fresh_context,
            prefer_structural_solver,
        );
    }

    const view = maybe_view.?;
    var pool_fresh: ?FreshSelect.PoolFreshVar = if (fresh_context) |fresh|
        .{ .fresh = fresh, .theorem = theorem }
    else
        null;

    if (use_advanced_inference) {
        var view_seed_overrides: ?[]DefOps.BindingSeed = null;
        defer if (view_seed_overrides) |seeds| allocator.free(seeds);

        if (fresh_context) |fresh| {
            view_seed_overrides =
                try FreshSelect.seedRecoverHolesFromVarsPool(
                    allocator,
                    fresh.parser,
                    theorem,
                    fresh.theorem_vars,
                    fresh.sort_vars,
                    line_expr,
                    ref_exprs,
                    partial_bindings,
                    view.num_binders,
                    view.binder_map,
                    view.arg_infos,
                    view.concl,
                    view.hyps,
                    view.derived_bindings,
                );
        }

        var seed_setup = switch (try buildViewSeedSetup(
            self,
            allocator,
            env,
            registry,
            theorem,
            rule,
            view,
            .{ .concrete = line_expr },
            ref_exprs,
            partial_bindings,
            view_seed_overrides,
            if (pool_fresh) |*pool| pool.freshVar() else null,
        )) {
            .concrete => |bindings| return bindings,
            .setup => |setup| setup,
        };
        defer seed_setup.deinit(allocator);

        try traceInferenceAttempt(
            self.debug,
            allocator,
            theorem,
            env,
            rule,
            .structural_solver,
            partial_bindings,
            if (seed_setup.seeded_bindings) |stored|
                stored
            else
                partial_bindings,
        );

        const match_mark = scratch.mark();
        const match_result = (if (seed_setup.view_seed_state) |*seed_state|
            inferBindingsByMatchSeedState(
                context,
                seed_state,
                fresh_context,
                ref_exprs,
                line_expr,
                partial_bindings,
                null,
            )
        else
            inferBindingsByRuleMatchSession(
                context,
                seed_setup.session_seeds.?,
                fresh_context,
                ref_exprs,
                line_expr,
                partial_bindings,
                null,
            )) catch |err| failed: {
            // A binder the view was meant to solve is unsolved because the
            // view's derived binding failed; that failure is the diagnosis.
            const reported = if (err == error.MissingBinderAssignment)
                seed_setup.derived_error orelse err
            else
                err;
            try traceInferenceFailure(
                self.debug,
                allocator,
                theorem,
                env,
                rule,
                .structural_solver,
                reported,
                partial_bindings,
                seed_setup.diagnosticBindings(partial_bindings),
            );
            if (reported != err) {
                scratch.discard(match_mark);
                self.setProof(
                    try buildInferenceFailureDiagnostic(
                        allocator,
                        env,
                        theorem,
                        assertion,
                        rule,
                        line,
                        .structural_solver,
                        reported,
                        partial_bindings,
                        seed_setup.diagnosticBindings(partial_bindings),
                        fresh_context,
                        null,
                    ),
                );
                return reported;
            }
            if (self.setProofScratchDiagnosticIfPresent(
                scratch,
                match_mark,
                env,
                theorem,
                if (fresh_context) |fresh| fresh.parser else null,
                if (fresh_context) |fresh| fresh.theorem_vars else null,
                .inference,
                .inference_failed,
                err,
                assertion.name,
                line.label,
                line.application.rule_name,
                line.ruleApplicationSpan(),
            )) {
                return err;
            }
            scratch.discard(match_mark);
            if (err != error.MissingBinderAssignment) return err;
            // The session matches positionally, so an ACUI context can leave
            // a binder unassigned in one member order and not another. The
            // solver below matches modulo order: let it decide.
            break :failed Strategies.RuleMatchResult{ .no_match = null };
        };
        scratch.discard(match_mark);
        switch (match_result) {
            .concrete => |bindings| return bindings,
            .no_match => {},
            .unresolved_dummy_witness => {
                const solver_bindings = if (seed_setup.seeded_bindings) |stored|
                    stored
                else
                    partial_bindings;
                try traceInferenceFailure(
                    self.debug,
                    allocator,
                    theorem,
                    env,
                    rule,
                    .structural_solver,
                    error.UnresolvedDummyWitness,
                    partial_bindings,
                    solver_bindings,
                );
                self.setProof(
                    try buildInferenceFailureDiagnostic(
                        allocator,
                        env,
                        theorem,
                        assertion,
                        rule,
                        line,
                        .structural_solver,
                        error.UnresolvedDummyWitness,
                        partial_bindings,
                        solver_bindings,
                        fresh_context,
                        null,
                    ),
                );
                return error.UnresolvedDummyWitness;
            },
        }

        var solver = InferenceSolver.init(
            allocator,
            env,
            theorem,
            registry,
            rule_id,
            rule,
            &view,
            scratch,
            self.debug,
        );
        defer solver.deinit();
        solver.budget = self.work_budget;
        solver.fresh_var = if (pool_fresh) |*pool| pool.freshVar() else null;
        defer self.recordSolverBranches(solver.peak_branches);
        const solver_bindings = if (seed_setup.seeded_bindings) |stored|
            stored
        else
            partial_bindings;
        const bindings = solver.solve(
            solver_bindings,
            ref_exprs,
            line_expr,
        ) catch |err| {
            try Strategies.reportStructuralSolverFailure(
                self,
                context,
                line,
                &solver,
                err,
                partial_bindings,
                solver_bindings,
                fresh_context,
            );
            return err;
        };

        maybeAddStructuralAmbiguityWarning(self, assertion, line, &solver);
        return bindings;
    }

    try traceInferenceAttempt(
        self.debug,
        allocator,
        theorem,
        env,
        rule,
        .strict_replay,
        partial_bindings,
        partial_bindings,
    );

    const cached_unify = try context.cachedUnify();
    const strict_result = try strictInferBindingsDetailed(
        self,
        allocator,
        env,
        registry,
        theorem,
        assertion,
        rule,
        line,
        partial_bindings,
        ref_exprs,
        line_expr,
        cached_unify,
        fresh_context,
    );
    switch (strict_result) {
        .complete => |bindings| return bindings,
        .failed => |strict_failure| {
            defer allocator.free(strict_failure.partial_bindings);
            if (self.getDiagnostic() != null) return strict_failure.err;
            self.setProof(
                if (strict_failure.unmentioned) |idx|
                    try buildMissingBinderDiagnostic(
                        allocator,
                        env,
                        theorem,
                        assertion,
                        rule,
                        line,
                        .strict_replay,
                        partial_bindings,
                        strict_failure.partial_bindings,
                        idx,
                        fresh_context,
                    )
                else
                    try buildInferenceFailureDiagnostic(
                        allocator,
                        env,
                        theorem,
                        assertion,
                        rule,
                        line,
                        .strict_replay,
                        strict_failure.err,
                        partial_bindings,
                        strict_failure.partial_bindings,
                        fresh_context,
                        strict_failure.mismatch,
                    ),
            );
            return strict_failure.err;
        },
    }
}

fn strictInferBindingsDetailed(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    theorem: *TheoremContext,
    assertion: AssertionStmt,
    rule: *const RuleDecl,
    line: anytype,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
    cached_unify: ?[]const u8,
    fresh_context: ?HiddenWitnessFreshContext,
) !StrictReplayResult {
    const unify = cached_unify orelse
        try Emit.buildRuleUnifyStream(allocator, rule);
    defer if (cached_unify == null) allocator.free(unify);

    var inference = try InferenceContext.init(
        allocator,
        env,
        registry,
        theorem,
        partial_bindings,
        ref_exprs,
        line_expr,
    );
    defer inference.deinit();

    _ = UnifyReplay.run(unify, 0, &inference) catch |err| {
        return .{ .failed = .{
            .err = err,
            .partial_bindings = try clonePartialBindings(
                allocator,
                inference.uheap.items[0..rule.args.len],
            ),
            .mismatch = inference.mismatch,
        } };
    };
    if (inference.ustack.items.len != 0) {
        return .{ .failed = .{
            .err = error.UnifyStackNotEmpty,
            .partial_bindings = try clonePartialBindings(
                allocator,
                inference.uheap.items[0..rule.args.len],
            ),
        } };
    }
    if (inference.next_hyp != 0) {
        return .{ .failed = .{
            .err = error.HypCountMismatch,
            .partial_bindings = try clonePartialBindings(
                allocator,
                inference.uheap.items[0..rule.args.len],
            ),
        } };
    }

    const snapshot = try clonePartialBindings(
        allocator,
        inference.uheap.items[0..rule.args.len],
    );
    errdefer allocator.free(snapshot);

    const bindings = try allocator.alloc(ExprId, rule.args.len);
    errdefer allocator.free(bindings);

    for (0..rule.args.len) |idx| {
        // The caller reports it: often it is no error.
        const binding = snapshot[idx] orelse return .{ .failed = .{
            .err = error.MissingBinderAssignment,
            .partial_bindings = snapshot,
            .unmentioned = idx,
        } };
        validateBindingExpr(
            env,
            theorem,
            rule.args[idx],
            binding,
        ) catch |err| {
            var diag = CompilerDiag.withPhase(.{
                .kind = .generic,
                .err = err,
                .theorem_name = assertion.name,
                .line_label = line.label,
                .rule_name = line.application.rule_name,
                .name = rule.arg_names[idx],
                .span = CompilerDiag.proofBindingDiagnosticSpan(
                    line,
                    rule.arg_names[idx],
                ),
                .detail = .{ .inference_failure = .{
                    .path = .strict_replay,
                    .first_unsolved_binder_name = firstUnsolvedNamedBinder(
                        rule,
                        snapshot,
                    ),
                } },
            }, .inference);
            try addInferenceNotes(
                allocator,
                &diag,
                env,
                theorem,
                rule,
                partial_bindings,
                snapshot,
                fresh_context,
            );
            self.maybeSetProof(diag);
            return .{ .failed = .{
                .err = err,
                .partial_bindings = snapshot,
            } };
        };
        bindings[idx] = binding;
    }
    // Strict replay is only responsible for exact inference plus binder-local
    // sort and boundness checks.  Dependency failures may be repairable by
    // @freshen, so complete bindings must reach theorem-application
    // validation before they are rejected.
    allocator.free(snapshot);
    return .{ .complete = bindings };
}

pub fn inferOptionalBindingsAllowUnresolved(
    self: *CompilerContext,
    context: *const RuleInferenceContext,
    line: anytype,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
    fresh_context: ?HiddenWitnessFreshContext,
    maybe_view: ?ViewDecl,
    use_advanced_inference: bool,
    prefer_structural_solver: bool,
) ![]const ?ExprId {
    const allocator = context.allocator;
    // Without a view the literal match comes first. Where it leaves open only
    // binders that no part mentions, it has read all there is.
    var strict: ?StrictReplayFailure = null;
    defer if (strict) |failure| allocator.free(failure.partial_bindings);
    if (maybe_view == null) {
        switch (try strictInferOptional(self, context, line, partial_bindings, ref_exprs, line_expr, fresh_context)) {
            .complete => |bindings| {
                defer allocator.free(bindings);
                return try concreteBindingsToOptional(allocator, bindings);
            },
            .failed => |failure| strict = failure,
        }
    }

    if (strict == null or strict.?.unmentioned == null) {
        if (inferBindings(
            self,
            context,
            line,
            partial_bindings,
            ref_exprs,
            line_expr,
            fresh_context,
            maybe_view,
            use_advanced_inference,
            prefer_structural_solver,
        )) |bindings| {
            defer allocator.free(bindings);
            return try concreteBindingsToOptional(allocator, bindings);
        } else |err| {
            if (err != error.MissingBinderAssignment) return err;
        }
    }
    self.restoreDiagnostic(null);

    if (maybe_view) |view| {
        if (try inferOptionalBindingsFromViewSeed(
            self,
            context,
            line_expr,
            partial_bindings,
            ref_exprs,
            fresh_context,
            view,
        )) |bindings| {
            return bindings;
        }
        self.restoreDiagnostic(null);
        switch (try strictInferOptional(self, context, line, partial_bindings, ref_exprs, line_expr, fresh_context)) {
            .complete => |bindings| {
                defer allocator.free(bindings);
                return try concreteBindingsToOptional(allocator, bindings);
            },
            .failed => |failure| strict = failure,
        }
    } else if (try hasOmittedStructuralBindings(
        context.env,
        context.registry,
        context.rule,
        partial_bindings,
    )) {
        // A context share left to inference is read modulo ACUI: exact replay
        // pairs a bag's members by position. A binder no reading fixes (one
        // only the premises mention) stays open, and the split is the one the
        // solver prefers, as when every binder is fixed.
        return try structuralReading(self, context, partial_bindings, ref_exprs, line_expr);
    }

    const failure = strict.?;
    if (failure.err != error.MissingBinderAssignment) return failure.err;
    self.restoreDiagnostic(null);
    strict = null;
    return failure.partial_bindings;
}

fn strictInferOptional(
    self: *CompilerContext,
    context: *const RuleInferenceContext,
    line: anytype,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
    fresh_context: ?HiddenWitnessFreshContext,
) !StrictReplayResult {
    return try strictInferBindingsDetailed(
        self,
        context.allocator,
        context.env,
        context.registry,
        context.theorem,
        context.assertion,
        context.rule,
        line,
        partial_bindings,
        ref_exprs,
        line_expr,
        try context.cachedUnify(),
        fresh_context,
    );
}

/// The structural solver's reading of the line modulo ACUI: its solution,
/// or, when some binder stays open in every reading, the reading it
/// prefers with that binder null.
fn structuralReading(
    self: *CompilerContext,
    context: *const RuleInferenceContext,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
) ![]const ?ExprId {
    const allocator = context.allocator;
    var solver = InferenceSolver.init(
        allocator,
        context.env,
        context.theorem,
        context.registry,
        context.rule_id,
        context.rule,
        null,
        context.scratch,
        self.debug,
    );
    defer solver.deinit();
    solver.budget = self.work_budget;
    defer self.recordSolverBranches(solver.peak_branches);
    const bindings = solver.solve(partial_bindings, ref_exprs, line_expr) catch |err| {
        if (err != error.MissingBinderAssignment) return err;
        const undetermined = solver.undetermined orelse return err;
        return try allocator.dupe(?ExprId, undetermined.reading);
    };
    defer allocator.free(bindings);
    return try concreteBindingsToOptional(allocator, bindings);
}

pub fn strictInferBindings(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    theorem: *TheoremContext,
    assertion: AssertionStmt,
    rule: *const RuleDecl,
    line: anytype,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
) ![]const ExprId {
    const result = try strictInferBindingsDetailed(
        self,
        allocator,
        env,
        registry,
        theorem,
        assertion,
        rule,
        line,
        partial_bindings,
        ref_exprs,
        line_expr,
        null,
        null,
    );
    return switch (result) {
        .complete => |bindings| bindings,
        .failed => |failure| {
            defer allocator.free(failure.partial_bindings);
            return failure.err;
        },
    };
}
