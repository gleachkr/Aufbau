//! Binding inference and candidate elaboration: parse explicit
//! bindings, infer the rest, and validate assertions against candidates.

const std = @import("std");
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RuleDecl = @import("../../env.zig").RuleDecl;
const AssertionStmt = @import("../../parse_recovery.zig").AssertionStmt;
const MM0Parser = @import("../../parse_recovery.zig").MM0Parser;
const MathReader = @import("../../parse_recovery.zig").MathReader;
const ExprModule = @import("../../parsed_expr.zig");
const Expr = ExprModule.Expr;
const SourceSpan = ExprModule.SourceSpan;
const ProofScript = @import("../../proof_script.zig");
const ProofLine = ProofScript.ProofLine;
const Ref = ProofScript.Ref;
const RuleApplication = ProofScript.RuleApplication;
const Span = ProofScript.Span;
const Rules = @import("../../rules.zig");
const TemplateExpr = Rules.TemplateExpr;
const TheoremBlock = @import("../../proof_script.zig").TheoremBlock;
const RewriteRegistry = @import("../../rewrite_registry.zig").RewriteRegistry;
const CompilerViews = @import("../../views.zig");
const FreshSelect = @import("../fresh_select.zig");
const AlphaRewrite = @import("../alpha_rewrite.zig");
const RuleCatalog = @import("../rule_catalog.zig");
const ViewDecl = CompilerViews.ViewDecl;
const FreshDecl = FreshSelect.FreshDecl;
const FreshenDecl = FreshSelect.FreshenDecl;
const CompilerDiag = @import("../../diag.zig");
const CompilerContext = @import("../context.zig").CompilerContext;
const HoleInferenceSink = @import("../context.zig").HoleInferenceSink;
const InlineConclusionSink = @import("../context.zig").InlineConclusionSink;
const DiagnosticSink = @import("../diagnostic_sink.zig").DiagnosticSink;
const Canonicalizer = @import("../../normalizer.zig").Canonicalizer;
const ViewTrace = @import("../../view_trace.zig");
const Diagnostic = CompilerDiag.Diagnostic;
const CheckedIr = @import("../../checked_ir.zig");
const CheckedRef = CheckedIr.CheckedRef;
const Inference = @import("../inference.zig");
const Matching = @import("./matching.zig");
const DiagNotes = @import("./diag_notes.zig");
const FreshenRetry = @import("./freshen_retry.zig");
const CompilerVars = @import("../vars.zig");
const SortVarRegistry = CompilerVars.SortVarRegistry;
const Holes = @import("../holes.zig");
const Unknowns = @import("./unknowns.zig").Unknowns;
const Idents = @import("../../idents.zig");
const OpenTerms = @import("../inference/open_terms.zig");
const InlineHints = @import("./inline_hints.zig");
const AcuiSupport = @import("../../acui_support.zig");
const AcuiBag = @import("../../acui_bag.zig");
const addFallbackFailureNote = DiagNotes.addFallbackFailureNote;
const concreteMatchFailureSpan = DiagNotes.concreteMatchFailureSpan;
const setHoleyInferenceDiagnostic = DiagNotes.setHoleyInferenceDiagnostic;
const addHoleConcreteMatchNotes = DiagNotes.addHoleConcreteMatchNotes;
const addComparisonSnapshotNotes = DiagNotes.addComparisonSnapshotNotes;
const addFreshenAttemptNotes = DiagNotes.addFreshenAttemptNotes;
const addBoundaryAttemptNotes = DiagNotes.addBoundaryAttemptNotes;
const applyFreshenedRuleLine = FreshenRetry.applyFreshenedRuleLine;
const findRuleArgIndex = Idents.findRuleArgIndex;

const NameExprMap = @import("./types.zig").NameExprMap;
const LineAssertion = @import("./types.zig").LineAssertion;
const CandidateElaboration = @import("./types.zig").CandidateElaboration;
const ApplicationLine = @import("./types.zig").ApplicationLine;
const getDiagnostic = @import("./types.zig").getDiagnostic;
const restoreDiagnostic = @import("./types.zig").restoreDiagnostic;

pub fn resolveLineAssertionForBindings(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    assertion: AssertionStmt,
    line: ApplicationLine,
    rule: *const RuleDecl,
    line_assertion: LineAssertion,
    bindings: []const ExprId,
) !ExprId {
    return switch (line_assertion) {
        .concrete => |line_expr| line_expr,
        .implicit_whole_conclusion => try theorem.instantiateTemplate(
            rule.concl,
            bindings,
        ),
        .holey => |holey| blk: {
            const expected_line = try theorem.instantiateTemplate(
                rule.concl,
                bindings,
            );
            break :blk try validateHoleyAssertionAgainstCandidate(
                self,
                allocator,
                parser,
                theorem,
                env,
                registry,
                assertion,
                line,
                holey.stated,
                expected_line,
            );
        },
    };
}

fn requireConcreteBindingsWithDiagnostic(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    env: *const GlobalEnv,
    theorem: *const TheoremContext,
    assertion: AssertionStmt,
    rule: *const RuleDecl,
    line: ApplicationLine,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
) ![]const ExprId {
    if (!Inference.hasOmittedBindings(partial_bindings)) {
        return try Inference.requireConcreteBindings(allocator, partial_bindings);
    }
    // Report a binder the refs leave open too, not merely the first one
    // without an explicit value: `or_l [q []]` fixes `a`, so `b` is missing.
    const inferred = try allocator.dupe(?ExprId, partial_bindings);
    defer allocator.free(inferred);
    const snap = try allocator.alloc(?ExprId, inferred.len);
    defer allocator.free(snap);
    if (rule.hyps.len == ref_exprs.len) {
        for (rule.hyps, ref_exprs) |hyp, ref_expr| {
            @memcpy(snap, inferred);
            if (!theorem.matchTemplate(hyp, ref_expr, inferred)) @memcpy(inferred, snap);
        }
    }
    const reported = if (std.mem.indexOfScalar(?ExprId, inferred, null) != null)
        inferred
    else
        partial_bindings;
    const idx = std.mem.indexOfScalar(?ExprId, reported, null).?;
    self.setProof(
        try Inference.buildMissingBinderDiagnostic(
            allocator,
            env,
            theorem,
            assertion,
            rule,
            line,
            .strict_replay,
            partial_bindings,
            reported,
            idx,
            null,
        ),
    );
    return error.MissingBinderAssignment;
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

pub fn inferCandidateOptionalBindings(
    self: *CompilerContext,
    context: *const Inference.RuleInferenceContext,
    line: ApplicationLine,
    line_assertion: LineAssertion,
    partial_bindings: []const ?ExprId,
    base_ref_exprs: []const ExprId,
    expected_conclusion_hint: ?ExprId,
    fresh_context: Inference.HiddenWitnessFreshContext,
    maybe_view: ?ViewDecl,
    had_omitted: bool,
    rule_has_advanced_inference: bool,
    use_advanced_inference: bool,
    has_omitted_structural: bool,
    prefer_structural_solver: bool,
) ![]const ?ExprId {
    const allocator = context.allocator;
    switch (line_assertion) {
        .concrete => |line_expr| {
            if (had_omitted) {
                return try Inference.inferOptionalBindingsAllowUnresolved(
                    self,
                    context,
                    line,
                    partial_bindings,
                    base_ref_exprs,
                    line_expr,
                    fresh_context,
                    maybe_view,
                    use_advanced_inference,
                    prefer_structural_solver,
                );
            }
        },
        .holey => |holey| {
            if (had_omitted) {
                return inferHoleyOptionalBindingsForProbe(
                    context,
                    partial_bindings,
                    base_ref_exprs,
                    maybe_view,
                    holey,
                ) catch |err| {
                    if (err != error.UnifyMismatch and err != error.HoleyInferenceMismatch) return err;
                    // The exact matcher reads the goal only as written. A
                    // rule whose conclusion meets it modulo ACUI or a
                    // definition is read as a holey line's check reads it,
                    // minting no hidden witness: a probe may be abandoned.
                    const bindings = Inference.inferBindingsFromHoleyAdvanced(
                        self,
                        context,
                        line,
                        partial_bindings,
                        base_ref_exprs,
                        holey,
                        maybe_view,
                        null,
                    ) catch |advanced_err| {
                        if (advanced_err == error.OutOfMemory) return advanced_err;
                        restoreDiagnostic(self, null);
                        return err;
                    };
                    defer allocator.free(bindings);
                    restoreDiagnostic(self, null);
                    return try concreteBindingsToOptional(allocator, bindings);
                };
            }
        },
        .implicit_whole_conclusion => {},
    }

    const concrete = try inferCandidateBindings(
        self,
        context,
        line,
        line_assertion,
        partial_bindings,
        base_ref_exprs,
        expected_conclusion_hint,
        fresh_context,
        maybe_view,
        had_omitted,
        rule_has_advanced_inference,
        use_advanced_inference,
        has_omitted_structural,
        prefer_structural_solver,
    );
    defer allocator.free(concrete);
    return try concreteBindingsToOptional(allocator, concrete);
}

fn inferHoleyOptionalBindingsForProbe(
    context: *const Inference.RuleInferenceContext,
    partial_bindings: []const ?ExprId,
    base_ref_exprs: []const ExprId,
    maybe_view: ?ViewDecl,
    holey: Holes.HoleyLine,
) ![]const ?ExprId {
    const allocator = context.allocator;
    const theorem = context.theorem;
    const rule = context.rule;
    const optional = try allocator.dupe(?ExprId, partial_bindings);
    errdefer allocator.free(optional);

    for (rule.hyps, base_ref_exprs) |hyp, ref_expr| {
        if (!theorem.matchTemplate(hyp, ref_expr, optional)) {
            return error.UnifyMismatch;
        }
    }

    if (maybe_view) |view| {
        CompilerViews.applyViewBindingsHoleyConclusion(
            allocator,
            theorem,
            context.env,
            context.registry,
            &view,
            holey.interned,
            base_ref_exprs,
            optional,
            null,
            null,
            false,
        ) catch |err| {
            if (err == error.OutOfMemory) return err;
            try matchRawTemplateToHoleyConclusion(theorem, rule, optional, holey.surface);
        };
    } else {
        try matchRawTemplateToHoleyConclusion(theorem, rule, optional, holey.surface);
    }
    // As when the goal is probed as the statement it is, a variable facing
    // a part with a hole in it, which the match above leaves open, is that
    // part; only bare holes are left for the rule to fill.
    if (holey.interned) |interned| {
        try Holes.bindHoleyParts(theorem, context.env, context.registry, rule, holey.surface, interned, optional);
    }

    return optional;
}

fn matchRawTemplateToHoleyConclusion(
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    bindings: []?ExprId,
    holey: *const Expr,
) !void {
    if (!try Holes.matchTemplateToSurface(theorem, rule.concl, holey, bindings, null))
        return error.HoleyInferenceMismatch;
}

pub fn validateOptionalBindingsForProbe(
    self: *CompilerContext,
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    parser: ?*const MM0Parser,
    theorem_vars: ?*const NameExprMap,
    assertion: AssertionStmt,
    line: ApplicationLine,
    rule: *const RuleDecl,
    bindings: []const ?ExprId,
) !void {
    var all_resolved = true;
    for (bindings, 0..) |binding, idx| {
        const expr = binding orelse {
            all_resolved = false;
            continue;
        };
        Inference.validateBindingExpr(
            env,
            theorem,
            rule.args[idx],
            expr,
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
            }, .inference);
            var note_bufs: Inference.BindingValidationNoteBufs = .{};
            Inference.attachBindingValidationNotes(
                &diag,
                &note_bufs,
                env,
                theorem,
                parser,
                theorem_vars,
                rule.args[idx],
                expr,
                err,
            );
            self.setProof(diag);
            return err;
        };
    }
    if (!all_resolved) {
        if (try Inference.firstPartialDepViolation(
            env,
            theorem,
            rule.args,
            rule.arg_names,
            bindings,
        )) |found_detail| {
            var detail = found_detail;
            var text_bufs: Inference.DepViolationTextBufs = .{};
            Inference.attachDepViolationBindingTexts(
                &text_bufs,
                env,
                theorem,
                parser,
                theorem_vars,
                &detail,
                bindings[detail.first_arg_idx],
                bindings[detail.second_arg_idx],
            );
            self.setProof(CompilerDiag.withPhase(.{
                .kind = .generic,
                .err = error.DepViolation,
                .theorem_name = assertion.name,
                .line_label = line.label,
                .rule_name = line.application.rule_name,
                .span = line.ruleApplicationSpan(),
                .detail = .{ .dep_violation = detail },
            }, .theorem_application));
            return error.DepViolation;
        }
        return;
    }

    const concrete = try Inference.requireConcreteBindings(
        theorem.allocator,
        bindings,
    );
    defer theorem.allocator.free(concrete);
    try Inference.validateResolvedBindingsWithDebug(
        self,
        self.debug,
        env,
        theorem,
        parser,
        theorem_vars,
        assertion,
        line,
        rule,
        concrete,
    );
}

/// A rule argument stated under a term with no `@congr` meets the line
/// there exactly as written, since no conversion reaches inside that term.
/// Inference settles an ACUI bag only up to the order of its members, so an
/// inferred argument such a site writes in another order takes the site's.
/// Returns `bindings` itself when no argument changes, else a copy.
fn pinUncongruentBindings(
    context: *const Inference.RuleInferenceContext,
    partial_bindings: []const ?ExprId,
    ref_exprs: []const ExprId,
    line_expr: ExprId,
    bindings: []const ExprId,
) ![]const ExprId {
    const Pinner = struct {
        context: *const Inference.RuleInferenceContext,
        partial_bindings: []const ?ExprId,
        bindings: []const ExprId,
        pinned: ?[]ExprId = null,
        support: AcuiSupport.Context,

        fn visit(
            pinner: *@This(),
            template: TemplateExpr,
            actual: ExprId,
            pinned: bool,
        ) anyerror!void {
            switch (template) {
                .binder => |idx| {
                    if (!pinned or pinner.partial_bindings[idx] != null) return;
                    const bound = pinner.bindings[idx];
                    if (bound == actual) return;
                    if (!try pinner.support.isRearrangement(bound, actual)) return;
                    const pinned_bindings = pinner.pinned orelse blk: {
                        const copy = try pinner.context.allocator.dupe(
                            ExprId,
                            pinner.bindings,
                        );
                        pinner.pinned = copy;
                        pinner.bindings = copy;
                        break :blk copy;
                    };
                    pinned_bindings[idx] = actual;
                },
                .app => |app| {
                    const node = pinner.context.theorem.interner.node(actual);
                    const actual_app = switch (node.*) {
                        .app => |value| value,
                        .variable, .placeholder => return,
                    };
                    if (actual_app.term_id != app.term_id or
                        actual_app.args.len != app.args.len) return;
                    const inner = pinned or
                        pinner.context.registry.getCongruenceRule(app.term_id) == null;
                    for (app.args, actual_app.args) |arg, actual_arg| {
                        try pinner.visit(arg, actual_arg, inner);
                    }
                },
            }
        }
    };
    var pinner: Pinner = .{
        .context = context,
        .partial_bindings = partial_bindings,
        .bindings = bindings,
        .support = AcuiSupport.Context.init(
            context.allocator,
            context.theorem,
            context.env,
            context.registry,
        ),
    };
    defer pinner.support.deinit();
    const rule = context.rule;
    try pinner.visit(rule.concl, line_expr, false);
    if (rule.hyps.len == ref_exprs.len) {
        for (rule.hyps, ref_exprs) |hyp, ref_expr| {
            try pinner.visit(hyp, ref_expr, false);
        }
    }
    return pinner.bindings;
}

pub fn inferCandidateBindings(
    self: *CompilerContext,
    context: *const Inference.RuleInferenceContext,
    line: ApplicationLine,
    line_assertion: LineAssertion,
    partial_bindings: []const ?ExprId,
    base_ref_exprs: []const ExprId,
    expected_conclusion_hint: ?ExprId,
    fresh_context: Inference.HiddenWitnessFreshContext,
    maybe_view: ?ViewDecl,
    had_omitted: bool,
    rule_has_advanced_inference: bool,
    use_advanced_inference: bool,
    has_omitted_structural: bool,
    prefer_structural_solver: bool,
) ![]const ExprId {
    const allocator = context.allocator;
    const env = context.env;
    const registry = context.registry;
    const theorem = context.theorem;
    const assertion = context.assertion;
    const rule = context.rule;

    return switch (line_assertion) {
        .holey => |holey| blk: {
            const has_structural_hole = try Holes.containsStructuralHole(
                env,
                registry,
                holey.surface,
            );
            // Exact refs can identify a candidate before the visible holey
            // assertion is checked.  Keep this shortcut conservative: it must
            // solve every binder, and it must not bypass structural-hole
            // inference such as `_ctx` ACUI minimal-residual solving.
            if (had_omitted and
                !has_structural_hole and
                !prefer_structural_solver)
            {
                if (try Inference.inferBindingsFromRefsOnly(
                    allocator,
                    theorem,
                    rule,
                    partial_bindings,
                    base_ref_exprs,
                )) |refs_only_bindings| {
                    break :blk refs_only_bindings;
                }
            }

            const use_holey_advanced = had_omitted and
                (rule_has_advanced_inference or has_structural_hole);
            if (use_holey_advanced) {
                break :blk Inference.inferBindingsFromHoleyAdvanced(
                    self,
                    context,
                    line,
                    partial_bindings,
                    base_ref_exprs,
                    holey,
                    maybe_view,
                    fresh_context,
                ) catch |err| {
                    if (getDiagnostic(self) == null) {
                        try setHoleyInferenceDiagnostic(
                            self,
                            allocator,
                            env,
                            theorem,
                            assertion,
                            line,
                            rule,
                            holey.surface,
                            err,
                            .{},
                            fresh_context,
                        );
                    }
                    return err;
                };
            }
            if (!had_omitted) {
                break :blk try Inference.requireConcreteBindings(
                    allocator,
                    partial_bindings,
                );
            }
            var hole_report = Holes.InferenceReport{};
            break :blk Holes.inferBindingsFromAssertionDetailed(
                allocator,
                theorem,
                rule,
                partial_bindings,
                base_ref_exprs,
                holey.surface,
                &hole_report,
            ) catch |err| {
                // The lightweight hole matcher is deliberately exact.  If
                // the visible assertion is too holey, exact ref replay can
                // fail before it gets to the candidate conclusion, even when
                // transparent rule matching would identify a unique concrete
                // candidate from the refs.  Try that def-aware path before
                // reporting the exact matcher's failure.
                if (err == error.UnifyMismatch or
                    err == error.HoleyInferenceMismatch)
                {
                    if (Inference.inferBindingsFromHoleyAdvanced(
                        self,
                        context,
                        line,
                        partial_bindings,
                        base_ref_exprs,
                        holey,
                        maybe_view,
                        fresh_context,
                    )) |bindings| {
                        restoreDiagnostic(self, null);
                        break :blk bindings;
                    } else |_| {
                        restoreDiagnostic(self, null);
                    }
                }
                try setHoleyInferenceDiagnostic(
                    self,
                    allocator,
                    env,
                    theorem,
                    assertion,
                    line,
                    rule,
                    holey.surface,
                    err,
                    hole_report,
                    fresh_context,
                );
                return err;
            };
        },
        .implicit_whole_conclusion => blk: {
            if (had_omitted) {
                // A hint from a holey goal has holes in it (meta wildcards,
                // `InlineHints.isHoleyGoalHint`): solve against it as a holey
                // line, since exact replay skips a whole repeated subterm
                // that holds a hole, ACUI guesses included.
                const holey_goal_hint = if (expected_conclusion_hint) |hint|
                    InlineHints.isHoleyGoalHint(theorem, hint)
                else
                    false;
                if (expected_conclusion_hint) |hint| holey_hint: {
                    if (!holey_goal_hint) break :holey_hint;
                    if (try Inference.tryInferHoleyStructuralSolver(
                        self,
                        context,
                        line,
                        partial_bindings,
                        base_ref_exprs,
                        hint,
                        null,
                        maybe_view,
                    )) |hint_bindings| {
                        restoreDiagnostic(self, null);
                        break :blk hint_bindings;
                    }
                    if (try Inference.tryInferHoleyHintBySession(
                        context,
                        partial_bindings,
                        base_ref_exprs,
                        hint,
                        fresh_context,
                    )) |hint_bindings| {
                        restoreDiagnostic(self, null);
                        break :blk hint_bindings;
                    }
                }
                if (expected_conclusion_hint) |hint| plain_hint: {
                    if (holey_goal_hint) break :plain_hint;
                    if (Inference.inferBindings(
                        self,
                        context,
                        line,
                        partial_bindings,
                        base_ref_exprs,
                        hint,
                        fresh_context,
                        maybe_view,
                        use_advanced_inference,
                        prefer_structural_solver,
                    )) |hint_bindings| {
                        restoreDiagnostic(self, null);
                        break :blk hint_bindings;
                    } else |err| {
                        if (err == error.OutOfMemory) return err;
                        restoreDiagnostic(self, null);
                    }
                }
                if (maybe_view) |view| {
                    const seeded = try allocator.dupe(
                        ?ExprId,
                        partial_bindings,
                    );
                    defer allocator.free(seeded);
                    const view_applied = if (CompilerViews.applyViewBindingsRefsOnly(
                        allocator,
                        theorem,
                        env,
                        registry,
                        &view,
                        base_ref_exprs,
                        seeded,
                        null,
                        null,
                        self.debug.views,
                    ))
                        true
                    else |err| blk_view: {
                        if (err == error.OutOfMemory) return err;
                        break :blk_view false;
                    };
                    if (view_applied) {
                        if (!Inference.hasOmittedBindings(seeded)) {
                            break :blk try Inference.requireConcreteBindings(
                                allocator,
                                seeded,
                            );
                        }
                        if (try Inference.inferBindingsFromRefsOnly(
                            allocator,
                            theorem,
                            rule,
                            seeded,
                            base_ref_exprs,
                        )) |refs_only_bindings| {
                            break :blk refs_only_bindings;
                        }
                    }
                }
                // For implicit chained applications, an exact refs-only
                // result can commit to a non-minimal structural residual
                // before the enclosing application can validate it. Let the
                // structural path see the whole constraint set instead.
                if (!has_omitted_structural or !use_advanced_inference) {
                    if (try Inference.inferBindingsFromRefsOnly(
                        allocator,
                        theorem,
                        rule,
                        partial_bindings,
                        base_ref_exprs,
                    )) |refs_only_bindings| {
                        break :blk refs_only_bindings;
                    }
                }
                // Keep the cheap exact path above for ordinary inline
                // applications. If normalized or view-backed rules remain
                // underdetermined, treat the implicit conclusion like a
                // whole-line hole so structural hypothesis constraints can
                // recover hidden binders, e.g. an ACUI context for `nd`, or
                // a formula the exact path could not read out of an ACUI
                // context (`a` in `g , a ⊢ b` with `g` given as `∅`).
                if (use_advanced_inference or
                    try Inference.hasOmittedStructuralMember(
                        env,
                        registry,
                        rule,
                        partial_bindings,
                    ))
                {
                    const whole_hole = Expr{ .hole = .{
                        .sort = try templateSort(env, rule, rule.concl),
                        .token = "<implicit>",
                    } };
                    const whole_line = Holes.HoleyLine{
                        .surface = &whole_hole,
                        .stated = &whole_hole,
                        .interned = null,
                    };
                    // A holey hint that failed as a whole may still fix some
                    // binders (the context of `¬D ⊢ ‹hole›`); without them
                    // the whole-hole solve can pick another ACUI split.
                    // Hints stay advisory: on failure fall through.
                    if (expected_conclusion_hint) |hint| {
                        if (try InlineHints.seedBindingsFromHoleyHint(
                            allocator,
                            theorem,
                            registry,
                            rule,
                            hint,
                            partial_bindings,
                        )) |seeded| {
                            defer allocator.free(seeded);
                            if (Inference.inferBindingsFromHoleyAdvanced(
                                self,
                                context,
                                line,
                                seeded,
                                base_ref_exprs,
                                whole_line,
                                maybe_view,
                                fresh_context,
                            )) |bindings| {
                                restoreDiagnostic(self, null);
                                break :blk bindings;
                            } else |err| {
                                if (err == error.OutOfMemory) return err;
                                restoreDiagnostic(self, null);
                            }
                        }
                    }
                    break :blk try Inference.inferBindingsFromHoleyAdvanced(
                        self,
                        context,
                        line,
                        partial_bindings,
                        base_ref_exprs,
                        whole_line,
                        maybe_view,
                        fresh_context,
                    );
                }
            }
            break :blk try requireConcreteBindingsWithDiagnostic(
                self,
                allocator,
                env,
                theorem,
                assertion,
                rule,
                line,
                partial_bindings,
                base_ref_exprs,
            );
        },
        .concrete => |line_expr| blk: {
            if (had_omitted) {
                const inferred = try Inference.inferBindings(
                    self,
                    context,
                    line,
                    partial_bindings,
                    base_ref_exprs,
                    line_expr,
                    fresh_context,
                    maybe_view,
                    use_advanced_inference,
                    prefer_structural_solver,
                );
                break :blk try pinUncongruentBindings(
                    context,
                    partial_bindings,
                    base_ref_exprs,
                    line_expr,
                    inferred,
                );
            }
            break :blk try Inference.requireConcreteBindings(
                allocator,
                partial_bindings,
            );
        },
    };
}

fn templateSort(
    env: *const GlobalEnv,
    rule: *const RuleDecl,
    template: TemplateExpr,
) !u7 {
    const sort_name = switch (template) {
        .binder => |idx| rule.args[idx].sort_name,
        .app => |app| blk: {
            if (app.term_id >= env.terms.items.len) return error.UnknownTerm;
            break :blk env.terms.items[app.term_id].ret_sort_name;
        },
    };
    const sort_id = env.sort_names.get(sort_name) orelse {
        return error.UnknownSort;
    };
    return @intCast(sort_id);
}

pub fn elaborateCandidateLine(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    assertion: AssertionStmt,
    line: ApplicationLine,
    rule: *const RuleDecl,
    line_assertion: LineAssertion,
    resolved_bindings: []const ExprId,
) !CandidateElaboration {
    const raw_conclusion = try theorem.instantiateTemplate(
        rule.concl,
        resolved_bindings,
    );
    const displayed_conclusion = switch (line_assertion) {
        .concrete => |line_expr| line_expr,
        .implicit_whole_conclusion => raw_conclusion,
        .holey => |holey| try validateHoleyAssertionAgainstCandidate(
            self,
            allocator,
            parser,
            theorem,
            env,
            registry,
            assertion,
            line,
            holey.stated,
            raw_conclusion,
        ),
    };
    return .{
        .resolved_bindings = resolved_bindings,
        .raw_conclusion = raw_conclusion,
        .displayed_conclusion = displayed_conclusion,
    };
}

fn validateHoleyAssertionAgainstCandidate(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    assertion: AssertionStmt,
    line: ApplicationLine,
    holey: *const Expr,
    expected_line: ExprId,
) !ExprId {
    // Prefer the raw instantiated conclusion when the holey surface permits
    // it. A whole-line hole such as `_wff` can match anything; returning the
    // normalized form there hides the rule's raw constructor from later
    // omitted-binder inference that uses this line as a ref. If the raw shape
    // does not match the visible surface, normalized and materialized checks
    // below still handle normalized conclusions.
    var hole_report = Holes.ConcreteMatchReport{};
    if (try Holes.matchesConcrete(
        allocator,
        parser,
        theorem,
        env,
        holey,
        expected_line,
        &hole_report,
    )) {
        return expected_line;
    }

    var canonicalizer = Canonicalizer.init(allocator, theorem, registry, env, {});
    defer canonicalizer.deinit();
    const normalized_line = try canonicalizer.canonicalizeWithFreshBudget(expected_line);
    if (normalized_line != expected_line) {
        var normalized_report = Holes.ConcreteMatchReport{};
        if (try Holes.matchesConcrete(
            allocator,
            parser,
            theorem,
            env,
            holey,
            normalized_line,
            &normalized_report,
        )) {
            return normalized_line;
        }
        hole_report = normalized_report;
    }

    // Each fill below is computed once. When the normalized line differs,
    // `can_materialize` holds, and a positional fill of `expected_line` that
    // is not null is returned at once.
    const can_materialize = normalized_line != expected_line or
        try Holes.containsStructuralHole(env, registry, holey);
    if (can_materialize) {
        var materialized_report = Holes.ConcreteMatchReport{};
        const positional = try Holes.materializeSurfaceWithCandidate(
            parser,
            theorem,
            env,
            holey,
            expected_line,
            &materialized_report,
        );
        if (try fillAcuiIfPositionalMisses(
            parser,
            theorem,
            env,
            registry,
            &canonicalizer,
            holey,
            expected_line,
            positional,
        )) |framed_line| return framed_line;
        if (positional) |materialized_line| {
            return materialized_line;
        } else if (materialized_report.failure != null) {
            hole_report = materialized_report;
        }
    }

    // The visible parts can equal the candidate only up to ACUI (a context
    // the rule rebuilt from a child's conclusion comes back in the child's
    // association and member order, not the line's) or after unfolding a
    // definition the line keeps folded: `img f _set` against the rule's
    // `sep z B (R f z)`. Keep the line's visible structure when the filled
    // line meets the candidate; the conclusion line then bridges it to the
    // raw conclusion. (The fill of `expected_line` is null here when it
    // differs from `normalized_line`.)
    var acui_report = Holes.ConcreteMatchReport{};
    const normalized_fill = if (normalized_line == expected_line and can_materialize)
        null
    else
        try Holes.materializeSurfaceWithCandidate(
            parser,
            theorem,
            env,
            holey,
            normalized_line,
            &acui_report,
        );
    if (normalized_fill) |materialized_line| {
        if (try Holes.meets(&canonicalizer, normalized_line, materialized_line)) return materialized_line;
    }

    const general_report = if (hole_report.failure) |failure|
        failure == .visible_structure_mismatch
    else
        true;
    if (general_report) {
        if (try Holes.acuiFrameObstacle(
            allocator,
            env,
            registry,
            holey,
        )) |obstacle| {
            hole_report = .{ .failure = obstacle };
        }
    }
    var diag = CompilerDiag.withPhase(.{
        .kind = .conclusion_mismatch,
        .err = error.HoleConclusionMismatch,
        .theorem_name = assertion.name,
        .line_label = line.label,
        .rule_name = line.application.rule_name,
        .span = concreteMatchFailureSpan(line, hole_report) orelse
            line.assertion_span,
    }, .theorem_application);
    addHoleConcreteMatchNotes(&diag, line, hole_report);
    self.setProof(diag);
    return error.HoleConclusionMismatch;
}

/// The out-of-order fill of the line's ACUI combinations, when the
/// positional fill does not meet `candidate` (`Holes.meets`) and the
/// out-of-order one does.
/// Null leaves the positional fill to the later checks, as before.
fn fillAcuiIfPositionalMisses(
    parser: *MM0Parser,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    canonicalizer: *Canonicalizer,
    holey: *const Expr,
    candidate: ExprId,
    positional: ?ExprId,
) !?ExprId {
    if (!registry.hasStructuralCombiners()) return null;
    if (positional) |materialized_line| {
        if (try Holes.meets(canonicalizer, candidate, materialized_line)) return null;
    }
    const framed_line = try Holes.materializeSurfaceModuloAcui(
        parser,
        theorem,
        env,
        registry,
        canonicalizer,
        holey,
        candidate,
        null,
    ) orelse return null;
    return if (try Holes.meets(canonicalizer, candidate, framed_line)) framed_line else null;
}

pub fn parseBindings(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    sort_vars: *const SortVarRegistry,
    theorem_name: []const u8,
    rule: *const RuleDecl,
    application: RuleApplication,
    line: ApplicationLine,
    unknowns: ?*Unknowns,
) ![]?ExprId {
    for (rule.arg_names) |arg_name| {
        if (arg_name == null) {
            self.setProof(CompilerDiag.withPhase(.{
                .kind = .generic,
                .err = error.UnnamedRuleBinder,
                .theorem_name = theorem_name,
                .line_label = line.label,
                .rule_name = application.rule_name,
                .span = application.ruleApplicationSpan(),
            }, .theorem_application));
            return error.UnnamedRuleBinder;
        }
    }

    const bindings = try allocator.alloc(?ExprId, rule.args.len);
    @memset(bindings, null);
    const assigned = try allocator.alloc(bool, rule.args.len);
    defer allocator.free(assigned);
    @memset(assigned, false);

    for (application.arg_bindings) |binding| {
        const arg_index = findRuleArgIndex(rule, binding.name) orelse {
            self.setProof(CompilerDiag.withPhase(.{
                .kind = .unknown_binder_name,
                .err = error.UnknownBinderName,
                .theorem_name = theorem_name,
                .line_label = line.label,
                .rule_name = application.rule_name,
                .name = binding.name,
                .span = binding.span,
            }, .theorem_application));
            return error.UnknownBinderName;
        };
        if (assigned[arg_index]) {
            self.setProof(CompilerDiag.withPhase(.{
                .kind = .duplicate_binder_assignment,
                .err = error.DuplicateBinderAssignment,
                .theorem_name = theorem_name,
                .line_label = line.label,
                .rule_name = application.rule_name,
                .name = binding.name,
                .span = binding.span,
            }, .theorem_application));
            return error.DuplicateBinderAssignment;
        }

        const expr = blk: {
            var reader = MathReader.init(allocator);
            defer reader.deinit();
            try CompilerVars.readMath(
                parser,
                theorem,
                theorem_vars,
                sort_vars,
                &reader,
                binding.formula.text,
            );
            break :blk parser.parseHoleyArg(&reader, theorem_vars, rule.args[arg_index]);
        } catch |err| {
            var diag = CompilerDiag.proofMathParseDiagnostic(
                parser,
                .parse_binding,
                err,
                theorem_name,
                line.label,
                application.rule_name,
                binding.name,
                binding.formula.span,
            );
            DiagNotes.attachSortRetryNote(
                &diag,
                parser,
                theorem_vars,
                rule.args[arg_index],
                binding.formula.text,
            );
            self.setProof(diag);
            return err;
        };
        assigned[arg_index] = true;
        // A value with holes, once the names earlier lines fixed are
        // written in, is left to inference; the walk then checks the
        // binder's value against it (`LineWalk.checkHoleyBindings`).
        const value = if (unknowns) |known| try known.substitute(allocator, theorem, parser, expr, .binding) else expr;
        if (Holes.contains(value)) continue;
        bindings[arg_index] = try theorem.internParsedExpr(value);
    }

    return bindings;
}

/// The deps of what a line asserts before its `@fresh` binders are chosen.
/// An inline sub-proof writes no assertion: it asserts the goal its parent
/// expects (`expected_conclusion_hint`) and its known conclusion parts.
pub fn lineAssertionKnownDeps(
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    partial_bindings: []const ?ExprId,
) !u55 {
    return switch (line_assertion) {
        .concrete => |expr_id| (try Inference.exprInfo(
            env,
            theorem,
            expr_id,
        )).deps,
        .holey => |holey| holey.surface.deps(),
        .implicit_whole_conclusion => blk: {
            var deps = try templateKnownDeps(
                env,
                theorem,
                rule.concl,
                partial_bindings,
            );
            if (expected_conclusion_hint) |hint| {
                deps |= (try Inference.exprInfo(env, theorem, hint)).deps;
            }
            break :blk deps;
        },
    };
}

fn templateKnownDeps(
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    template: TemplateExpr,
    partial_bindings: []const ?ExprId,
) !u55 {
    return switch (template) {
        .binder => |idx| blk: {
            const expr_id = partial_bindings[idx] orelse break :blk 0;
            break :blk (try Inference.exprInfo(
                env,
                theorem,
                expr_id,
            )).deps;
        },
        .app => |app| blk: {
            var deps: u55 = 0;
            for (app.args) |arg| {
                deps |= try templateKnownDeps(
                    env,
                    theorem,
                    arg,
                    partial_bindings,
                );
            }
            break :blk deps;
        },
    };
}

/// The deps of what a line asserts, for checking its `@fresh` choices. A
/// written line counts what it elaborated to, holes filled: a hole the fresh
/// variable fills is an error (`fail_hole_fresh_postfill`). An inline
/// application writes no line, and what it elaborated to is built from the
/// choice (`[z/b] p`, with `p` abstracted over `z`), so it always mentions
/// the fresh variable; it counts what `applyFreshBindings` saw instead.
fn freshCheckLineDeps(
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    elaborated_line: ExprId,
    partial_bindings: []const ?ExprId,
) !u55 {
    return switch (line_assertion) {
        .concrete, .holey => try theorem.exprDeps(elaborated_line, .{}),
        .implicit_whole_conclusion => try lineAssertionKnownDeps(
            env,
            theorem,
            rule,
            line_assertion,
            expected_conclusion_hint,
            partial_bindings,
        ),
    };
}

/// Reject a `@fresh` choice that occurs in the line's inputs: what the line
/// asserts (`freshCheckLineDeps`, from `line_assertion`, the goal the parent
/// expects and the conclusion the line elaborated to), its refs, and its
/// explicit bindings.
pub fn validateFreshBindingsAgainstLine(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    theorem_name: []const u8,
    rule: *const RuleDecl,
    line: ApplicationLine,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    elaborated_line: ExprId,
    ref_exprs: []const ExprId,
    partial_bindings: []const ?ExprId,
    resolved_bindings: []const ExprId,
    fresh_list: []const FreshDecl,
) !void {
    const optional_bindings = try allocator.dupe(?ExprId, partial_bindings);
    defer allocator.free(optional_bindings);
    for (fresh_list) |fresh| {
        optional_bindings[fresh.target_arg_idx] = null;
    }

    const used_deps = try FreshSelect.collectUsedDepsFromLineDeps(
        theorem,
        try freshCheckLineDeps(
            env,
            theorem,
            rule,
            line_assertion,
            expected_conclusion_hint,
            elaborated_line,
            optional_bindings,
        ),
        ref_exprs,
        optional_bindings,
        0,
    );
    for (fresh_list) |fresh| {
        if (partial_bindings[fresh.target_arg_idx] != null) continue;
        const selected = resolved_bindings[fresh.target_arg_idx];
        const selected_deps = (try Inference.exprInfo(
            env,
            theorem,
            selected,
        )).deps;
        if ((used_deps & selected_deps) == 0) continue;
        self.setProof(CompilerDiag.withPhase(.{
            .kind = .parse_fresh,
            .err = error.FreshNoAvailableVar,
            .theorem_name = theorem_name,
            .line_label = line.label,
            .rule_name = line.application.rule_name,
            .name = rule.arg_names[fresh.target_arg_idx].?,
            .span = line.ruleApplicationSpan(),
        }, .theorem_application));
        return error.FreshNoAvailableVar;
    }
}

pub fn applyFreshBindings(
    self: *CompilerContext,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    sort_vars: *const SortVarRegistry,
    theorem_name: []const u8,
    rule: *const RuleDecl,
    line: ApplicationLine,
    line_deps: u55,
    ref_exprs: []const ExprId,
    bindings: []?ExprId,
    fresh_list: []const FreshDecl,
) !void {
    const used_deps = try FreshSelect.collectUsedDepsFromLineDeps(
        theorem,
        line_deps,
        ref_exprs,
        bindings,
        0,
    );
    var reserved_deps: u55 = 0;

    for (fresh_list) |fresh| {
        if (bindings[fresh.target_arg_idx] != null) continue;

        const selection = FreshSelect.chooseFreshBinding(
            parser,
            theorem,
            theorem_vars,
            sort_vars,
            rule.args[fresh.target_arg_idx].sort_name,
            used_deps,
            reserved_deps,
        ) catch |err| {
            self.setProof(CompilerDiag.withPhase(.{
                .kind = .parse_fresh,
                .err = err,
                .theorem_name = theorem_name,
                .line_label = line.label,
                .rule_name = line.application.rule_name,
                .name = rule.arg_names[fresh.target_arg_idx].?,
                .span = line.ruleApplicationSpan(),
            }, .theorem_application));
            return err;
        };
        bindings[fresh.target_arg_idx] = selection.expr_id;
        reserved_deps |= selection.deps;
    }
}

/// The bound variables of `rule` nothing can fix, as `@fresh` binders for
/// `applyFreshBindings`: `given` leaves each open, no premise mentions it,
/// no argument may depend on it, and the line `surface` has a hole wherever
/// the conclusion has it (`∃ ?x ?φ` against `∃ k (a + k = b)`). Any variable
/// the line doesn't use names such a one, up to renaming, so one comes from
/// its sort's `@vars` pool. An argument that may depend on it would choose
/// between different statements: with `p` given as `P x`, `∀ x p` is `∀ x
/// P x` or, under another name, the vacuous `∀ k P x`. A sort without a pool
/// keeps its variables open.
pub fn hiddenBoundBinders(
    allocator: std.mem.Allocator,
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    rule: *const RuleDecl,
    sort_vars: *const SortVarRegistry,
    surface: *const Expr,
    given: []const ?ExprId,
) ![]const FreshDecl {
    var hidden: std.ArrayListUnmanaged(FreshDecl) = .empty;
    errdefer hidden.deinit(allocator);
    const reader: FacingReader = .{ .env = env, .registry = registry };
    for (rule.args, given, 0..) |arg, binding, idx| {
        if (!arg.bound or binding != null) continue;
        if (sort_vars.getPool(arg.sort_name) == null) continue;
        const depended_on = for (rule.args) |other| {
            if (!other.bound and other.deps & arg.deps != 0) break true;
        } else false;
        if (depended_on) continue;
        const in_premise = for (rule.hyps) |hyp| {
            if (Rules.templateMentionsBinder(hyp, idx)) break true;
        } else false;
        if (in_premise or reader.read(rule.concl, surface, idx) != .holes) continue;
        try hidden.append(allocator, .{ .target_arg_idx = idx });
    }
    return try hidden.toOwnedSlice(allocator);
}

/// What a line has where a rule's conclusion has one of its binders.
const Facing = enum {
    /// Only holes.
    holes,
    /// Something that fixes the binder, or may once it unfolds or rewrites.
    visible,
    /// The line is no instance of the conclusion there.
    apart,
};

const FacingReader = struct {
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,

    /// What `surface` has where `template` has binder `idx`.
    fn read(self: FacingReader, template: TemplateExpr, surface: *const Expr, idx: usize) Facing {
        if (surface.* == .hole or !Rules.templateMentionsBinder(template, idx)) return .holes;
        const app = switch (template) {
            .binder => return .visible,
            .app => |app| app,
        };
        if (app.args.len == 2 and AcuiBag.lawOf(self.registry, app.term_id) != null) {
            return self.readBag(app.term_id, template, surface, idx);
        }
        const term = switch (surface.*) {
            .term => |term| term,
            else => return .apart,
        };
        if (term.id != app.term_id or term.args.len != app.args.len) {
            return if (self.undecided(term.id) or self.undecided(app.term_id)) .visible else .apart;
        }
        var facing: Facing = .holes;
        for (app.args, term.args) |arg, part| switch (self.read(arg, part, idx)) {
            .holes => {},
            .visible => facing = .visible,
            .apart => return .apart,
        };
        return facing;
    }

    /// `read` for a `template` under the `@acui` combiner `head`. The line
    /// may write its members in another order, so each of the template's
    /// that mentions the binder faces every member of the line.
    fn readBag(self: FacingReader, head: u32, template: TemplateExpr, surface: *const Expr, idx: usize) Facing {
        if (!Rules.templateMentionsBinder(template, idx)) return .holes;
        const parts = AcuiBag.Spine.raw(head).splitTemplate(template) orelse
            return self.readMember(head, template, surface, idx);
        const left = self.readBag(head, parts[0], surface, idx);
        const right = self.readBag(head, parts[1], surface, idx);
        if (left == .apart or right == .apart) return .apart;
        return if (left == .visible or right == .visible) .visible else .holes;
    }

    /// What the members of `surface` that may be the template's `member`
    /// have where it has the binder.
    fn readMember(self: FacingReader, head: u32, member: TemplateExpr, surface: *const Expr, idx: usize) Facing {
        if (surface.* != .term or surface.term.id != head) return self.read(member, surface, idx);
        var facing: Facing = .apart;
        for (surface.term.args) |part| switch (self.readMember(head, member, part, idx)) {
            .holes => facing = .holes,
            .visible => return .visible,
            .apart => {},
        };
        return facing;
    }

    /// Whether an application of `term_id` may equal one of another head: a
    /// definition unfolds and a `@rewrite` head rewrites.
    fn undecided(self: FacingReader, term_id: u32) bool {
        return self.env.openableDef(term_id) != null or
            self.registry.getRewriteRules(term_id).len != 0;
    }
};
