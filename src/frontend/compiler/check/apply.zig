//! Ref elaboration: resolve a line's refs (labels, inline
//! applications, hypothesis names) into checked refs.

const std = @import("std");
const builtin = @import("builtin");
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RuleDecl = @import("../../env.zig").RuleDecl;
const AssertionStmt = @import("../../parse_recovery.zig").AssertionStmt;
const MM0Parser = @import("../../parse_recovery.zig").MM0Parser;
const ExprModule = @import("../../parsed_expr.zig");
const Expr = ExprModule.Expr;
const SourceSpan = ExprModule.SourceSpan;
const ProofScript = @import("../../proof_script.zig");
const ProofLine = ProofScript.ProofLine;
const Ref = ProofScript.Ref;
const RuleApplication = ProofScript.RuleApplication;
const Span = ProofScript.Span;
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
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
const BindingOracle = @import("../context.zig").BindingOracle;
const DiagnosticSink = @import("../diagnostic_sink.zig").DiagnosticSink;
const Normalize = @import("../normalize.zig");
const ViewTrace = @import("../../view_trace.zig");
const Diagnostic = CompilerDiag.Diagnostic;
const CheckedIr = @import("../../checked_ir.zig");
const CheckedLines = CheckedIr.CheckedLines;
const CheckedRef = CheckedIr.CheckedRef;
const Inference = @import("../inference.zig");
const Matching = @import("./matching.zig");
const DiagNotes = @import("./diag_notes.zig");
const FreshenRetry = @import("./freshen_retry.zig");
const CompilerVars = @import("../vars.zig");
const SortVarRegistry = CompilerVars.SortVarRegistry;
const Holes = @import("../holes.zig");
const Idents = @import("../../idents.zig");
const OpenTerms = @import("../inference/open_terms.zig");
const OpenGoals = @import("./open_goals.zig");
const addFallbackFailureNote = DiagNotes.addFallbackFailureNote;
const concreteMatchFailureSpan = DiagNotes.concreteMatchFailureSpan;
const setHoleyInferenceDiagnostic = DiagNotes.setHoleyInferenceDiagnostic;
const addHoleConcreteMatchNotes = DiagNotes.addHoleConcreteMatchNotes;
const addComparisonSnapshotNotes = DiagNotes.addComparisonSnapshotNotes;
const addFreshenAttemptNotes = DiagNotes.addFreshenAttemptNotes;
const addBoundaryAttemptNotes = DiagNotes.addBoundaryAttemptNotes;
const applyFreshenedRuleLine = FreshenRetry.applyFreshenedRuleLine;
const findRuleArgIndex = Idents.findRuleArgIndex;
const templateMentionsBinder = @import("../../rules.zig").templateMentionsBinder;
const Canonicalizer = @import("../../normalizer.zig").Canonicalizer;

const NameExprMap = @import("./types.zig").NameExprMap;
const UnresolvedHypothesis = @import("./types.zig").UnresolvedHypothesis;
const ConclusionProbe = @import("./types.zig").ConclusionProbe;
const RefExpectationProbe = @import("./types.zig").RefExpectationProbe;
const LineAssertion = @import("./types.zig").LineAssertion;
const LineGoal = @import("./types.zig").LineGoal;
const ApplicationDiagnosticContext = @import("./types.zig").ApplicationDiagnosticContext;
const ApplicationLine = @import("./types.zig").ApplicationLine;
const RuleApplyContext = @import("./types.zig").RuleApplyContext;
const resolveLineAssertionForBindings = @import("./bindings.zig").resolveLineAssertionForBindings;
const inferCandidateOptionalBindings = @import("./bindings.zig").inferCandidateOptionalBindings;
const validateOptionalBindingsForProbe = @import("./bindings.zig").validateOptionalBindingsForProbe;
const inferCandidateBindings = @import("./bindings.zig").inferCandidateBindings;
const elaborateCandidateLine = @import("./bindings.zig").elaborateCandidateLine;
const validateAttemptCheckedIrRange = @import("./checked_range.zig").validateAttemptCheckedIrRange;
const closestLabel = @import("./suggest.zig").closestLabel;
const labelAppearsInBlock = @import("./suggest.zig").labelAppearsInBlock;
const lookupRuleApplicationId = @import("./suggest.zig").lookupRuleApplicationId;
const inferExpectedRefsForInlineApplications = @import("./inline_hints.zig").inferExpectedRefsForInlineApplications;
const foldTemplateOrRestore = @import("./inline_hints.zig").foldTemplateOrRestore;
const foldTemplateTransparent = @import("./inline_hints.zig").foldTemplateTransparent;
const inferExpectedRefsForInlineApplicationProbe = @import("./inline_hints.zig").inferExpectedRefsForInlineApplicationProbe;
const fillHoleyInlineHints = @import("./inline_hints.zig").fillHoleyInlineHints;
const demoteAcuiSpineBindingsForRule = @import("./inline_hints.zig").demoteAcuiSpineBindingsForRule;
const ambiguousPrincipalPins = @import("./inline_hints.zig").ambiguousPrincipalPins;
const freePrincipalPins = @import("./inline_hints.zig").freePrincipalPins;
const cloneNameExprMap = @import("./types.zig").cloneNameExprMap;
const getDiagnostic = @import("./types.zig").getDiagnostic;
const restoreDiagnostic = @import("./types.zig").restoreDiagnostic;
const parseBindings = @import("./bindings.zig").parseBindings;
const lineAssertionKnownDeps = @import("./bindings.zig").lineAssertionKnownDeps;
const validateFreshBindingsAgainstLine = @import("./bindings.zig").validateFreshBindingsAgainstLine;
const applyFreshBindings = @import("./bindings.zig").applyFreshBindings;
const hiddenBoundBinders = @import("./bindings.zig").hiddenBoundBinders;

/// Elaborate one rule application (with `@fallback` candidates and ambiguous
/// ACUI principal retries) and return the index of the checked line it
/// produced. Attempt ownership rules:
/// - a speculative attempt works on COW clones (`SpeculativeAttempt`); a
///   failed one is aborted — its checked lines, inline-conclusion sink
///   entries and clones are discarded — before the next candidate runs;
/// - diagnostics: the first failing candidate's diagnostic is the one
///   reported if every candidate fails; a success restores the entry
///   diagnostic;
/// - on error, sink entries recorded during this call are dropped (the
///   checked IR and, on the non-speculative path, the theorem are left to
///   the caller, which discards the whole line).
pub fn applyRuleApplication(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    diag_context: ApplicationDiagnosticContext,
    line: ApplicationLine,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
) anyerror!usize {
    const outermost = self.stack_base == null;
    if (outermost) self.stack_base = @frameAddress();
    defer if (outermost) {
        self.stack_base = null;
    };
    try checkStackGuard(self, application, diag_context);
    const allocator = context.allocator;
    const sink_mark = if (self.inline_conclusion_sink) |sink| sink.mark() else 0;
    errdefer if (self.inline_conclusion_sink) |sink| sink.rollback(sink_mark);
    const oracle_mark = if (self.binding_oracle) |oracle| oracle.mark() else 0;
    errdefer if (self.binding_oracle) |oracle| oracle.rollback(oracle_mark);
    const initial_rule_id = try lookupRuleApplicationId(
        self,
        context.env,
        context.rule_catalog,
        context.parser.core.pos,
        context.labels,
        diag_context,
        application,
    );
    const saved_diag = getDiagnostic(self);

    var first_diag: ?Diagnostic = null;
    var first_err: ?anyerror = null;
    var seen_candidates = std.AutoHashMap(u32, void).init(allocator);
    defer seen_candidates.deinit();
    var candidate_rule_id = initial_rule_id;

    while (true) {
        const seen = try seen_candidates.getOrPut(candidate_rule_id);
        if (seen.found_existing) {
            self.setProof(CompilerDiag.withPhase(.{
                .kind = .generic,
                .err = error.FallbackCycle,
                .theorem_name = diag_context.theorem_name,
                .line_label = diag_context.line_label,
                .rule_name = application.rule_name,
                .span = application.rule_span,
            }, .theorem_application));
            return error.FallbackCycle;
        }

        const next_fallback = context.registry.getFallbackRule(
            candidate_rule_id,
        );
        // Ambiguous ACUI principal: the plain attempt runs speculatively so a
        // failure can be retried with each competing member pinned (see
        // `ambiguousPrincipalPins`). Only an inline minor can depend on the
        // principal before any concrete ref fixes it, so other applications
        // skip the scan.
        const pins = if (hasInlineRef(application))
            try principalPinsFor(
                allocator,
                context,
                theorem,
                candidate_rule_id,
                line_assertion,
                expected_conclusion_hint,
            )
        else
            &.{};
        defer if (pins.len != 0) freePrincipalPins(allocator, pins);
        const speculative = first_err != null or next_fallback != null or
            pins.len != 0;
        restoreDiagnostic(self, if (speculative) null else saved_diag);
        const checked_mark = context.checked.len();

        if (speculative) {
            var attempt = SpeculativeAttempt.run(
                self,
                context,
                application,
                line_assertion,
                expected_conclusion_hint,
                line,
                candidate_rule_id,
                theorem,
                theorem_vars,
                &.{},
            ) catch |err| retry: {
                if (unrecoverable(err)) return err;
                const err_diag = getDiagnostic(self);
                for (pins) |pin| {
                    restoreDiagnostic(self, null);
                    if (SpeculativeAttempt.run(
                        self,
                        context,
                        application,
                        line_assertion,
                        expected_conclusion_hint,
                        line,
                        candidate_rule_id,
                        theorem,
                        theorem_vars,
                        pin,
                    )) |pinned| {
                        break :retry pinned;
                    } else |pin_err| {
                        if (unrecoverable(pin_err)) return pin_err;
                    }
                }
                restoreDiagnostic(self, err_diag);
                if (first_err == null) {
                    first_err = err;
                    first_diag = err_diag;
                }
                candidate_rule_id = next_fallback orelse {
                    var diag = first_diag orelse saved_diag;
                    if (first_diag != null) {
                        if (diag) |*actual_diag| {
                            addFallbackFailureNote(
                                actual_diag,
                                line_assertion,
                                line,
                            );
                        }
                    }
                    restoreDiagnostic(self, diag);
                    return first_err.?;
                };
                continue;
            };

            validateAttemptCheckedIrRange(
                self,
                context.env,
                &attempt.theorem,
                context.parser,
                &attempt.theorem_vars,
                diag_context.theorem_name,
                context.checked.since(checked_mark),
                diag_context.line_label,
                diag_context.span,
                .theorem_application,
                saved_diag,
            ) catch |err| {
                attempt.abort();
                return err;
            };
            const line_idx = try attempt.promote(theorem, theorem_vars);
            restoreDiagnostic(self, saved_diag);
            return line_idx;
        }

        const line_idx = tryApplyRuleApplicationWithCandidate(
            self,
            context,
            application,
            line_assertion,
            expected_conclusion_hint,
            line,
            candidate_rule_id,
            theorem,
            theorem_vars,
            &.{},
        ) catch |err| {
            return err;
        };

        try validateAttemptCheckedIrRange(
            self,
            context.env,
            theorem,
            context.parser,
            theorem_vars,
            diag_context.theorem_name,
            context.checked.since(checked_mark),
            diag_context.line_label,
            diag_context.span,
            .theorem_application,
            saved_diag,
        );

        restoreDiagnostic(self, saved_diag);
        return line_idx;
    }
}

/// Call-stack guard for inline elaboration, which recurses through
/// `applyRuleApplication` once per nested inline application. A level costs
/// tens of KiB of native stack (several times that in Debug), so nesting the
/// parser accepts (`ProofScript.max_inline_depth`) can still overflow the
/// runtime stack. Sized below a native 8 MiB stack, leaving room for one
/// level and the non-recursive work under it.
///
/// A wasm module has two stacks. On its own, 8 MiB in its memory, an overflow
/// silently corrupts what is under it. The engine's, for calls and locals,
/// cannot be measured from inside, and an overflow there kills the module. It
/// is the smaller: a Chromium worker, where the editor runs, has 500 KiB. It
/// fills in step with the module's own (a level of inline proof takes 6.6 KiB
/// here and 1.1 KiB there, a tactic run in a tactic's `try` 20 and 3.5), so
/// the limit on this one keeps that one, with what is used before the check
/// begins (some 100 KiB), under 450 KiB.
pub const check_stack_guard_bytes = if (builtin.cpu.arch.isWasm()) 1792 * 1024 else 6 * 1024 * 1024;

/// Fail the application once the stack below `CompilerContext.stack_base`
/// passes `check_stack_guard_bytes`. Kept out of line so its diagnostic does
/// not enlarge the recursive frame.
noinline fn checkStackGuard(
    self: *CompilerContext,
    application: RuleApplication,
    diag_context: ApplicationDiagnosticContext,
) error{CheckStackExhausted}!void {
    if (self.stack_base.? -| @frameAddress() <= check_stack_guard_bytes) return;
    self.setProof(CompilerDiag.withPhase(.{
        .kind = .generic,
        .err = error.CheckStackExhausted,
        .theorem_name = diag_context.theorem_name,
        .line_label = diag_context.line_label,
        .rule_name = application.rule_name,
        .span = application.span,
    }, .theorem_application));
    return error.CheckStackExhausted;
}

/// Errors no retry with other pins, fallback rules or bindings can recover
/// from. They propagate at once: retrying would repeat the failed descent at
/// every enclosing inline level.
fn unrecoverable(err: anyerror) bool {
    return err == error.OutOfMemory or err == error.CheckStackExhausted;
}

/// Whether rule `rule_id` can conclude the line, and with which bindings,
/// without its premises proved. `premise_refs` holds the refs written on an
/// open goal (`? [l1, ?, l5]`), one per premise from the first; premises
/// past the last are open, as if each were a `?`. Each premise
/// whose ref cites a hypothesis or earlier line is checked like a ref of the
/// full application, so its fact constrains the bindings as it would there;
/// the others stay open.
pub fn probeRuleConclusion(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    diag_context: ApplicationDiagnosticContext,
    line: ApplicationLine,
    rule_id: u32,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    premise_refs: []const Ref,
) anyerror!ConclusionProbe {
    const checked_mark = context.checked.len();
    defer CheckedIr.rollbackToMark(
        context.allocator,
        context.checked,
        checked_mark,
    );

    // A goal with holes is first the statement it is, its holes
    // placeholders, so a rule variable standing for a part with a hole in it
    // is that part (`p ∧ ?q`), names and all. A rule that must fill the
    // holes instead (`?p ∧ q` by `G , p ⊢ p`) meets the goal as a holey
    // line's check does.
    if (line_assertion == .holey) if (line_assertion.holey.interned) |goal| {
        if (applyRuleCandidateCore(
            self,
            context,
            application,
            .{ .concrete = goal },
            expected_conclusion_hint,
            diag_context,
            line,
            rule_id,
            theorem,
            theorem_vars,
            .conclusion_probe,
            &.{},
            premise_refs,
        )) |result| return result.conclusion_probe else |err| {
            if (unrecoverable(err)) return err;
        }
        CheckedIr.rollbackToMark(context.allocator, context.checked, checked_mark);
        restoreDiagnostic(self, null);
    };

    const result = try applyRuleCandidateCore(
        self,
        context,
        application,
        line_assertion,
        expected_conclusion_hint,
        diag_context,
        line,
        rule_id,
        theorem,
        theorem_vars,
        .conclusion_probe,
        &.{},
        premise_refs,
    );
    return result.conclusion_probe;
}

pub fn probeExpectedRefsForApplication(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    diag_context: ApplicationDiagnosticContext,
    line: ApplicationLine,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
) anyerror!RefExpectationProbe {
    const allocator = context.allocator;
    const rule_id = try lookupRuleApplicationId(
        self,
        context.env,
        context.rule_catalog,
        context.parser.core.pos,
        context.labels,
        diag_context,
        application,
    );
    const rule = &context.env.rules.items[rule_id];
    const partial_bindings = try parseBindings(
        self,
        allocator,
        context.parser,
        theorem,
        theorem_vars,
        context.sort_vars,
        context.assertion.name,
        rule,
        application,
        line,
        context.unknowns,
    );
    defer allocator.free(partial_bindings);
    const bindings = try allocator.dupe(?ExprId, partial_bindings);
    errdefer allocator.free(bindings);
    const probe = try inferExpectedRefsForInlineApplicationProbe(
        self,
        context,
        application,
        line_assertion,
        expected_conclusion_hint,
        line,
        rule_id,
        rule,
        theorem,
        theorem_vars,
        partial_bindings,
        .strict,
    );
    errdefer allocator.free(probe.contextual_bindings);
    errdefer allocator.free(probe.expected_refs);
    return .{
        .allocator = allocator,
        .rule_id = rule_id,
        .bindings = bindings,
        .contextual_bindings = probe.contextual_bindings,
        .expected_refs = probe.expected_refs,
    };
}

const CandidateApplyKind = enum {
    full_application,
    conclusion_probe,
};

const CandidateApplyResult = union(CandidateApplyKind) {
    /// Index of the checked line the application produced.
    full_application: usize,
    conclusion_probe: ConclusionProbe,
};

fn applyRuleCandidateCore(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    diag_context: ApplicationDiagnosticContext,
    line: ApplicationLine,
    rule_id: u32,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    kind: CandidateApplyKind,
    pins: []const ?ExprId,
    /// A conclusion probe's premise refs (`probeRuleConclusion`).
    premise_refs: []const Ref,
) anyerror!CandidateApplyResult {
    const allocator = context.allocator;
    const parser = context.parser;
    const env = context.env;
    const assertion = context.assertion;
    const checked = context.checked;
    const rule = &env.rules.items[rule_id];
    try checkRefCount(self, application, switch (kind) {
        .full_application => rule.hyps.len,
        .conclusion_probe => 0,
    }, diag_context);

    const partial_bindings = try parseBindings(
        self,
        allocator,
        parser,
        theorem,
        theorem_vars,
        context.sort_vars,
        assertion.name,
        rule,
        application,
        line,
        context.unknowns,
    );
    defer allocator.free(partial_bindings);
    // Principal pins from `applyRuleApplication`'s ambiguity retry act as
    // explicit bindings; a binder the user bound explicitly keeps its value.
    for (pins, 0..) |pin, idx| {
        if (idx < partial_bindings.len and partial_bindings[idx] == null) {
            partial_bindings[idx] = pin;
        }
    }

    // A withheld search suggestion (`BindingOracle`): the values the search
    // chose for this application's binders, supplied where the checker
    // cannot do without them.
    const withheld: ?BindingOracle.Withheld = blk: {
        if (kind != .full_application) break :blk null;
        const oracle = self.binding_oracle orelse break :blk null;
        const full = oracle.lookup(application) orelse break :blk null;
        var full_app = application;
        full_app.arg_bindings = full;
        break :blk .{
            .oracle = oracle,
            .rule = rule,
            .full = full,
            .values = try parseBindings(
                self,
                allocator,
                parser,
                theorem,
                theorem_vars,
                context.sort_vars,
                assertion.name,
                rule,
                full_app,
                line,
                context.unknowns,
            ),
        };
    };
    defer if (withheld) |w| allocator.free(w.values);
    if (withheld) |w| try w.supply(null, false, partial_bindings);

    var expected_refs: []?ExprId = &.{};
    defer allocator.free(expected_refs);
    if (kind == .full_application) {
        expected_refs = try inlineHints(
            self,
            context,
            application,
            line_assertion,
            expected_conclusion_hint,
            line,
            rule_id,
            theorem,
            theorem_vars,
            partial_bindings,
        );
    }

    const refs = try allocator.alloc(CheckedRef, application.refs.len);
    var refs_owned = true;
    errdefer if (refs_owned) allocator.free(refs);
    const ref_exprs = try allocator.alloc(ExprId, application.refs.len);
    defer allocator.free(ref_exprs);

    if (kind == .full_application) while (true) {
        const checked_mark = checked.len();
        const sink_mark = if (self.inline_conclusion_sink) |sink| sink.mark() else 0;
        const oracle_mark = if (self.binding_oracle) |oracle| oracle.mark() else 0;
        const open_goals_mark = if (context.open_goals) |records| records.items.len else 0;
        var failed_ref: ?usize = null;
        elaborateRefs(
            self,
            context,
            line,
            theorem,
            theorem_vars,
            rule,
            partial_bindings,
            line_assertion,
            expected_conclusion_hint,
            application.refs,
            expected_refs,
            refs,
            ref_exprs,
            &failed_ref,
        ) catch |err| {
            if (unrecoverable(err)) return err;
            const w = withheld orelse return err;
            const idx = failed_ref orelse return err;
            if (application.refs[idx] != .application) return err;
            const take = try allocator.alloc(bool, w.values.len);
            defer allocator.free(take);
            const widest = (try hintRetryBinders(
                allocator,
                context.env,
                theorem,
                rule,
                line_assertion,
                expected_conclusion_hint,
                partial_bindings,
                w.values,
                ref_exprs[0..idx],
                take,
            )) orelse return err;
            CheckedIr.rollbackToMark(allocator, checked, checked_mark);
            if (self.inline_conclusion_sink) |sink| sink.rollback(sink_mark);
            if (context.open_goals) |records| records.shrinkRetainingCapacity(open_goals_mark);
            w.oracle.rollback(oracle_mark);
            try w.supply(take, widest, partial_bindings);
            restoreDiagnostic(self, null);
            allocator.free(expected_refs);
            expected_refs = &.{};
            expected_refs = try inlineHints(
                self,
                context,
                application,
                line_assertion,
                expected_conclusion_hint,
                line,
                rule_id,
                theorem,
                theorem_vars,
                partial_bindings,
            );
            continue;
        };
        break;
    };

    return finishCandidate(
        self,
        context,
        application,
        line_assertion,
        expected_conclusion_hint,
        line,
        rule_id,
        theorem,
        theorem_vars,
        kind,
        partial_bindings,
        withheld,
        refs,
        &refs_owned,
        ref_exprs,
        premise_refs,
    );
}

/// The rest of `applyRuleCandidateCore` once the refs are elaborated:
/// binding inference, @freshen repair, hypothesis matching and the
/// conclusion line. Kept out of line so its many locals and diagnostics are
/// not part of the frame that stays live while nested inline applications
/// recurse. Clears `refs_owned` when `refs` passes to a checked line.
noinline fn finishCandidate(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    line: ApplicationLine,
    rule_id: u32,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    kind: CandidateApplyKind,
    partial_bindings: []?ExprId,
    withheld: ?BindingOracle.Withheld,
    refs: []CheckedRef,
    refs_owned: *bool,
    ref_exprs: []ExprId,
    premise_refs: []const Ref,
) anyerror!CandidateApplyResult {
    const allocator = context.allocator;
    const parser = context.parser;
    const env = context.env;
    const registry = context.registry;
    const assertion = context.assertion;
    const checked = context.checked;
    const diag_scratch = context.diag_scratch;
    const rule = &env.rules.items[rule_id];
    const probe_premises: CitedPremises = if (kind == .conclusion_probe)
        try .init(allocator, context, theorem, rule_id, rule, premise_refs)
    else
        .{};
    defer probe_premises.deinit(allocator);
    // A probe infers from the conclusion and the cited premises alone.
    var conclusion_rule = rule.*;
    if (kind == .conclusion_probe) conclusion_rule.hyps = probe_premises.hyps;
    const inference_rule = if (kind == .conclusion_probe)
        &conclusion_rule
    else
        rule;
    const inference_refs: []const ExprId = if (kind == .conclusion_probe)
        probe_premises.exprs
    else
        ref_exprs;
    const explicit_bindings = try allocator.dupe(?ExprId, partial_bindings);
    defer allocator.free(explicit_bindings);

    const fresh_context: Inference.HiddenWitnessFreshContext = .{
        .parser = parser,
        .theorem_vars = theorem_vars,
        .sort_vars = context.sort_vars,
    };
    // One context for every conversion of this application: premises,
    // conclusion and @freshen transport convert alike.
    const conversion: Matching.ConversionContext = .{
        .allocator = allocator,
        .theorem = theorem,
        .registry = registry,
        .env = env,
        .checked = checked,
        .scratch = diag_scratch,
        .debug = self.debug,
        .fresh = fresh_context,
    };
    const inference_context: Inference.RuleInferenceContext = .{
        .allocator = allocator,
        .env = env,
        .registry = registry,
        .scratch = diag_scratch,
        .theorem = theorem,
        .assertion = assertion,
        .rule_id = rule_id,
        .rule = inference_rule,
        .rule_unify_cache = if (kind == .conclusion_probe)
            null
        else
            context.rule_unify_cache,
    };
    const node: NodeInference = .{
        .self = self,
        .context = context,
        .line = line,
        .theorem = theorem,
        .theorem_vars = theorem_vars,
        .rule_id = rule_id,
        .rule = rule,
        .inference_rule = inference_rule,
        .kind = kind,
        .line_assertion = line_assertion,
        .expected_conclusion_hint = expected_conclusion_hint,
        .ref_exprs = inference_refs,
        .probe_view_hyps = probe_premises.view_hyps,
        .inference_context = &inference_context,
        .fresh_context = fresh_context,
    };

    if (kind == .conclusion_probe) {
        try bindProbeGoalParts(allocator, theorem, rule, line_assertion, partial_bindings);
        const setup = try node.prepare(partial_bindings);
        const optional_bindings = try inferCandidateOptionalBindings(
            self,
            &inference_context,
            line,
            line_assertion,
            partial_bindings,
            inference_refs,
            expected_conclusion_hint,
            fresh_context,
            setup.maybe_view,
            setup.had_omitted,
            setup.rule_has_advanced_inference,
            setup.use_advanced_inference,
            setup.has_omitted_structural,
            setup.prefer_structural_solver,
        );
        defer allocator.free(optional_bindings);

        validateOptionalBindingsForProbe(
            self,
            env,
            theorem,
            parser,
            theorem_vars,
            assertion,
            line,
            rule,
            optional_bindings,
        ) catch |err| {
            // A violation the rule's @freshen declarations repair does not
            // stop the full application, so it does not stop the probe. The
            // premises keep the bindings as inferred; the line check makes
            // the repair.
            if (err != error.DepViolation) return err;
            for (optional_bindings) |binding| if (binding == null) return err;
            const concrete = try Inference.requireConcreteBindings(
                allocator,
                optional_bindings,
            );
            defer allocator.free(concrete);
            var steps: std.ArrayListUnmanaged(AlphaRewrite.FreshenResult) = .empty;
            defer steps.deinit(allocator);
            _ = try validateOrFreshen(
                self,
                context,
                application,
                line,
                rule_id,
                theorem,
                theorem_vars,
                line_assertion,
                inference_refs,
                concrete,
                &steps,
            );
        };
        restoreDiagnostic(self, null);

        const filled_bindings = try OpenTerms.fillOptionalBindingsForProbe(
            theorem,
            rule,
            optional_bindings,
        );
        var filled_bindings_owned = true;
        errdefer if (filled_bindings_owned) allocator.free(filled_bindings);

        const candidate = try elaborateCandidateLine(
            self,
            allocator,
            parser,
            theorem,
            env,
            registry,
            assertion,
            line,
            rule,
            line_assertion,
            filled_bindings,
        );

        if (context.fresh_bindings.get(rule_id)) |rule_fresh| {
            try validateFreshBindingsAgainstLine(
                self,
                allocator,
                env,
                theorem,
                assertion.name,
                rule,
                line,
                line_assertion,
                expected_conclusion_hint,
                candidate.displayed_conclusion,
                inference_refs,
                explicit_bindings,
                filled_bindings,
                rule_fresh,
            );
        }

        // A probe may be abandoned, so it must not allocate theorem-local
        // hidden witnesses. The full application below gets the provider.
        var probe_conversion = conversion;
        probe_conversion.fresh = null;
        // The rule's conclusion must meet the goal. A view may have met the
        // goal for it and left variables of it to the premises
        // (`all_elim`'s `[x := t] p` waits on `∀ x p`): those match whatever
        // they face, and the line check compares the rest once facts fix
        // them, so no checked line is built here.
        const concl_left_open = setup.maybe_view != null and
            OpenTerms.templateHasUnresolvedBinder(rule.concl, optional_bindings);
        // No checked line takes the bindings then: the probe frees them.
        defer if (concl_left_open and !filled_bindings_owned) allocator.free(filled_bindings);
        if (concl_left_open) {
            if (!try CompilerViews.templateMeetsLeavingOpen(
                allocator,
                theorem,
                env,
                registry,
                rule.args,
                rule.concl,
                optional_bindings,
                candidate.displayed_conclusion,
            )) return error.ConclusionMismatch;
            filled_bindings_owned = false;
        } else {
            _ = try Matching.tryBuildConclusionLine(
                probe_conversion,
                candidate.displayed_conclusion,
                candidate.raw_conclusion,
                rule_id,
                filled_bindings,
                refs,
            ) orelse return error.ConclusionMismatch;
            refs_owned.* = false;
            filled_bindings_owned = false;
        }

        // Each cited fact must prove its premise, as a ref of the full
        // application must.
        for (probe_premises.indices, probe_premises.refs, probe_premises.exprs) |idx, ref, actual| {
            const expected = try theorem.instantiateTemplate(rule.hyps[idx], filled_bindings);
            const match_mark = diag_scratch.mark();
            defer diag_scratch.discard(match_mark);
            const matched = Matching.convertTo(
                probe_conversion,
                .{ .ref = ref },
                actual,
                expected,
            ) catch |err| {
                if (err == error.OutOfMemory) return err;
                return error.HypothesisMismatch;
            };
            if (matched == null) return error.HypothesisMismatch;
        }

        const owned_bindings = try allocator.dupe(?ExprId, optional_bindings);
        errdefer allocator.free(owned_bindings);
        const unresolved = try allocator.alloc(
            UnresolvedHypothesis,
            rule.hyps.len,
        );
        errdefer allocator.free(unresolved);
        for (rule.hyps, 0..) |hyp, idx| {
            unresolved[idx] = .{
                .index = idx,
                .expected = if (OpenTerms.templateHasUnresolvedBinder(
                    hyp,
                    owned_bindings,
                ))
                    null
                else
                    try theorem.instantiateTemplate(hyp, filled_bindings),
            };
        }

        return .{ .conclusion_probe = .{
            .allocator = allocator,
            .rule_id = rule_id,
            .rule_name = rule.name,
            .bindings = owned_bindings,
            .raw_conclusion = candidate.raw_conclusion,
            .displayed_conclusion = candidate.displayed_conclusion,
            .unresolved_hyps = unresolved,
        } };
    }

    const bindings = if (withheld) |w| node.inferWithOracle(w, explicit_bindings) catch |err| {
        // With every value supplied there is nothing left to disagree on:
        // an inline sub-proof, checked against the weak hint the withheld
        // binders left it, proved something else.
        if (err != error.OutOfMemory) try w.forceStrayed(application.refs);
        return err;
    } else try node.infer(partial_bindings);

    var freshen_steps: std.ArrayListUnmanaged(AlphaRewrite.FreshenResult) = .empty;
    defer freshen_steps.deinit(allocator);
    const resolved_bindings = try validateOrFreshen(
        self,
        context,
        application,
        line,
        rule_id,
        theorem,
        theorem_vars,
        line_assertion,
        ref_exprs,
        bindings,
        &freshen_steps,
    );

    if (freshen_steps.items.len != 0) {
        const freshened_line = try resolveLineAssertionForBindings(
            self,
            allocator,
            parser,
            theorem,
            env,
            registry,
            assertion,
            line,
            rule,
            line_assertion,
            bindings,
        );
        if (context.fresh_bindings.get(rule_id)) |rule_fresh| {
            try validateFreshBindingsAgainstLine(
                self,
                allocator,
                env,
                theorem,
                assertion.name,
                rule,
                line,
                line_assertion,
                expected_conclusion_hint,
                freshened_line,
                ref_exprs,
                explicit_bindings,
                bindings,
                rule_fresh,
            );
        }
        const line_idx = applyFreshenedRuleLine(
            conversion,
            freshened_line,
            rule,
            rule_id,
            bindings,
            freshen_steps.items,
            refs,
            ref_exprs,
        ) catch |err| {
            self.setProof(CompilerDiag.withPhase(.{
                .kind = .generic,
                .err = CompilerDiag.narrowDiagnosticError(err),
                .theorem_name = assertion.name,
                .line_label = line.label,
                .rule_name = line.application.rule_name,
                .span = line.ruleApplicationSpan(),
            }, .theorem_application));
            return err;
        };
        allocator.free(refs);
        refs_owned.* = false;
        return .{ .full_application = line_idx };
    }

    for (ref_exprs, application.refs, 0..) |actual, ref, idx| {
        const expected = try theorem.instantiateTemplate(
            rule.hyps[idx],
            resolved_bindings,
        );
        const match_mark = diag_scratch.mark();
        if (Matching.convertTo(
            conversion,
            .{ .ref = refs[idx] },
            actual,
            expected,
        ) catch |err| {
            if (self.setProofScratchDiagnosticIfPresent(
                diag_scratch,
                match_mark,
                env,
                theorem,
                parser,
                theorem_vars,
                .theorem_application,
                .generic,
                err,
                assertion.name,
                line.label,
                application.rule_name,
                refSpan(application.refs[idx]),
            )) {
                return err;
            }
            diag_scratch.discard(match_mark);
            return err;
        }) |matched_ref| {
            diag_scratch.discard(match_mark);
            refs[idx] = matched_ref;
            continue;
        }
        diag_scratch.discard(match_mark);
        const span = switch (ref) {
            .hyp => |hyp| hyp.span,
            .line => |label| label.span,
            .application => |inline_app| inline_app.span,
        };
        const cited: CompilerDiag.HypothesisRefDetail = switch (ref) {
            .hyp => |hyp| .written(hyp.index, hyp.name),
            .line, .application => .{},
        };
        var diag = CompilerDiag.withPhase(Diagnostic{
            .kind = .hypothesis_mismatch,
            .err = error.HypothesisMismatch,
            .theorem_name = assertion.name,
            .line_label = line.label,
            .rule_name = line.application.rule_name,
            .name = switch (ref) {
                .hyp => null,
                .line => |label| label.label,
                .application => |inline_app| inline_app.rule_name,
            },
            .span = span,
            .detail = .{ .premise_mismatch = .{
                .premise = idx + 1,
                .hypothesis_index = cited.index,
                .hypothesis_name = cited.name,
            } },
        }, .theorem_application);
        try addComparisonSnapshotNotes(
            allocator,
            &diag,
            theorem,
            env,
            parser,
            theorem_vars,
            registry,
            diag_scratch,
            expected,
            actual,
            true,
        );
        self.setProof(diag);
        // The sub-proof checked against the weak hint the withheld binders
        // left it, and proved something else.
        if (withheld) |w| if (ref == .application) {
            try w.forcePremise(rule.hyps[idx]);
        };
        return error.HypothesisMismatch;
    }

    const candidate = try elaborateCandidateLine(
        self,
        allocator,
        parser,
        theorem,
        env,
        registry,
        assertion,
        line,
        rule,
        line_assertion,
        resolved_bindings,
    );

    if (context.fresh_bindings.get(rule_id)) |rule_fresh| {
        try validateFreshBindingsAgainstLine(
            self,
            allocator,
            env,
            theorem,
            assertion.name,
            rule,
            line,
            line_assertion,
            expected_conclusion_hint,
            candidate.displayed_conclusion,
            ref_exprs,
            explicit_bindings,
            candidate.resolved_bindings,
            rule_fresh,
        );
    }

    const concl_mark = diag_scratch.mark();
    const line_idx = (Matching.tryBuildConclusionLine(
        conversion,
        candidate.displayed_conclusion,
        candidate.raw_conclusion,
        rule_id,
        candidate.resolved_bindings,
        refs,
    ) catch |err| {
        if (self.setProofScratchDiagnosticIfPresent(
            diag_scratch,
            concl_mark,
            env,
            theorem,
            parser,
            theorem_vars,
            .theorem_application,
            .generic,
            err,
            assertion.name,
            line.label,
            line.application.rule_name,
            line.assertion_span,
        )) {
            return err;
        }
        diag_scratch.discard(concl_mark);
        return err;
    }) orelse {
        diag_scratch.discard(concl_mark);
        var diag = CompilerDiag.withPhase(.{
            .kind = .conclusion_mismatch,
            .err = error.ConclusionMismatch,
            .theorem_name = assertion.name,
            .line_label = line.label,
            .rule_name = line.application.rule_name,
            .span = line.assertion_span,
        }, .theorem_application);
        switch (line_assertion) {
            .holey => |holey| try DiagNotes.addAcuiFrameObstacleNote(
                allocator,
                &diag,
                line,
                env,
                registry,
                holey.surface,
            ),
            else => {},
        }
        try addComparisonSnapshotNotes(
            allocator,
            &diag,
            theorem,
            env,
            parser,
            theorem_vars,
            registry,
            diag_scratch,
            candidate.raw_conclusion,
            candidate.displayed_conclusion,
            true,
        );
        self.setProof(diag);
        return error.ConclusionMismatch;
    };
    refs_owned.* = false;
    diag_scratch.discard(concl_mark);

    return .{ .full_application = line_idx };
}

/// Validates `bindings` as `rule_id`'s arguments. A dependency violation
/// the rule's @freshen declarations cover is repaired one target at a time,
/// each step appended to `steps`. Returns the repaired bindings, which are
/// `bindings` itself when no repair was needed.
fn validateOrFreshen(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line: ApplicationLine,
    rule_id: u32,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    line_assertion: LineAssertion,
    ref_exprs: []const ExprId,
    bindings: []const ExprId,
    steps: *std.ArrayListUnmanaged(AlphaRewrite.FreshenResult),
) anyerror![]const ExprId {
    const allocator = context.allocator;
    const parser = context.parser;
    const env = context.env;
    const registry = context.registry;
    const assertion = context.assertion;
    const checked = context.checked;
    const diag_scratch = context.diag_scratch;
    const rule = &env.rules.items[rule_id];
    var resolved_bindings = bindings;
    Inference.validateResolvedBindingsWithDebug(
        self,
        self.debug,
        env,
        theorem,
        parser,
        theorem_vars,
        assertion,
        line,
        rule,
        resolved_bindings,
    ) catch |err| {
        if (err != error.DepViolation) return err;
        const rule_freshen = context.freshen_bindings.get(rule_id) orelse
            return err;
        var dep_detail = (try Inference.firstDepViolation(
            env,
            theorem,
            rule.args,
            rule.arg_names,
            resolved_bindings,
        )) orelse return err;
        // Repair blocked targets one at a time: each pass alpha-renames the
        // single argument named by the current violation, then re-checks.
        // One application can need several passes — e.g. ex_elim with the
        // eigenvariable bound in both the side context and the conclusion.
        // Each successful pass removes its (target, blocker) violation and
        // never adds one, so the loop is bounded by the declared targets;
        // the cap is a backstop.
        while (true) {
            var dep_text_bufs: Inference.DepViolationTextBufs = .{};
            Inference.attachDepViolationBindingTexts(
                &dep_text_bufs,
                env,
                theorem,
                parser,
                theorem_vars,
                &dep_detail,
                resolved_bindings[dep_detail.first_arg_idx],
                resolved_bindings[dep_detail.second_arg_idx],
            );
            var freshen_report: AlphaRewrite.FreshenAttemptReport = .{};
            const step = AlphaRewrite.tryFreshenBindings(
                allocator,
                parser,
                env,
                registry,
                theorem,
                theorem_vars,
                context.sort_vars,
                rule,
                try resolveLineAssertionForBindings(
                    self,
                    allocator,
                    parser,
                    theorem,
                    env,
                    registry,
                    assertion,
                    line,
                    rule,
                    line_assertion,
                    resolved_bindings,
                ),
                ref_exprs,
                resolved_bindings,
                rule_freshen,
                dep_detail,
                checked,
                diag_scratch,
                self.debug,
                &freshen_report,
            ) catch |fresh_err| {
                var diag = CompilerDiag.withPhase(.{
                    .kind = .generic,
                    .err = CompilerDiag.narrowDiagnosticError(fresh_err),
                    .theorem_name = assertion.name,
                    .line_label = line.label,
                    .rule_name = application.rule_name,
                    .span = application.ruleApplicationSpan(),
                    .detail = .{ .dep_violation = dep_detail },
                }, .theorem_application);
                addFreshenAttemptNotes(
                    allocator,
                    &diag,
                    theorem,
                    env,
                    parser,
                    theorem_vars,
                    rule,
                    freshen_report,
                );
                self.setProof(diag);
                return fresh_err;
            } orelse {
                if (steps.items.len == 0) return err;
                // Earlier passes made progress, but this violation has no
                // matching @freshen declaration to repair it.
                var diag = CompilerDiag.withPhase(.{
                    .kind = .generic,
                    .err = error.AlphaRewriteSearchFailed,
                    .theorem_name = assertion.name,
                    .line_label = line.label,
                    .rule_name = application.rule_name,
                    .span = application.ruleApplicationSpan(),
                    .detail = .{ .dep_violation = dep_detail },
                }, .theorem_application);
                addFreshenAttemptNotes(
                    allocator,
                    &diag,
                    theorem,
                    env,
                    parser,
                    theorem_vars,
                    rule,
                    freshen_report,
                );
                self.setProof(diag);
                return error.AlphaRewriteSearchFailed;
            };
            try steps.append(allocator, step);
            resolved_bindings = step.bindings;
            dep_detail = (try Inference.firstDepViolation(
                env,
                theorem,
                rule.args,
                rule.arg_names,
                resolved_bindings,
            )) orelse break;
            if (steps.items.len > rule_freshen.len) {
                var remaining_text_bufs: Inference.DepViolationTextBufs = .{};
                Inference.attachDepViolationBindingTexts(
                    &remaining_text_bufs,
                    env,
                    theorem,
                    parser,
                    theorem_vars,
                    &dep_detail,
                    resolved_bindings[dep_detail.first_arg_idx],
                    resolved_bindings[dep_detail.second_arg_idx],
                );
                var diag = CompilerDiag.withPhase(.{
                    .kind = .generic,
                    .err = error.AlphaRewriteSearchFailed,
                    .theorem_name = assertion.name,
                    .line_label = line.label,
                    .rule_name = application.rule_name,
                    .span = application.ruleApplicationSpan(),
                    .detail = .{ .dep_violation = dep_detail },
                }, .theorem_application);
                addFreshenAttemptNotes(
                    allocator,
                    &diag,
                    theorem,
                    env,
                    parser,
                    theorem_vars,
                    rule,
                    freshen_report,
                );
                self.setProof(diag);
                return error.AlphaRewriteSearchFailed;
            }
        }
        restoreDiagnostic(self, null);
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
            resolved_bindings,
        );
    };
    restoreDiagnostic(self, null);
    return resolved_bindings;
}

/// The binders to supply from a withheld application's `values` (#374)
/// after inline sub-proof `siblings.len` failed on its hint: those its
/// premise mentions that folding the line goal and the earlier `siblings`
/// through `rule` leaves unbound or bound only to a placeholder; if none,
/// every one its premise mentions; if none, every one (the fold that fills
/// the rest of the premise may need them: an ACUI split's other side). The
/// fold is `refinedInlineHint`'s first, without its ACUI-spine demotion, so
/// a binder the child's hint lacked can look bound here; the wider tiers
/// catch that. Fills `take`; null when the oracle has no value to add, else
/// whether the tier taken is the last, which over-approximates (its
/// bindings are forced).
/// Out of line, like the other helpers on the inline recursion path (see
/// `checkStackGuard`), so its frame is not part of every level's.
noinline fn hintRetryBinders(
    allocator: std.mem.Allocator,
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    partial_bindings: []const ?ExprId,
    values: []const ?ExprId,
    siblings: []const ExprId,
    take: []bool,
) !?bool {
    const premise = rule.hyps[siblings.len];
    const folded = try allocator.alloc(?ExprId, partial_bindings.len);
    defer allocator.free(folded);
    const snap = try allocator.alloc(?ExprId, partial_bindings.len);
    defer allocator.free(snap);
    try foldGoalAndSiblings(
        allocator,
        env,
        theorem,
        rule,
        LineGoal.of(expected_conclusion_hint, line_assertion),
        partial_bindings,
        siblings,
        true,
        folded,
        snap,
    );
    const Tier = enum { open_mentioned, mentioned, any };
    for ([_]Tier{ .open_mentioned, .mentioned, .any }) |tier| {
        var any = false;
        for (values, partial_bindings, folded, take, 0..) |value, given, fold, *slot, idx| {
            const open = if (fold) |expr| theorem.containsPlaceholder(expr) else true;
            slot.* = value != null and given == null and switch (tier) {
                .open_mentioned => open and templateMentionsBinder(premise, idx),
                .mentioned => templateMentionsBinder(premise, idx),
                .any => true,
            };
            any = any or slot.*;
        }
        if (any) return tier == .any;
    }
    return null;
}

/// The expected conclusions of an application's inline sub-proofs, from
/// its line goal and the bindings given so far.
fn inlineHints(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    line: ApplicationLine,
    rule_id: u32,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    partial_bindings: []?ExprId,
) ![]?ExprId {
    const rule = &context.env.rules.items[rule_id];
    const expected_refs = try inferExpectedRefsForInlineApplications(
        context.allocator,
        theorem,
        context.registry,
        rule,
        line_assertion,
        expected_conclusion_hint,
        partial_bindings,
    );
    errdefer context.allocator.free(expected_refs);
    try fillHoleyInlineHints(
        self,
        context,
        application,
        line_assertion,
        expected_conclusion_hint,
        line,
        rule_id,
        rule,
        theorem,
        theorem_vars,
        partial_bindings,
        expected_refs,
    );
    return expected_refs;
}

/// The premises a conclusion probe checks with the conclusion: those whose
/// written ref cites a hypothesis or earlier line, in order, with the
/// rule's @view premises at the same positions.
const CitedPremises = struct {
    indices: []const usize = &.{},
    hyps: []const TemplateExpr = &.{},
    view_hyps: []const TemplateExpr = &.{},
    refs: []const CheckedRef = &.{},
    exprs: []const ExprId = &.{},

    fn init(
        allocator: std.mem.Allocator,
        context: *const RuleApplyContext,
        theorem: *const TheoremContext,
        rule_id: u32,
        rule: *const RuleDecl,
        premise_refs: []const Ref,
    ) !CitedPremises {
        if (premise_refs.len == 0) return .{};
        std.debug.assert(premise_refs.len <= rule.hyps.len);
        const known = try allocator.alloc(?KnownRef, premise_refs.len);
        defer allocator.free(known);
        var count: usize = 0;
        for (premise_refs, known) |ref, *out| {
            out.* = knownRef(context, theorem, ref);
            count += @intFromBool(out.* != null);
        }
        const view = context.views.get(rule_id);
        const indices = try allocator.alloc(usize, count);
        errdefer allocator.free(indices);
        const hyps = try allocator.alloc(TemplateExpr, count);
        errdefer allocator.free(hyps);
        const view_hyps = try allocator.alloc(TemplateExpr, if (view != null) count else 0);
        errdefer allocator.free(view_hyps);
        const refs = try allocator.alloc(CheckedRef, count);
        errdefer allocator.free(refs);
        const exprs = try allocator.alloc(ExprId, count);
        var next: usize = 0;
        for (known, 0..) |maybe_fact, idx| {
            const fact = maybe_fact orelse continue;
            indices[next] = idx;
            hyps[next] = rule.hyps[idx];
            if (view) |v| view_hyps[next] = v.hyps[idx];
            refs[next] = fact.ref;
            exprs[next] = fact.expr;
            next += 1;
        }
        return .{
            .indices = indices,
            .hyps = hyps,
            .view_hyps = view_hyps,
            .refs = refs,
            .exprs = exprs,
        };
    }

    fn deinit(self: CitedPremises, allocator: std.mem.Allocator) void {
        allocator.free(self.indices);
        allocator.free(self.hyps);
        allocator.free(self.view_hyps);
        allocator.free(self.refs);
        allocator.free(self.exprs);
    }
};

/// Binder inference for one application, rerunnable from different given
/// bindings (the oracle trials below).
const NodeInference = struct {
    self: *CompilerContext,
    context: *const RuleApplyContext,
    line: ApplicationLine,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    rule_id: u32,
    rule: *const RuleDecl,
    inference_rule: *const RuleDecl,
    kind: CandidateApplyKind,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    ref_exprs: []const ExprId,
    /// A conclusion probe's @view premises, those it cites a fact for
    /// (`CitedPremises.view_hyps`).
    probe_view_hyps: []const TemplateExpr,
    inference_context: *const Inference.RuleInferenceContext,
    fresh_context: Inference.HiddenWitnessFreshContext,

    const Setup = struct {
        maybe_view: ?ViewDecl,
        had_omitted: bool,
        rule_has_advanced_inference: bool,
        use_advanced_inference: bool,
        has_omitted_structural: bool,
        prefer_structural_solver: bool,
    };

    /// Fill the rule's fresh binders into `given`, and the bound ones the
    /// line's holes hide (`hiddenBoundBinders`), then pick the solvers.
    fn prepare(n: NodeInference, given: []?ExprId) !Setup {
        const env = n.context.env;
        const registry = n.context.registry;
        if (n.context.fresh_bindings.get(n.rule_id)) |rule_fresh| {
            try n.applyFresh(given, rule_fresh);
        }
        if (n.line_assertion == .holey) {
            const hidden = try hiddenBoundBinders(
                n.context.allocator,
                env,
                registry,
                n.rule,
                n.context.sort_vars,
                n.line_assertion.holey.surface,
                given,
            );
            defer n.context.allocator.free(hidden);
            if (hidden.len != 0) try n.applyFresh(given, hidden);
        }
        var maybe_view = n.context.views.get(n.rule_id);
        if (n.kind == .conclusion_probe) {
            if (maybe_view) |*view| view.hyps = n.probe_view_hyps;
        }
        const had_omitted = Inference.hasOmittedBindings(given);
        const has_omitted_structural = had_omitted and
            try Inference.hasOmittedStructuralBindings(
                env,
                registry,
                n.inference_rule,
                given,
            );
        const prefer_structural_solver = had_omitted and
            try Inference.shouldPreferStructuralSolver(
                env,
                registry,
                n.inference_rule,
                given,
            );
        const rule_has_advanced_inference =
            maybe_view != null or
            has_omitted_structural;
        return .{
            .maybe_view = maybe_view,
            .had_omitted = had_omitted,
            .rule_has_advanced_inference = rule_has_advanced_inference,
            // A view only guides inference. With every rule binder given
            // there is nothing to infer, and the rule's own check decides:
            // the view's match can reject a line the rule accepts (`rex`
            // with `d` and `x` given leaves only the member `q` of its
            // premise bag open).
            .use_advanced_inference = had_omitted and
                rule_has_advanced_inference,
            .has_omitted_structural = has_omitted_structural,
            .prefer_structural_solver = prefer_structural_solver,
        };
    }

    /// Name `fresh`'s binders that `given` leaves open from their sorts'
    /// `@vars` pools (`applyFreshBindings`).
    fn applyFresh(n: NodeInference, given: []?ExprId, fresh: []const FreshDecl) !void {
        try applyFreshBindings(
            n.self,
            n.context.parser,
            n.theorem,
            n.theorem_vars,
            n.context.sort_vars,
            n.context.assertion.name,
            n.rule,
            n.line,
            try lineAssertionKnownDeps(
                n.context.env,
                n.theorem,
                n.rule,
                n.line_assertion,
                n.expected_conclusion_hint,
                given,
            ),
            n.ref_exprs,
            given,
            fresh,
        );
    }

    /// Every binder of the rule, from `given` and inference.
    fn infer(n: NodeInference, given: []?ExprId) ![]const ExprId {
        const setup = try n.prepare(given);
        return inferCandidateBindings(
            n.self,
            n.inference_context,
            n.line,
            n.line_assertion,
            given,
            n.ref_exprs,
            n.expected_conclusion_hint,
            n.fresh_context,
            setup.maybe_view,
            setup.had_omitted,
            setup.rule_has_advanced_inference,
            setup.use_advanced_inference,
            setup.has_omitted_structural,
            setup.prefer_structural_solver,
        ) catch |err| {
            if (setup.maybe_view == null) {
                if (n.self.diagnostics.getDiagnostic()) |pending| {
                    var diag = pending;
                    Inference.addRewritePremiseHint(
                        &diag,
                        n.context.env,
                        n.context.registry,
                        n.rule,
                    );
                    n.self.diagnostics.restoreDiagnostic(diag);
                }
            }
            return err;
        };
    }

    /// `infer` on a withheld application (`BindingOracle`): with nothing
    /// supplied when inference reproduces every value the search chose,
    /// otherwise with every value supplied and then each one taken back,
    /// in list order, that inference still reproduces. The values kept are
    /// marked used and added to `explicit`. Fails only as inference with
    /// every value supplied does.
    fn inferWithOracle(
        n: NodeInference,
        w: BindingOracle.Withheld,
        explicit: []?ExprId,
    ) ![]const ExprId {
        const allocator = n.context.allocator;
        const values = w.values;
        const supplied = try allocator.alloc(bool, values.len);
        defer allocator.free(supplied);
        @memset(supplied, false);

        if (try n.agreeingTrial(explicit, values, supplied)) |bindings| {
            return bindings;
        }
        for (values, explicit, supplied) |value, given, *slot| {
            slot.* = value != null and given == null;
        }
        var bindings = try n.inferSupplied(explicit, values, supplied);
        errdefer allocator.free(bindings);
        for (w.full) |binding| {
            const idx = findRuleArgIndex(n.rule, binding.name) orelse continue;
            if (!supplied[idx]) continue;
            supplied[idx] = false;
            if (try n.agreeingTrial(explicit, values, supplied)) |fewer| {
                allocator.free(bindings);
                bindings = fewer;
            } else {
                supplied[idx] = true;
            }
        }
        try w.supply(supplied, false, explicit);
        return bindings;
    }

    /// `infer` from `explicit` plus the `supplied` values.
    fn inferSupplied(
        n: NodeInference,
        explicit: []const ?ExprId,
        values: []const ?ExprId,
        supplied: []const bool,
    ) ![]const ExprId {
        const given = try n.context.allocator.dupe(?ExprId, explicit);
        defer n.context.allocator.free(given);
        for (given, values, supplied) |*slot, value, use| {
            if (use) slot.* = value;
        }
        return n.infer(given);
    }

    /// `inferSupplied`, or null when it fails or lands anywhere but on the
    /// values the search chose (up to ACUI). What a failed trial interned
    /// stays in the theorem, which only a trimming check runs on and then
    /// discards.
    fn agreeingTrial(
        n: NodeInference,
        explicit: []const ?ExprId,
        values: []const ?ExprId,
        supplied: []const bool,
    ) !?[]const ExprId {
        const allocator = n.context.allocator;
        const saved_diag = getDiagnostic(n.self);
        const scratch_mark = n.context.diag_scratch.mark();
        const bindings = n.inferSupplied(explicit, values, supplied) catch |err| {
            if (err == error.OutOfMemory) return err;
            n.context.diag_scratch.discard(scratch_mark);
            restoreDiagnostic(n.self, saved_diag);
            return null;
        };
        errdefer allocator.free(bindings);
        // Inference may land on an ACUI rearrangement of the search's value,
        // or on a def unfolded where the search kept it (`id_trans ...`
        // read off a sub-proof as its body), which state the same line. A
        // rewritten value does not: the line may need a congruence the
        // theory lacks to convert it. An unfolded value can also name the
        // def's dummies (`J ih k p ...`), which the rule's dependency check
        // may refuse where the search's value hides them, so values that
        // meet only through a def agree only when the rule accepts them.
        var canonicalizer = Canonicalizer.init(
            allocator,
            n.theorem,
            n.context.registry,
            n.context.env,
            {},
        );
        canonicalizer.rewrites = false;
        defer canonicalizer.deinit();
        var through_defs = false;
        for (values, 0..) |value, idx| {
            const expected = value orelse continue;
            if (idx < bindings.len) {
                if (bindings[idx] == expected) continue;
                const inferred = try canonicalizer.canonicalize(bindings[idx]);
                const wanted = try canonicalizer.canonicalize(expected);
                if (inferred == wanted) continue;
                if ((try canonicalizer.buildCommonTarget(inferred, wanted)) != null) {
                    through_defs = true;
                    continue;
                }
            }
            allocator.free(bindings);
            return null;
        }
        if (through_defs and (try Inference.firstDepViolation(
            n.context.env,
            n.theorem,
            n.rule.args,
            n.rule.arg_names,
            bindings,
        )) != null) {
            allocator.free(bindings);
            return null;
        }
        return bindings;
    }
};

fn tryApplyRuleApplicationWithCandidate(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    application: RuleApplication,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    line: ApplicationLine,
    rule_id: u32,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    pins: []const ?ExprId,
) anyerror!usize {
    const result = try applyRuleCandidateCore(
        self,
        context,
        application,
        line_assertion,
        expected_conclusion_hint,
        .{
            .theorem_name = context.assertion.name,
            .line_label = line.label,
            .span = line.assertion_span,
        },
        line,
        rule_id,
        theorem,
        theorem_vars,
        .full_application,
        pins,
        &.{},
    );
    return result.full_application;
}

/// One speculative attempt, run on COW clones of the caller's theorem and
/// vars. It owns the clones and the marks needed to undo what it appended to
/// the shared checked IR and inline-conclusion sink; the caller's state is
/// untouched until `promote`. Exactly one of `abort`/`promote` must run on a
/// returned attempt (`run` aborts a failed one itself).
const SpeculativeAttempt = struct {
    allocator: std.mem.Allocator,
    checked: *CheckedLines,
    checked_mark: usize,
    sink: ?*InlineConclusionSink,
    sink_mark: usize,
    oracle: ?*BindingOracle,
    oracle_mark: usize,
    open_goals: ?*OpenGoals.Records,
    open_goals_mark: usize,
    theorem: TheoremContext,
    theorem_vars: NameExprMap,
    line_idx: usize,

    fn run(
        self: *CompilerContext,
        context: *const RuleApplyContext,
        application: RuleApplication,
        line_assertion: LineAssertion,
        expected_conclusion_hint: ?ExprId,
        line: ApplicationLine,
        rule_id: u32,
        theorem: *const TheoremContext,
        theorem_vars: *const NameExprMap,
        pins: []const ?ExprId,
    ) anyerror!SpeculativeAttempt {
        const allocator = context.allocator;
        var attempt_theorem = try theorem.clone();
        const attempt_theorem_vars = cloneNameExprMap(
            allocator,
            theorem_vars,
        ) catch |err| {
            attempt_theorem.deinit();
            return err;
        };
        var attempt: SpeculativeAttempt = .{
            .allocator = allocator,
            .checked = context.checked,
            .checked_mark = context.checked.len(),
            .sink = self.inline_conclusion_sink,
            .sink_mark = if (self.inline_conclusion_sink) |sink| sink.mark() else 0,
            .oracle = self.binding_oracle,
            .oracle_mark = if (self.binding_oracle) |oracle| oracle.mark() else 0,
            .open_goals = context.open_goals,
            .open_goals_mark = if (context.open_goals) |records| records.items.len else 0,
            .theorem = attempt_theorem,
            .theorem_vars = attempt_theorem_vars,
            .line_idx = undefined,
        };
        attempt.line_idx = tryApplyRuleApplicationWithCandidate(
            self,
            context,
            application,
            line_assertion,
            expected_conclusion_hint,
            line,
            rule_id,
            &attempt.theorem,
            &attempt.theorem_vars,
            pins,
        ) catch |err| {
            attempt.abort();
            return err;
        };
        return attempt;
    }

    /// Discard everything the attempt produced.
    fn abort(attempt: *SpeculativeAttempt) void {
        CheckedIr.rollbackToMark(attempt.allocator, attempt.checked, attempt.checked_mark);
        if (attempt.sink) |sink| sink.rollback(attempt.sink_mark);
        if (attempt.oracle) |oracle| oracle.rollback(attempt.oracle_mark);
        if (attempt.open_goals) |records| records.shrinkRetainingCapacity(attempt.open_goals_mark);
        attempt.theorem_vars.deinit();
        attempt.theorem.deinit();
        attempt.* = undefined;
    }

    /// Replace the caller's theorem and vars with the attempt's and return
    /// the produced line index. On error the attempt is aborted.
    fn promote(
        attempt: *SpeculativeAttempt,
        theorem: *TheoremContext,
        theorem_vars: *NameExprMap,
    ) !usize {
        theorem.promote(&attempt.theorem) catch |err| {
            attempt.abort();
            return err;
        };
        const line_idx = attempt.line_idx;
        theorem_vars.deinit();
        theorem_vars.* = attempt.theorem_vars;
        attempt.* = undefined;
        return line_idx;
    }
};

fn hasInlineRef(application: RuleApplication) bool {
    for (application.refs) |ref| {
        if (ref == .application) return true;
    }
    return false;
}

/// Out of line, like the other helpers on the inline recursion path (see
/// `checkStackGuard`), so its frame is not part of every level's.
noinline fn principalPinsFor(
    allocator: std.mem.Allocator,
    context: *const RuleApplyContext,
    theorem: *const TheoremContext,
    rule_id: u32,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
) ![][]?ExprId {
    const expected = expected_conclusion_hint orelse switch (line_assertion) {
        .concrete => |expr| expr,
        .holey, .implicit_whole_conclusion => return &.{},
    };
    const rule = &context.env.rules.items[rule_id];
    const explicit = try allocator.alloc(?ExprId, rule.args.len);
    defer allocator.free(explicit);
    @memset(explicit, null);
    return ambiguousPrincipalPins(
        allocator,
        theorem,
        context.env,
        context.registry,
        rule,
        expected,
        explicit,
    );
}

fn elaborateRefs(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    line: ApplicationLine,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    rule: *const RuleDecl,
    partial_bindings: []const ?ExprId,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    source_refs: []const Ref,
    expected_ref_exprs: []const ?ExprId,
    refs: []CheckedRef,
    ref_exprs: []ExprId,
    /// Set to the index of the ref that failed, on error.
    failed_ref: *?usize,
) anyerror!void {
    // What each ref is known to state before any is elaborated: a theorem
    // hypothesis or an earlier line, on either side of an inline
    // application. Inline applications join as they are elaborated.
    const known = try context.allocator.alloc(?ExprId, source_refs.len);
    defer context.allocator.free(known);
    for (source_refs, known) |ref, *out| out.* = if (knownRef(context, theorem, ref)) |k| k.expr else null;
    // Open goals and markers go last: they tell the others nothing, and what
    // an inline proof to their right states can fix their goals.
    const order = try context.allocator.alloc(usize, source_refs.len);
    defer context.allocator.free(order);
    var placed: usize = 0;
    for ([_]bool{ false, true }) |open| for (source_refs, 0..) |ref, idx| {
        if (standsOpen(self, ref) != open) continue;
        order[placed] = idx;
        placed += 1;
    };
    for (order, 1..) |idx, next| {
        failed_ref.* = idx;
        const slot: PremiseSlot = .{
            .rule = rule,
            .partial_bindings = partial_bindings,
            .line_assertion = line_assertion,
            .expected_conclusion_hint = expected_conclusion_hint,
            .expected = expected_ref_exprs,
            .siblings = known,
            .idx = idx,
        };
        const made = elaborateRef(self, context, line, theorem, theorem_vars, source_refs[idx], slot) catch |err| {
            // The check stops here; the open goals still to come get what
            // their positions fix.
            if (err == error.UnfinishedLine) {
                try recordOpenGoals(context, theorem, theorem_vars, source_refs, slot, order[next..]);
            }
            return err;
        };
        refs[idx] = made.ref;
        ref_exprs[idx] = made.expr;
        known[idx] = made.expr;
    }
}

/// Elaborate `ref`, which stands in `slot`.
fn elaborateRef(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    line: ApplicationLine,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    ref: Ref,
    slot: PremiseSlot,
) anyerror!KnownRef {
    const inline_app = switch (ref) {
        .hyp, .line => return citedFact(self, context, theorem, line.label, ref),
        .application => |app| app,
    };
    const hint = try refinedInlineHint(context, theorem, slot);
    if (ProofScript.isOpenGoalRuleName(inline_app.rule_name) and OpenGoals.admitted(self)) {
        const idx = try admitInlineOpenGoal(
            self,
            context,
            theorem,
            theorem_vars,
            line.label,
            inline_app,
            hint,
            slot,
        );
        return .{ .ref = .{ .line = idx }, .expr = context.checked.at(idx).expr };
    }
    if (try admitNestedPlaceholder(self, context, theorem, inline_app, hint)) |idx| {
        return .{ .ref = .{ .line = idx }, .expr = context.checked.at(idx).expr };
    }
    const idx = try applyRuleApplication(
        self,
        context,
        inline_app,
        .implicit_whole_conclusion,
        hint,
        .{
            .theorem_name = context.assertion.name,
            .line_label = line.label,
            .span = inline_app.span,
        },
        line.forInline(inline_app),
        theorem,
        theorem_vars,
    );
    const conclusion = context.checked.at(idx).expr;
    try recordInlineConclusion(self, context, theorem, theorem_vars, inline_app.span, conclusion);
    return .{ .ref = .{ .line = idx }, .expr = conclusion };
}

/// Whether `ref` is an open goal or a marker, which is admitted as what its
/// position expects.
fn standsOpen(self: *const CompilerContext, ref: Ref) bool {
    const name = switch (ref) {
        .application => |app| app.rule_name,
        .hyp, .line => return false,
    };
    return (OpenGoals.admitted(self) and ProofScript.isOpenGoalRuleName(name)) or
        (self.allow_search_placeholders and self.isMarker(name));
}

/// A ref to a theorem hypothesis or an earlier line, and what it states.
const KnownRef = struct {
    ref: CheckedRef,
    expr: ExprId,
};

/// What `ref` cites and states, if that is known without elaborating it: a
/// theorem hypothesis or an earlier line. Null for an inline application, or
/// a ref that does not resolve (its own elaboration reports that).
fn knownRef(
    context: *const RuleApplyContext,
    theorem: *const TheoremContext,
    ref: Ref,
) ?KnownRef {
    return switch (ref) {
        .hyp => |hyp| switch (ProofScript.resolveHypRef(
            theorem.theorem_hyp_names,
            theorem.theorem_hyps.items.len,
            hyp,
        )) {
            .index => |idx| .{ .ref = .{ .hyp = idx }, .expr = theorem.theorem_hyps.items[idx] },
            .unknown, .ambiguous => null,
        },
        .line => |label| {
            const line_idx = context.labels.get(label.label) orelse return null;
            if (line_idx >= context.checked.len()) return null;
            return .{ .ref = .{ .line = line_idx }, .expr = context.checked.at(line_idx).expr };
        },
        .application => null,
    };
}

/// What `ref`, a hypothesis or an earlier line, cites and states. One that
/// names nothing is reported.
pub fn citedFact(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    theorem: *const TheoremContext,
    line_label: []const u8,
    ref: Ref,
) !KnownRef {
    if (knownRef(context, theorem, ref)) |known| return known;
    return switch (ref) {
        .hyp => |hyp| reportHypRef(self, context.assertion.name, line_label, hyp, ProofScript.resolveHypRef(
            theorem.theorem_hyp_names,
            theorem.theorem_hyps.items.len,
            hyp,
        ) == .ambiguous),
        .line => |label| reportUnknownLabel(self, context, line_label, label),
        .application => unreachable,
    };
}

/// Report the first thing `application` names that is not there: a rule, a
/// premise of one, a hypothesis or a line. A line that has a tactic call and
/// such a mistake checks with no proof the tactic could find.
pub fn checkNames(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    theorem: *const TheoremContext,
    application: RuleApplication,
    diag_context: ApplicationDiagnosticContext,
) !void {
    const name = application.rule_name;
    if (self.isMarker(name) or ProofScript.isOpenGoalRuleName(name)) return;
    if (!ProofScript.isTacticCallName(name) and !ProofScript.isSorryRuleName(name)) {
        const rule_id = try lookupRuleApplicationId(
            self,
            context.env,
            context.rule_catalog,
            context.parser.core.pos,
            context.labels,
            diag_context,
            application,
        );
        // A rule tried in its place may take another number of premises.
        if (context.registry.getFallbackRule(rule_id) == null) {
            try checkRefCount(self, application, context.env.rules.items[rule_id].hyps.len, diag_context);
        }
    }
    for (application.refs) |ref| switch (ref) {
        .hyp, .line => _ = try citedFact(self, context, theorem, diag_context.line_label.?, ref),
        .application => |child| try checkNames(self, context, theorem, child, diag_context),
    };
}

noinline fn checkRefCount(
    self: *CompilerContext,
    application: RuleApplication,
    expected: usize,
    diag_context: ApplicationDiagnosticContext,
) !void {
    if (application.refs.len == expected) return;
    self.setProof(CompilerDiag.withPhase(.{
        .kind = .ref_count_mismatch,
        .err = error.RefCountMismatch,
        .theorem_name = diag_context.theorem_name,
        .line_label = diag_context.line_label,
        .rule_name = application.rule_name,
        .span = application.refsOrRuleSpan(),
    }, .theorem_application));
    return error.RefCountMismatch;
}

/// Analysis only: a marker (`isMarker`) nested in an application, admitted
/// like `sorry!` as the goal `hint` its position expects, so a line holding
/// a second placeholder still checks with a search result in the first's
/// place (#409). Null, leaving the placeholder to fail as an unknown rule,
/// when it is not one or that goal is not determined.
noinline fn admitNestedPlaceholder(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    theorem: *const TheoremContext,
    inline_app: RuleApplication,
    hint: ?ExprId,
) !?usize {
    if (!self.allow_search_placeholders) return null;
    if (!self.isMarker(inline_app.rule_name)) return null;
    const goal = determinedGoal(theorem, hint) orelse return null;
    return try CheckedIr.appendSorryLine(context.checked, context.allocator, goal);
}

/// The slot of a reference: premise `idx` of `rule`, with what the line and
/// the known siblings say about the rule's binders.
const PremiseSlot = struct {
    rule: *const RuleDecl,
    partial_bindings: []const ?ExprId,
    line_assertion: LineAssertion,
    expected_conclusion_hint: ?ExprId,
    /// What the line alone expects of each premise.
    expected: []const ?ExprId,
    siblings: []const ?ExprId,
    idx: usize,
};

/// An open goal nested in an application, `mp [?, #1]`: admitted like
/// `sorry!` as the goal `hint` its position fixes, which is recorded for
/// the line's report. When the position fixes only part of the goal, that
/// part is the diagnostic and the line's check stops unfinished
/// (`error.UnfinishedLine`); the line walk reports it.
noinline fn admitInlineOpenGoal(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    theorem: *TheoremContext,
    theorem_vars: *const NameExprMap,
    line_label: []const u8,
    inline_app: RuleApplication,
    hint: ?ExprId,
    slot: PremiseSlot,
) !usize {
    if (determinedGoal(theorem, hint)) |goal| {
        if (context.open_goals) |records| try records.append(context.allocator, .{
            .at = inline_app.rule_span.start,
            .goal = try OpenGoals.formatGoal(
                context.allocator,
                theorem,
                context.env,
                context.parser,
                theorem_vars,
                goal,
            ),
        });
        return try CheckedIr.appendSorryLine(context.checked, context.allocator, goal);
    }
    const shown: ?[]const u8 = if (context.open_goals == null)
        null
    else if (try partialInlineGoal(context, theorem, slot, hint)) |partial|
        try OpenGoals.formatGoal(
            context.allocator,
            theorem,
            context.env,
            context.parser,
            theorem_vars,
            partial,
        )
    else
        null;
    self.setProof(OpenGoals.diagnostic(
        context.assertion.name,
        line_label,
        inline_app,
        shown,
    ));
    return error.UnfinishedLine;
}

/// Record what its position fixes of each open goal among `rest`, further
/// slots of the application `slot` is in, for the line's report.
noinline fn recordOpenGoals(
    context: *const RuleApplyContext,
    theorem: *TheoremContext,
    theorem_vars: *const NameExprMap,
    source_refs: []const Ref,
    slot: PremiseSlot,
    rest: []const usize,
) !void {
    const records = context.open_goals orelse return;
    for (rest) |idx| {
        const app = switch (source_refs[idx]) {
            .application => |app| app,
            .hyp, .line => continue,
        };
        if (!ProofScript.isOpenGoalRuleName(app.rule_name) or OpenGoals.hasBindings(app)) continue;
        var other = slot;
        other.idx = idx;
        const hint = try refinedInlineHint(context, theorem, other);
        const goal = (try partialInlineGoal(context, theorem, other, hint)) orelse continue;
        // A bare hole is no goal: the position fixes nothing of it.
        if (theorem.interner.node(goal).* == .placeholder) continue;
        try records.append(context.allocator, .{
            .at = app.rule_span.start,
            .goal = try OpenGoals.formatGoal(
                context.allocator,
                theorem,
                context.env,
                context.parser,
                theorem_vars,
                goal,
            ),
        });
    }
}

/// What an inline open goal's position fixes of its goal, when it does not
/// fix all of it: the premise with every binder the line and its known
/// siblings pin, and a hole of the binder's sort for each other one. Null
/// when not even that is known (a premise count that does not match).
fn partialInlineGoal(
    context: *const RuleApplyContext,
    theorem: *TheoremContext,
    slot: PremiseSlot,
    hint: ?ExprId,
) !?ExprId {
    if (hint) |holey| return holey;
    const rule = slot.rule;
    if (rule.hyps.len != slot.siblings.len or slot.idx >= rule.hyps.len) return null;
    const allocator = context.allocator;
    const bindings = try allocator.alloc(?ExprId, slot.partial_bindings.len);
    defer allocator.free(bindings);
    const snap = try allocator.alloc(?ExprId, slot.partial_bindings.len);
    defer allocator.free(snap);
    const goal = LineGoal.of(slot.expected_conclusion_hint, slot.line_assertion);
    try foldGoalAndSiblings(
        allocator,
        context.env,
        theorem,
        rule,
        goal,
        slot.partial_bindings,
        slot.siblings,
        true,
        bindings,
        snap,
    );
    // A part that differs from its template only inside an ACUI combiner,
    // whose members line up modulo order, still fixes the binders outside it.
    if (goal) |line_goal| switch (line_goal) {
        .expr => |expr| foldOutsideCombiners(theorem, context.registry, rule.concl, expr, bindings, snap),
        .holey => {},
    };
    for (rule.hyps, slot.siblings) |hyp, sibling| {
        foldOutsideCombiners(theorem, context.registry, hyp, sibling orelse continue, bindings, snap);
    }
    demoteAcuiSpineBindingsForRule(context.registry, rule, slot.partial_bindings, bindings);
    // Each binder still open is a hole of its sort, inside a combiner too,
    // so the members the premise does fix stay in its goal.
    const filled = try allocator.alloc(ExprId, bindings.len);
    defer allocator.free(filled);
    for (bindings, filled, rule.args) |binding, *out, arg| {
        out.* = binding orelse try theorem.addLineHolePlaceholder(arg.sort_name);
    }
    return try theorem.instantiateTemplate(rule.hyps[slot.idx], filled);
}

/// Fold `expr` through `template` like `foldTemplateOrRestore`, except that an
/// ACUI combiner subterm of the template matches anything and binds nothing.
/// All or nothing.
fn foldOutsideCombiners(
    theorem: *TheoremContext,
    registry: *const RewriteRegistry,
    template: TemplateExpr,
    expr: ExprId,
    bindings: []?ExprId,
    snap: []?ExprId,
) void {
    @memcpy(snap, bindings);
    if (!matchOutsideCombiners(theorem, registry, template, expr, bindings)) {
        @memcpy(bindings, snap);
    }
}

fn matchOutsideCombiners(
    theorem: *const TheoremContext,
    registry: *const RewriteRegistry,
    template: TemplateExpr,
    expr: ExprId,
    bindings: []?ExprId,
) bool {
    switch (template) {
        .binder => return theorem.matchTemplate(template, expr, bindings),
        .app => |app| {
            if (registry.hasStructuralCombiner(app.term_id)) return true;
            const node = theorem.interner.node(expr);
            if (node.* != .app or node.app.term_id != app.term_id or
                node.app.args.len != app.args.len) return false;
            for (app.args, node.app.args) |targ, earg| {
                if (!matchOutsideCombiners(theorem, registry, targ, earg, bindings)) return false;
            }
            return true;
        },
    }
}

/// A probed goal whose holes are placeholders (`probeRuleConclusion`) fixes
/// each rule variable the conclusion matches term for term, holes and all:
/// the conclusion must be that statement. Inference takes a placeholder for
/// a wildcard and would leave such a variable open, so it is bound here
/// first. All or nothing, and only for open variables.
fn bindProbeGoalParts(
    allocator: std.mem.Allocator,
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    line_assertion: LineAssertion,
    partial_bindings: []?ExprId,
) !void {
    const goal = switch (line_assertion) {
        .concrete => |expr| expr,
        .holey, .implicit_whole_conclusion => return,
    };
    if (!theorem.containsLineHole(goal)) return;
    const matched = try allocator.dupe(?ExprId, partial_bindings);
    defer allocator.free(matched);
    if (!theorem.matchTemplate(rule.concl, goal, matched)) return;
    @memcpy(partial_bindings, matched);
}

fn determinedGoal(theorem: *const TheoremContext, hint: ?ExprId) ?ExprId {
    const goal = hint orelse return null;
    if (theorem.containsPlaceholder(goal)) return null;
    return goal;
}

/// Report a hypothesis ref that names no hypothesis, or several. This and
/// `reportUnknownLabel` are out of line so their diagnostics are not part of
/// the `elaborateRefs` frame that stays live while inline applications
/// recurse.
pub noinline fn reportHypRef(
    self: *CompilerContext,
    theorem_name: []const u8,
    line_label: []const u8,
    hyp: ProofScript.HypRef,
    ambiguous: bool,
) anyerror {
    const err: CompilerDiag.DiagnosticError = if (ambiguous)
        error.AmbiguousHypothesisRef
    else
        error.UnknownHypothesisRef;
    self.setProof(CompilerDiag.withPhase(.{
        .kind = if (ambiguous)
            .ambiguous_hypothesis_ref
        else
            .unknown_hypothesis_ref,
        .err = err,
        .theorem_name = theorem_name,
        .line_label = line_label,
        .span = hyp.span,
        .detail = .{
            .hypothesis_ref = .written(hyp.index, hyp.name),
        },
    }, .theorem_application));
    return err;
}

pub noinline fn reportUnknownLabel(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    line_label: []const u8,
    label: ProofScript.LineRef,
) anyerror {
    var label_diag = CompilerDiag.withPhase(.{
        .kind = .unknown_label,
        .err = error.UnknownLabel,
        .theorem_name = context.assertion.name,
        .line_label = line_label,
        .name = label.label,
        .span = label.span,
    }, .theorem_application);
    if (labelAppearsInBlock(
        context.block_lines,
        label.label,
    )) {
        CompilerDiag.addNote(
            &label_diag,
            .label_belongs_to_later_line,
            .proof,
            null,
        );
    } else if (closestLabel(context.labels, label.label)) |suggestion| {
        label_diag.detail = .{ .name_suggestion = .{
            .suggestion = suggestion,
        } };
    }
    self.setProof(label_diag);
    return error.UnknownLabel;
}

/// Record the conclusion an inline application elaborated to, rendered with
/// declared notation and source binder names, for presentation features (the
/// `unpack` code action). Fallback retries re-record the same span; the last
/// entry wins, and entries from candidates that were rolled back are
/// harmless because consumers only read the sink after a proof that
/// checked. No-op (and free) when no sink is configured.
/// Out of line, like the other helpers on the inline recursion path (see
/// `checkStackGuard`), so its frame is not part of every level's.
noinline fn recordInlineConclusion(
    self: *CompilerContext,
    context: *const RuleApplyContext,
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,
    span: Span,
    conclusion: ExprId,
) !void {
    const sink = self.inline_conclusion_sink orelse return;
    var names = try ViewTrace.DiagNames.build(
        context.allocator,
        theorem,
        context.parser,
        theorem_vars,
    );
    defer names.deinit(context.allocator);
    // `unpack` splices the text into the source, so it must be whole.
    const rendered = try ViewTrace.formatExprNamedWhole(
        sink.allocator,
        theorem,
        context.env,
        &names,
        conclusion,
    ) orelse return;
    try sink.addOwned(span, rendered);
}

/// Sharpen an inline minor's expected-conclusion hint using the concrete
/// conclusions of its known siblings: those already elaborated, and theorem
/// hypotheses and earlier lines on either side.
///
/// The up-front hint passes (`inferExpectedRefsForInlineApplications` +
/// `fillHoleyInlineHints`) run before any ref is elaborated, so a
/// hypothesis-only binder shared between two hypotheses — `hoare_seq`'s `q` in
/// `⦃p⦄a⟦q⟧ > ⦃q⦄b⟦r⟧ > ⦃p⦄(a⨟b)⟦r⟧` — is left open: no ref expression is known
/// yet. By the time `elaborateRefs` reaches the ref in `slot`, every sibling it
/// has elaborated has a concrete conclusion, and so does every other one that is
/// a hypothesis or a line (`siblings`, null where not known yet). Folding those
/// conclusions back through the rule's hypothesis templates pins `q`, so the
/// minor's hint sharpens
/// from a hole (`⦃‹hole›⦄ skip ⟦p∧¬b⟧`) to the fully concrete
/// `⦃p∧¬b⦄ skip ⟦p∧¬b⟧`. Without it the minor demands an explicit binding
/// (`hoare_skip (p := p∧¬b)`), which strict replay cannot infer because
/// `hoare_skip`'s single binder `p` occupies both a holey pre and a concrete post
/// (bind `p := ‹hole›`, then mismatch on the post).
///
/// Conservative by construction:
///   - only a *null or holey* existing hint is ever replaced — a concrete hint
///     from the strict pre-pass is authoritative and returned unchanged;
///   - each fold is all-or-nothing, so nothing speculative is committed: the
///     conclusion's is an exact structural match (`matchTemplate`), a sibling's
///     may unfold definitions (`foldTemplateTransparent`: `#1 : good (rd a b)`
///     fixes `args`'s `k` through `rd a b = pr kr (pr a b)`); the conclusion is
///     folded first, and only if that leaves the minor open are the siblings folded
///     first instead (a sibling that differs from the conclusion only up to ACUI
///     would otherwise be rolled back whole); a holey line's conclusion fold
///     reads only its hole-free parts, so `$ _wff $ by mp [#1, or_r [..]]`
///     still takes `mp`'s `a` from `#1`;
///   - bare ACUI-combiner-spine binders are demoted before instantiation, so a
///     positional context split (`g,h ⊢ …` matched member-wise) declines to
///     refine rather than emit a wrong-but-concrete hint;
///   - instantiation is strict (`instantiateTemplatePartial`): a still-open binder
///     yields null and the original hint is kept.
/// Out of line, like the other helpers on the inline recursion path (see
/// `checkStackGuard`), so its frame is not part of every level's.
noinline fn refinedInlineHint(
    context: *const RuleApplyContext,
    theorem: *TheoremContext,
    slot: PremiseSlot,
) !?ExprId {
    const rule = slot.rule;
    const partial_bindings = slot.partial_bindings;
    const siblings = slot.siblings;
    const existing_hint = slot.expected[slot.idx];
    if (rule.hyps.len != siblings.len) return existing_hint;
    if (slot.idx >= rule.hyps.len) return existing_hint;

    // A concrete existing hint is authoritative; only null/holey ones are eligible.
    if (existing_hint) |hint| {
        if (!theorem.containsPlaceholder(hint)) return existing_hint;
    }

    const goal = LineGoal.of(slot.expected_conclusion_hint, slot.line_assertion) orelse
        return existing_hint;

    const allocator = context.allocator;
    const bindings = try allocator.alloc(?ExprId, partial_bindings.len);
    defer allocator.free(bindings);
    const snap = try allocator.alloc(?ExprId, partial_bindings.len);
    defer allocator.free(snap);

    // Conclusion first, then siblings. If a sibling disagrees with the
    // conclusion only up to ACUI (`emp , ¬a` vs `¬a` for a shared `g`), its
    // all-or-nothing fold rolls back and drops the binders only it could pin;
    // retry with the siblings first, leaving the conclusion to transport. With
    // no siblings the two orders coincide.
    const orders: []const bool = if (knownSiblingCount(siblings) == 0)
        &.{true}
    else
        &.{ true, false };
    for (orders) |conclusion_first| {
        try foldGoalAndSiblings(
            allocator,
            context.env,
            theorem,
            rule,
            goal,
            partial_bindings,
            siblings,
            conclusion_first,
            bindings,
            snap,
        );

        // Drop any positional ACUI-spine commitment so a context split cannot
        // leak a wrong-but-concrete hint (the fold declines rather than guesses).
        demoteAcuiSpineBindingsForRule(context.registry, rule, partial_bindings, bindings);

        if (try OpenTerms.instantiateTemplatePartial(
            theorem,
            rule.hyps[slot.idx],
            bindings,
        )) |refined| return refined;
    }
    return existing_hint;
}

fn knownSiblingCount(siblings: []const ?ExprId) usize {
    var count: usize = 0;
    for (siblings) |sibling| {
        if (sibling != null) count += 1;
    }
    return count;
}

/// `partial_bindings` plus what folding `goal` through `rule`'s conclusion
/// and each known sibling through its premise (through definitions) pins,
/// into `bindings` (`snap` is scratch of the same length). `siblings` is a
/// slice of `ExprId`, the refs before some position, or of `?ExprId`, null
/// where not known.
fn foldGoalAndSiblings(
    allocator: std.mem.Allocator,
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    goal: ?LineGoal,
    partial_bindings: []const ?ExprId,
    siblings: anytype,
    conclusion_first: bool,
    bindings: []?ExprId,
    snap: []?ExprId,
) !void {
    @memcpy(bindings, partial_bindings);
    if (conclusion_first) if (goal) |g| try foldLineGoal(theorem, rule, g, bindings, snap);
    for (siblings, 0..) |sibling, j| {
        const expr: ExprId = if (@TypeOf(sibling) == ?ExprId)
            sibling orelse continue
        else
            sibling;
        try foldTemplateTransparent(allocator, env, theorem, rule, rule.hyps[j], expr, bindings);
    }
    if (!conclusion_first) if (goal) |g| try foldLineGoal(theorem, rule, g, bindings, snap);
}

/// Fold `goal` through `rule`'s conclusion all-or-nothing. A holey line fixes
/// only the binders its hole-free parts determine.
fn foldLineGoal(
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    goal: LineGoal,
    bindings: []?ExprId,
    snap: []?ExprId,
) !void {
    switch (goal) {
        .expr => |expr| foldTemplateOrRestore(theorem, rule.concl, expr, bindings, snap),
        .holey => |holey| _ = try Holes.foldTemplateToSurface(theorem, rule.concl, holey.surface, bindings, snap),
    }
}

fn refSpan(ref: Ref) Span {
    return switch (ref) {
        .hyp => |hyp| hyp.span,
        .line => |line| line.span,
        .application => |application| application.span,
    };
}
