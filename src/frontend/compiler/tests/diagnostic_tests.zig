const helpers = @import("./helpers.zig");
const std = helpers.std;
const mm0 = helpers.mm0;
const Compiler = helpers.Compiler;
const readProofCase = helpers.readProofCase;
const expectHasNote = helpers.expectHasNote;
const expectNoteText = helpers.expectNoteText;
const expectNoteStartsWith = helpers.expectNoteStartsWith;

test "binder assignment sort mismatch names both sorts" {
    const mm0_src =
        \\sort obj;
        \\provable sort wff;
        \\term top: wff;
        \\axiom use_obj (x: obj): $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by use_obj (x := $ top $)
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.SortMismatch, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.parse_binding, diag.kind);
    try std.testing.expectEqualStrings(
        "binder assignment has the wrong sort",
        mm0.compilerDiagnosticSummary(diag),
    );
    try expectHasNote(
        diag,
        "the assignment parses, but as sort 'wff'; this binder " ++
            "expects sort 'obj'",
    );
}

test "binder assignment inner sort mismatch gets a subexpression note" {
    const mm0_src =
        \\sort obj;
        \\provable sort wff;
        \\term top: wff;
        \\term pair (a b: obj): obj;
        \\axiom use_obj (x: obj): $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by use_obj (x := $ pair top top $)
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.SortMismatch, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.parse_binding, diag.kind);
    try expectHasNote(
        diag,
        "a subexpression here is used where a different sort is expected",
    );
}

test "binder assignment boundness mismatch says bound variable" {
    const mm0_src =
        \\sort obj;
        \\provable sort wff;
        \\term top: wff;
        \\term all_o {x: obj} (p: wff): wff;
        \\axiom alli {x: obj} (p: wff): $ all_o x p $;
        \\theorem target {x: obj} (y: obj): $ all_o x top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ all_o x top $ by alli (x := $ y $)
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.BoundnessMismatch, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.parse_binding, diag.kind);
    try std.testing.expectEqualStrings(
        "binder assignment must be a bound variable",
        mm0.compilerDiagnosticSummary(diag),
    );
    try expectHasNote(
        diag,
        "the assignment parses with the right sort, but this binder " ++
            "requires a single bound variable",
    );
}

test "non-provable proof line statement names its sort" {
    const mm0_src =
        \\sort obj;
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem target (y: obj): $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ y $ by top_i
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.NotProvable, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.parse_assertion, diag.kind);
    try std.testing.expectEqualStrings(
        "the statement is not of a provable sort",
        mm0.compilerDiagnosticSummary(diag),
    );
    try expectHasNote(
        diag,
        "the statement parses, but as sort 'obj', which is not a " ++
            "provable sort",
    );
}

test "lemma header sort mismatch is not blamed on a rule" {
    const mm0_src =
        \\sort obj;
        \\provable sort wff;
        \\term top: wff;
        \\term pair (a b: obj): obj;
        \\axiom top_i: $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by top_i
        \\
        \\lemma bad (w: obj): $ pair top top $
        \\------
        \\l1: $ top $ by top_i
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.SortMismatch, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.parse_block_header, diag.kind);
    try std.testing.expectEqualStrings("bad", diag.block_name.?);
    try std.testing.expectEqualStrings(
        "a subexpression of the statement has the wrong sort",
        mm0.compilerDiagnosticSummary(diag),
    );
}

test "trailing math token is named and pinpointed" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top /\ top $ by top_i
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.TrailingMathTokens, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqualStrings("/\\", diag.detail.unknown_math_token.token);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("/\\", proof_src[span.start..span.end]);
    try expectHasNote(
        diag,
        "the expression to the left parses on its own; this token is " ++
            "not a notation that can extend it",
    );
}

test "missing semicolon names the expected character" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $
        \\theorem target: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.UnexpectedChar, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(@as(u8, ';'), diag.detail.expected_char.ch);
    try expectHasNote(
        diag,
        "usually a missing ';' at the end of the declaration " ++
            "before this point",
    );
}

test "lemma header math error is remapped onto the real source" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by top_i
        \\
        \\lemma bad: $ top zz $
        \\------
        \\l1: $ top $ by top_i
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.TrailingMathTokens, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.parse_block_header, diag.kind);
    try std.testing.expectEqualStrings("zz", diag.detail.unknown_math_token.token);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("zz", proof_src[span.start..span.end]);
}

test "unknown math token gets a not-declared hint note" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ zz $ by top_i
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.UnknownMathToken, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.parse_assertion, diag.kind);
    try expectHasNote(
        diag,
        "the token is not a variable of this theorem, nor a term or " ++
            "notation of the theory",
    );
}

test "compiler preserves nested fallback first failure diagnostics" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term mid: wff;
        \\term bot: wff;
        \\axiom top_i: $ top $;
        \\axiom keep: $ top $ > $ top $;
        \\axiom need_bot: $ bot $ > $ top $;
        \\--| @fallback need_bot
        \\axiom need_mid: $ mid $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [need_mid [top_i []]]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.HypothesisMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.HypothesisMismatch, diag.err);
    try std.testing.expectEqual(.hypothesis_mismatch, diag.kind);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.theorem_application,
        diag.phase.?,
    );
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("need_mid", diag.rule_name.?);
    try std.testing.expectEqualStrings("top_i", diag.name.?);
    const premise = diag.detail.premise_mismatch;
    try std.testing.expectEqual(@as(usize, 1), premise.premise);
    try std.testing.expect(premise.hypothesis_index == null);
    try std.testing.expect(premise.hypothesis_name == null);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("top_i []", proof_src[span.start..span.end]);
}

test "hypothesis mismatch names the premise and the cited theorem hypothesis" {
    const mm0_src =
        \\provable sort wff;
        \\term a: wff;
        \\term b: wff;
        \\term c: wff;
        \\axiom both: $ a $ > $ b $ > $ c $;
        \\theorem target: $ a $ > $ a $ > $ c $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ c $ by both [#1, #2]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.HypothesisMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.hypothesis_mismatch, diag.kind);
    try std.testing.expectEqualStrings("both", diag.rule_name.?);
    const premise = diag.detail.premise_mismatch;
    try std.testing.expectEqual(@as(usize, 2), premise.premise);
    try std.testing.expectEqual(@as(?usize, 2), premise.hypothesis_index);
    try std.testing.expect(premise.hypothesis_name == null);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("#2", proof_src[span.start..span.end]);
}

test "compiler pinpoints nested fallback cycles" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term bot: wff;
        \\axiom top_i: $ top $;
        \\axiom keep: $ top $ > $ top $;
        \\--| @fallback step_a
        \\axiom step_a: $ bot $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [step_a [top_i []]]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.FallbackCycle, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.FallbackCycle, diag.err);
    try std.testing.expectEqual(.generic, diag.kind);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.theorem_application,
        diag.phase.?,
    );
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("step_a", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("step_a", proof_src[span.start..span.end]);
}

test "compiler pinpoints later nested rules" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\axiom keep: $ top $ > $ top $;
        \\theorem first: $ top $;
        \\theorem later: $ top $;
    ;
    const proof_src =
        \\first
        \\-----
        \\l1: $ top $ by keep [later []]
        \\
        \\later
        \\-----
        \\l1: $ top $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.RuleNotYetAvailable,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.RuleNotYetAvailable, diag.err);
    try std.testing.expectEqual(.rule_not_yet_available, diag.kind);
    try std.testing.expectEqualStrings("first", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("later", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("later", proof_src[span.start..span.end]);
}

test "compiler pinpoints duplicate proof labels" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem dup_label: $ top $;
    ;
    const proof_src =
        \\dup_label
        \\---------
        \\l1: $ top $ by top_i []
        \\l1: $ top $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.DuplicateLabel, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DuplicateLabel, diag.err);
    try std.testing.expectEqualStrings("dup_label", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("l1", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("l1", proof_src[span.start..span.end]);
}

test "compiler pinpoints unknown proof rules" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem bad_rule: $ top $;
    ;
    const proof_src =
        \\bad_rule
        \\--------
        \\l1: $ top $ by missing_rule []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.UnknownRule, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnknownRule, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
    try std.testing.expectEqualStrings("bad_rule", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("missing_rule", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "missing_rule",
        proof_src[span.start..span.end],
    );
}

test "compiler distinguishes rules declared later in mm0 order" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem first: $ top $;
        \\theorem second: $ top $;
    ;
    const proof_src =
        \\first
        \\-----
        \\l1: $ top $ by second []
        \\
        \\second
        \\------
        \\l1: $ top $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.RuleNotYetAvailable,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.RuleNotYetAvailable, diag.err);
    try std.testing.expectEqual(.rule_not_yet_available, diag.kind);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
    try std.testing.expectEqualStrings("first", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("second", diag.rule_name.?);
    try std.testing.expectEqualStrings(
        "rule is declared later and is not yet available here",
        mm0.compilerDiagnosticSummary(diag),
    );
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.theorem_application,
        diag.phase.?,
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("second", proof_src[span.start..span.end]);
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "rule is declared later in the mm0 file",
        diag.noteSlice()[0],
    );
    try std.testing.expectEqual(@as(usize, 1), diag.relatedSlice().len);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticSource.mm0,
        diag.relatedSlice()[0].source,
    );
    try std.testing.expectEqual(
        mm0.CompilerRelatedLabel.rule_declaration_here,
        diag.relatedSlice()[0].label,
    );
    try std.testing.expectEqualStrings(
        "second",
        mm0_src[diag.relatedSlice()[0].span.start..diag.relatedSlice()[0].span.end],
    );
}

test "a rule declared later stays later after local lemmas" {
    // Two `.auf` lemmas grow the rule table past the `.mm0` assertions
    // checked so far; `later` is still ahead of `t`.
    const mm0_src =
        \\provable sort wff;
        \\term tt: wff;
        \\axiom a0: $ tt $;
        \\theorem t: $ tt $;
        \\axiom later: $ tt $;
    ;
    const proof_src =
        \\lemma lem1: $ tt $
        \\----
        \\l1: $ tt $ by a0 []
        \\
        \\lemma lem2: $ tt $
        \\----
        \\l1: $ tt $ by a0 []
        \\
        \\t
        \\---
        \\l1: $ tt $ by later []
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof_src);
    try std.testing.expectError(error.RuleNotYetAvailable, compiler.check());
}

test "a rule declared later is found ahead of a malformed statement" {
    const mm0_src =
        \\provable sort wff;
        \\term tt: wff;
        \\axiom a0: $ tt $;
        \\theorem t: $ tt $;
        \\axiom later: $ tt $;
        \\axiom broken $ tt
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ tt $ by later []
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof_src);
    try std.testing.expectError(error.RuleNotYetAvailable, compiler.check());
}
test "compiler retries theorem lines through fallback chains" {
    const mm0_src =
        \\provable sort wff;
        \\term and (a b: wff): wff;
        \\term fst (a b: wff): wff;
        \\term snd (a b: wff): wff;
        \\axiom and_elim_right (a b: wff): $ and a b $ > $ snd a b $;
        \\--| @fallback and_elim_right
        \\axiom and_elim_mid (a b: wff): $ and a b $ > $ fst a b $;
        \\--| @fallback and_elim_mid
        \\axiom and_elim (a b: wff): $ and a b $ > $ fst a b $;
        \\theorem use_fallback (a b: wff): $ and a b $ > $ snd a b $;
    ;
    const proof_src =
        \\use_fallback
        \\------------
        \\l1: $ snd a b $ by and_elim [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
}

test "final mismatch reports reconciliation attempts" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term mid: wff;
        \\axiom top_i: $ top $;
        \\theorem need_mid: $ mid $;
    ;
    const proof_src =
        \\need_mid
        \\--------
        \\l1: $ top $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.FinalLineMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.FinalLineMismatch, diag.err);
    try std.testing.expectEqual(.final_line_mismatch, diag.kind);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.final_reconciliation,
        diag.phase.?,
    );
    try std.testing.expectEqual(@as(usize, 4), diag.noteSlice().len);
    try expectNoteStartsWith(
        "the theorem concludes: ",
        diag.noteSlice()[0],
    );
    try expectNoteStartsWith(
        "the last line proves: ",
        diag.noteSlice()[1],
    );
    try expectNoteText(
        "the two do not match, even with definitions unfolded",
        diag.noteSlice()[2],
    );
    try expectNoteText(
        "nor after normalization",
        diag.noteSlice()[3],
    );
}

test "compiler reports fallback cycles when every candidate fails" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term mid: wff;
        \\--| @fallback step_a
        \\axiom step_a: $ top $;
        \\theorem bad_cycle: $ mid $;
    ;
    const proof_src =
        \\bad_cycle
        \\---------
        \\l1: $ mid $ by step_a []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.FallbackCycle, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.FallbackCycle, diag.err);
    try std.testing.expectEqualStrings("bad_cycle", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("step_a", diag.rule_name.?);
}

test "compiler preserves the first fallback failure diagnostic" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term bot: wff;
        \\term mid: wff;
        \\axiom step_b: $ bot $;
        \\--| @fallback step_b
        \\axiom step_a: $ top $;
        \\theorem bad_fallback: $ mid $;
    ;
    const proof_src =
        \\bad_fallback
        \\------------
        \\l1: $ mid $ by step_a []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.ConclusionMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.ConclusionMismatch, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
    try std.testing.expectEqualStrings("bad_fallback", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("step_a", diag.rule_name.?);
    try std.testing.expectEqual(@as(usize, 2), diag.noteSlice().len);
    try expectNoteText(
        "expected: top",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "actual: mid",
        diag.noteSlice()[1],
    );
}

test "compiler notes exhausted fallback chains for holey assertions" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\--| @hole _obj
        \\provable sort obj;
        \\term top: wff;
        \\term bot: wff;
        \\axiom step_b: $ bot $;
        \\--| @fallback step_b
        \\axiom step_a: $ top $;
        \\theorem bad_fallback: $ top $;
    ;
    const proof_src =
        \\bad_fallback
        \\------------
        \\l1: $ _obj $ by step_a []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.HoleConclusionMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.HoleConclusionMismatch, diag.err);
    try std.testing.expectEqual(@as(usize, 2), diag.noteSlice().len);
    try expectNoteText(
        "hole _obj expected sort obj but matched wff",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "fallback chain exhausted for holey assertion; " ++
            "showing first candidate failure",
        diag.noteSlice()[1],
    );
    const note_span = diag.noteSlice()[1].span orelse {
        return error.ExpectedDiagnosticSpan;
    };
    try std.testing.expectEqualStrings(
        "_obj",
        proof_src[note_span.start..note_span.end],
    );
}

test "compiler pinpoints proof parser identifier errors" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad_parse: $ top $;
    ;
    const proof_src =
        \\bad_parse
        \\---------
        \\l1: $ top $ by [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.ExpectedIdentifier, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.ExpectedIdentifier, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
    try std.testing.expectEqualStrings("bad_parse", diag.theorem_name.?);
    try std.testing.expectEqualStrings("bad_parse", diag.block_name.?);
    try std.testing.expectEqualStrings(
        "expected identifier",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("[", proof_src[span.start..span.end]);
}

test "compiler pinpoints missing proof block underlines" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad_parse: $ top $;
    ;
    const proof_src =
        \\bad_parse
        \\l1: $ top $ by keep []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.ExpectedBlockUnderline,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.ExpectedBlockUnderline, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
    try std.testing.expectEqualStrings("bad_parse", diag.theorem_name.?);
    try std.testing.expectEqualStrings("bad_parse", diag.block_name.?);
    try std.testing.expectEqualStrings(
        "expected underline after proof block header",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "l1: $ top $ by keep []",
        proof_src[span.start..span.end],
    );
}

test "compiler check diagnostics are marked as mm0 source" {
    const mm0_src =
        \\provable sort wff;
        \\term foo: wff;
        \\axiom dup: $ foo $;
        \\axiom dup: $ foo $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.DuplicateAssertionName, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DuplicateAssertionName, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("dup", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("dup", mm0_src[span.start..span.end]);
}

test "compiler pinpoints mm0 parser identifier errors" {
    const mm0_src =
        \\provable sort wff;
        \\theorem [: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.ExpectedIdent, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.ExpectedIdent, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings(
        "expected identifier",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("[", mm0_src[span.start..span.end]);
}

test "compiler records inference diagnostics for omitted arguments" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\axiom ax_keep (a b: wff): $ a $ > $ a -> b -> a $;
        \\theorem keep_bad (a b: wff): $ a $ > $ a -> b -> a $;
    ;
    const proof_src =
        \\keep_bad
        \\--------
        \\l1: $ b -> a -> b $ by ax_keep [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    // All binders are solvable from the stated conclusion (a := b, b := a),
    // so inference completes and defers the bad reference to theorem
    // application, which reports the mismatched hypothesis directly instead
    // of a generic inference failure.
    try std.testing.expectError(error.HypothesisMismatch, compiler.compileMmb(
        std.testing.allocator,
    ));
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.HypothesisMismatch, diag.err);
    try std.testing.expectEqualStrings(
        "a cited premise does not match the hypothesis the rule expects there",
        mm0.compilerDiagnosticSummary(diag),
    );
    try std.testing.expectEqualStrings("keep_bad", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("ax_keep", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "#1",
        proof_src[span.start..span.end],
    );
}

test "compiler pinpoints unknown math tokens in proof assertions" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem bad_token: $ top $;
    ;
    const proof_src =
        \\bad_token
        \\---------
        \\l1: $ bogus $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.UnknownMathToken,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnknownMathToken, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
    try std.testing.expectEqualStrings("bad_token", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("bogus", proof_src[span.start..span.end]);
    switch (diag.detail) {
        .unknown_math_token => |detail| {
            try std.testing.expectEqualStrings("bogus", detail.token);
        },
        else => return error.ExpectedUnknownMathTokenDetail,
    }
}

test "compiler explains proof hole sort mismatches" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\--| @hole _obj
        \\provable sort obj;
        \\term top: wff;
        \\term thing: obj;
        \\axiom top_i: $ top $;
        \\theorem bad: $ top $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ _obj $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.HoleConclusionMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.HoleConclusionMismatch, diag.err);
    try std.testing.expectEqual(.conclusion_mismatch, diag.kind);
    try std.testing.expectEqualStrings(
        "the visible parts of the statement do not match the rule's conclusion",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("_obj", proof_src[span.start..span.end]);
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "hole _obj expected sort obj but matched wff",
        diag.noteSlice()[0],
    );
    const note_span = diag.noteSlice()[0].span orelse {
        return error.ExpectedDiagnosticSpan;
    };
    try std.testing.expectEqualStrings(
        "_obj",
        proof_src[note_span.start..note_span.end],
    );
}

test "compiler explains proof hole visible structure mismatches" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\axiom ax_keep (a b: wff): $ a $ > $ a -> b -> a $;
        \\theorem bad (a b: wff): $ a $ > $ a -> b -> a $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ b -> _wff $ by ax_keep (a := $ a $, b := $ b $) [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.HoleConclusionMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.HoleConclusionMismatch, diag.err);
    try std.testing.expectEqual(.conclusion_mismatch, diag.kind);
    try std.testing.expectEqualStrings(
        "the visible parts of the statement do not match the rule's conclusion",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "$ b -> _wff $",
        proof_src[span.start..span.end],
    );
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "the visible parts of the statement do not match " ++
            "the rule's conclusion",
        diag.noteSlice()[0],
    );
    try std.testing.expect(diag.noteSlice()[0].span == null);
}

test "compiler explains proof holes that leave binders unsolved" {
    // The cited premise fixes the hole before the line is checked, so the
    // error is the one the line gets written out.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\provable sort wff;
        \\axiom ax_vacuous (a b: wff): $ a $ > $ a $;
        \\theorem bad (a b: wff): $ a $ > $ a $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ _wff $ by ax_vacuous [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.MissingBinderAssignment,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.MissingBinderAssignment, diag.err);
    try std.testing.expectEqual(.missing_binder_assignment, diag.kind);
    try std.testing.expectEqualStrings("b", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("ax_vacuous", proof_src[span.start..span.end]);
    switch (diag.detail) {
        .missing_binder_assignment => |detail| {
            try std.testing.expectEqualStrings("b", detail.binder_name);
            try std.testing.expectEqual(.strict_replay, detail.path);
        },
        else => return error.ExpectedMissingBinderDetail,
    }
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "inferred bindings before failure: a = a",
        diag.noteSlice()[0],
    );
}

test "compiler names the binder a hole no line fixes leaves unsolved" {
    // Nothing fixes the holes of `l1`, so the pre-pass leaves the line
    // holey and its own check reports the binder.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\provable sort wff;
        \\term pair (a b: wff): wff;
        \\axiom ax_pair (a b: wff): $ pair a b $;
        \\theorem bad (a b: wff): $ pair a b $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ pair _wff _wff $ by ax_pair []
        \\l2: $ pair a b $ by ax_pair []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.MissingBinderAssignment,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.missing_binder_assignment, diag.kind);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("a", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("_wff", proof_src[span.start..span.end]);
    try std.testing.expectEqual(@as(usize, "l1: $ pair ".len + "bad\n---\n".len), span.start);
    switch (diag.detail) {
        .missing_binder_assignment => |detail| {
            try std.testing.expectEqualStrings("a", detail.binder_name);
            try std.testing.expectEqual(.holey_surface_match, detail.path);
        },
        else => return error.ExpectedMissingBinderDetail,
    }
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "holey assertion left binder a unsolved",
        diag.noteSlice()[0],
    );
}

test "compiler reports which binder assignment is missing" {
    const mm0_src =
        \\provable sort wff;
        \\axiom ax_vacuous (a b: wff): $ a $ > $ a $;
        \\theorem vacuous (a b: wff): $ a $ > $ a $;
    ;
    const proof_src =
        \\vacuous
        \\--------
        \\l1: $ a $ by ax_vacuous (a := $ a $) [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.MissingBinderAssignment,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.MissingBinderAssignment, diag.err);
    try std.testing.expectEqual(.missing_binder_assignment, diag.kind);
    try std.testing.expectEqual(mm0.CompilerDiagnosticPhase.inference, diag.phase.?);
    try std.testing.expectEqualStrings("vacuous", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("ax_vacuous", diag.rule_name.?);
    try std.testing.expectEqualStrings("b", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "(a := $ a $)",
        proof_src[span.start..span.end],
    );
    switch (diag.detail) {
        .missing_binder_assignment => |detail| {
            try std.testing.expectEqualStrings("b", detail.binder_name);
            try std.testing.expectEqual(.strict_replay, detail.path);
        },
        else => return error.ExpectedMissingBinderDetail,
    }
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "explicit bindings: a = a",
        diag.noteSlice()[0],
    );
}

test "structural inference names the binder no reading solves" {
    // `k` occurs nowhere in `leftover`'s statement, so every reading of the
    // context leaves it open; `u`, which the user did not give either, is
    // solved.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort fml;
        \\sort obj;
        \\sort hyps;
        \\term emp: hyps;
        \\--| @acui hyps_assoc hyps_comm emp hyps_idem
        \\term join (G H: hyps): hyps;
        \\infixl join: $,$ prec 5;
        \\term hyps_eq (G H: hyps): wff;
        \\--| @relation hyps hyps_eq hyps_refl hyps_trans hyps_sym _
        \\axiom hyps_refl (G: hyps): $ hyps_eq G G $;
        \\axiom hyps_trans (G H K: hyps): $ hyps_eq G H $ > $ hyps_eq H K $ > $ hyps_eq G K $;
        \\axiom hyps_sym (G H: hyps): $ hyps_eq G H $ > $ hyps_eq H G $;
        \\axiom hyps_assoc (G H K: hyps): $ hyps_eq ((G , H) , K) (G , (H , K)) $;
        \\axiom hyps_comm (G H: hyps): $ hyps_eq (G , H) (H , G) $;
        \\axiom hyps_idem (G: hyps): $ hyps_eq (G , G) G $;
        \\axiom hyps_unit (G: hyps): $ hyps_eq (emp , G) G $;
        \\term nd (G: hyps) (p: fml): wff;
        \\infixl nd: $|-$ prec 0;
        \\term ex {x: obj} (p: fml x): fml;
        \\term P (a: obj): fml;
        \\axiom leftover {u k: obj} (G: hyps) (a: obj): $ G |- ex u (P a) $ > $ G |- ex u (P a) $;
        \\theorem use {u: obj} (G: hyps) (a: obj): $ G |- ex u (P a) $ > $ G |- ex u (P a) $;
    ;
    const proof_src =
        \\use
        \\---
        \\l1: $ G |- ex u (P a) $ by leftover [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.MissingBinderAssignment,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.missing_binder_assignment, diag.kind);
    try std.testing.expectEqualStrings("k", diag.name.?);
    switch (diag.detail) {
        .missing_binder_assignment => |detail| {
            try std.testing.expectEqualStrings("k", detail.binder_name);
            try std.testing.expectEqual(.structural_solver, detail.path);
        },
        else => return error.ExpectedMissingBinderDetail,
    }
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "inferred bindings before failure: u = u; G = G; a = a",
        diag.noteSlice()[0],
    );
}

test "inference on a @rewrite premise points at a @view" {
    // `ex x (P y)` fixes `p := P y`, which does not mention `x`, so `sb_vac`
    // erases the witness and nothing in the line forces `t`: any filling
    // fits, the failure is not "no filling matches", and a @view is the fix.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort obj;
        \\sort ctx;
        \\term ctx_eq (g h: ctx): wff;
        \\term emp: ctx;
        \\--| @acui ctx_assoc ctx_comm emp ctx_idem
        \\term join (g h: ctx): ctx;
        \\infixl join: $,$ prec 5;
        \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
        \\axiom ctx_refl (g: ctx): $ ctx_eq g g $;
        \\axiom ctx_trans (g h i: ctx): $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
        \\axiom ctx_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
        \\axiom ctx_assoc (g h i: ctx): $ ctx_eq ((g , h) , i) (g , (h , i)) $;
        \\axiom ctx_comm (g h: ctx): $ ctx_eq (g , h) (h , g) $;
        \\axiom ctx_idem (g: ctx): $ ctx_eq (g , g) g $;
        \\axiom ctx_unit (g: ctx): $ ctx_eq (emp , g) g $;
        \\term iff (a b: wff): wff;
        \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
        \\axiom iff_refl (a: wff): $ iff a a $;
        \\axiom iff_trans (a b c: wff): $ iff a b $ > $ iff b c $ > $ iff a c $;
        \\axiom iff_sym (a b: wff): $ iff a b $ > $ iff b a $;
        \\axiom iff_mp (a b: wff): $ iff a b $ > $ a $ > $ b $;
        \\term nd (g: ctx) (a: wff): wff;
        \\infixl nd: $|-$ prec 0;
        \\--| @congr
        \\axiom nd_congr (g h: ctx) (a b: wff): $ ctx_eq g h $ > $ iff a b $ > $ iff (g |- a) (h |- b) $;
        \\term P (a: obj): wff;
        \\term ex {x: obj} (p: wff x): wff;
        \\term sb {x: obj} (t: obj x) (p: wff x): wff;
        \\--| @rewrite
        \\axiom sb_vac {x: obj} (t: obj x) (p: wff): $ iff (sb x t p) p $;
        \\--| @rewrite
        \\axiom sb_P {x: obj} (t: obj x): $ iff (sb x t (P x)) (P t) $;
        \\axiom ex_intro_raw {x: obj} (g: ctx x) (t: obj x) (p: wff x):
        \\  $ g |- sb x t p $ > $ g |- ex x p $;
        \\theorem exists_vac {x: obj} (g: ctx) (y: obj): $ g |- P y $ > $ g |- ex x (P y) $;
    ;
    const proof_src =
        \\exists_vac
        \\----------
        \\l1: $ g |- ex x (P y) $ by ex_intro_raw [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.UnifyMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.inference_failed, diag.kind);
    switch (diag.detail) {
        .inference_failure => |detail| {
            try std.testing.expectEqual(.structural_solver, detail.path);
            try std.testing.expect(detail.first_unsolved_binder_name == null);
        },
        else => return error.ExpectedInferenceFailureDetail,
    }
    try std.testing.expectEqual(@as(usize, 3), diag.noteSlice().len);
    try expectNoteText(
        "cited premise 1 does not match hypothesis 1 of the rule",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "the cited premise proves: g |- P y",
        diag.noteSlice()[1],
    );
    try expectNoteText(
        "hypothesis 1 of the rule holds a term with @rewrite rules (sb); " ++
            "a @view annotation may be required to help infer the rule's " ++
            "variables",
        diag.noteSlice()[2],
    );
}

test "compiler names the binder an inline minor's refs leave open" {
    // `q` fixes `or_l`'s `a`; the hole hides `b`, which nothing determines.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\provable sort wff;
        \\--| @hole _obj
        \\sort obj;
        \\term c: obj;
        \\term P (x: obj): wff;
        \\term Q: wff;
        \\term and (a b: wff): wff;
        \\infixl and: $/\$ prec 20;
        \\term or (a b: wff): wff;
        \\infixl or: $\/$ prec 30;
        \\axiom pc: $ P c $;
        \\axiom q: $ Q $;
        \\axiom and_intro (a b: wff): $ a $ > $ b $ > $ a /\ b $;
        \\axiom or_l (a b: wff): $ a $ > $ a \/ b $;
        \\theorem bad: $ (Q \/ P c) /\ P c $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ (Q \/ P _obj) /\ P c $ by and_intro [or_l [q []], pc []]
        \\l2: $ (Q \/ P c) /\ P c $ by and_intro [or_l [q []], pc []]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.MissingBinderAssignment,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqualStrings("or_l", diag.rule_name.?);
    try std.testing.expectEqualStrings("b", diag.name.?);
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    try expectNoteText(
        "inferred bindings before failure: a = Q",
        diag.noteSlice()[0],
    );
}

test "inference failure names the clashing operator in the conclusion" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\term an (a b: wff): wff; infixl an: $&$ prec 30;
        \\axiom ax_keep (a b: wff): $ a $ > $ a -> b -> a $;
        \\theorem bad (a b: wff): $ a $ > $ a & b $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ a & b $ by ax_keep [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.TermMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.TermMismatch, diag.err);
    try std.testing.expectEqual(.inference_failed, diag.kind);
    try std.testing.expectEqualStrings(
        "the statement or a cited premise does not have the shape " ++
            "this rule requires",
        mm0.compilerDiagnosticSummary(diag),
    );
    try std.testing.expect(diag.noteSlice().len >= 2);
    try expectNoteText(
        "the statement does not match the rule's conclusion",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "the rule requires 'imp' at the mismatch, but found: a & b",
        diag.noteSlice()[1],
    );
}

test "inference failure reports a rule variable needing two values" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\axiom ax_dup (a b: wff): $ a -> a -> b $;
        \\theorem bad (p q r: wff): $ p -> q -> r $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ p -> q -> r $ by ax_dup []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.UnifyMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnifyMismatch, diag.err);
    try std.testing.expectEqualStrings(
        "the statement and cited premises could not be matched " ++
            "against this rule",
        mm0.compilerDiagnosticSummary(diag),
    );
    try std.testing.expect(diag.noteSlice().len >= 4);
    try expectNoteText(
        "the statement does not match the rule's conclusion",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "rule variable a would need two different values",
        diag.noteSlice()[1],
    );
    try expectNoteText(
        "already matched: p",
        diag.noteSlice()[2],
    );
    try expectNoteText(
        "at the mismatch: q",
        diag.noteSlice()[3],
    );
}

test "inference failure names the mismatching cited premise" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\term an (a b: wff): wff; infixl an: $&$ prec 30;
        \\axiom cut2 (a b: wff): $ a & a $ > $ b $;
        \\theorem bad (p q: wff): $ p -> p $ > $ q $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ q $ by cut2 [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.TermMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.TermMismatch, diag.err);
    try std.testing.expect(diag.noteSlice().len >= 2);
    try expectNoteText(
        "cited premise 1 does not match hypothesis 1 of the rule",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "the rule requires 'an' at the mismatch, but found: p -> p",
        diag.noteSlice()[1],
    );
}

// Shared ACUI sequent theory for the structural-solver clash tests: rules
// with ctx binders route inference through the structural solver, whose
// failures used to surface with no clash-site notes at all.
const acui_clash_mm0_prefix =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort ctx;
    \\term iff (a b: wff): wff;
    \\infixr iff: $<->$ prec 20;
    \\term ctx_eq (g h: ctx): wff;
    \\term emp: ctx;
    \\--| @acui ctx_assoc ctx_comm emp ctx_idem
    \\term join (g h: ctx): ctx;
    \\infixl join: $,$ prec 5;
    \\term hyp (a: wff): ctx;
    \\coercion hyp: wff > ctx;
    \\term seq (g d: ctx): wff;
    \\infixl seq: $==>$ prec 0;
    \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (a: wff): $ a <-> a $;
    \\axiom iff_trans (a b c: wff):
    \\  $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
    \\axiom iff_sym (a b: wff): $ a <-> b $ > $ b <-> a $;
    \\axiom iff_mp (a b: wff): $ a <-> b $ > $ a $ > $ b $;
    \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
    \\axiom ctx_refl (g: ctx): $ ctx_eq g g $;
    \\axiom ctx_trans (g h i: ctx):
    \\  $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
    \\axiom ctx_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
    \\axiom ctx_assoc (g h i: ctx):
    \\  $ ctx_eq ((g , h) , i) (g , (h , i)) $;
    \\axiom ctx_comm (g h: ctx): $ ctx_eq (g , h) (h , g) $;
    \\axiom ctx_idem (g: ctx): $ ctx_eq (g , g) g $;
    \\axiom ctx_unit (g: ctx): $ ctx_eq (emp , g) g $;
    \\--| @congr
    \\axiom seq_congr (g1 g2 d1 d2: ctx):
    \\  $ ctx_eq g1 g2 $ > $ ctx_eq d1 d2 $ > $ (g1 ==> d1) <-> (g2 ==> d2) $;
    \\axiom balance (g h: ctx): $ g , h ==> g , h $;
    \\
;

test "structural solver failure locates the conclusion clash" {
    const mm0_src = acui_clash_mm0_prefix ++
        \\theorem bad_concl (x: wff): $ x <-> x $;
    ;
    const proof_src =
        \\bad_concl
        \\---------
        \\l1: $ x <-> x $ by balance []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.UnifyMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnifyMismatch, diag.err);
    switch (diag.detail) {
        .inference_failure => |detail| {
            try std.testing.expectEqual(.structural_solver, detail.path);
        },
        else => return error.ExpectedInferenceFailureDetail,
    }
    try std.testing.expect(diag.noteSlice().len >= 2);
    try expectNoteText(
        "the statement does not match the rule's conclusion",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "no way of filling in the rule's variables makes them match",
        diag.noteSlice()[1],
    );
}

test "structural solver failure names the mismatching cited premise" {
    const mm0_src = acui_clash_mm0_prefix ++
        \\theorem bad_prem (x: wff):
        \\  $ x <-> x $ > $ (x ==> x) <-> (x ==> x) $;
    ;
    const proof_src =
        \\bad_prem
        \\--------
        \\l1: $ (x ==> x) <-> (x ==> x) $ by seq_congr [#1, #1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.UnifyMismatch,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnifyMismatch, diag.err);
    switch (diag.detail) {
        .inference_failure => |detail| {
            try std.testing.expectEqual(.structural_solver, detail.path);
        },
        else => return error.ExpectedInferenceFailureDetail,
    }
    try std.testing.expect(diag.noteSlice().len >= 3);
    try expectNoteText(
        "cited premise 1 does not match hypothesis 1 of the rule",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "no way of filling in the rule's variables makes them match",
        diag.noteSlice()[1],
    );
    try expectNoteText(
        "the cited premise proves: x <-> x",
        diag.noteSlice()[2],
    );
}

test "compiler reports conflicting dependency binders by name" {
    const mm0_src =
        \\provable sort wff;
        \\sort obj;
        \\term rel {x y: obj}: wff;
        \\axiom rel_ax {x y: obj}: $ rel x y $;
        \\theorem rel_bad {z: obj}: $ rel z z $;
    ;
    const proof_src =
        \\rel_bad
        \\-------
        \\l1: $ rel z z $ by rel_ax (x := $ z $, y := $ z $) []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.DepViolation,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DepViolation, diag.err);
    try std.testing.expectEqual(.generic, diag.kind);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.theorem_application,
        diag.phase.?,
    );
    try std.testing.expectEqualStrings(
        "binder assignments violate the rule's dependency constraints",
        mm0.compilerDiagnosticSummary(diag),
    );
    switch (diag.detail) {
        .dep_violation => |detail| {
            try std.testing.expectEqual(@as(usize, 0), detail.first_arg_idx);
            try std.testing.expectEqual(@as(usize, 1), detail.second_arg_idx);
            try std.testing.expectEqualStrings("x", detail.first_arg_name.?);
            try std.testing.expectEqualStrings("y", detail.second_arg_name.?);
            try std.testing.expectEqual(@as(u55, 1), detail.first_deps);
            try std.testing.expectEqual(@as(u55, 1), detail.second_deps);
            try std.testing.expect(detail.first_bound);
            try std.testing.expect(detail.second_bound);
            try std.testing.expect(detail.first_rule_bound);
            try std.testing.expect(detail.second_rule_bound);
            try std.testing.expectEqualStrings(
                "z",
                detail.first_binding_text.?,
            );
            try std.testing.expectEqualStrings(
                "z",
                detail.second_binding_text.?,
            );
        },
        else => return error.ExpectedDepViolationDetail,
    }
}

test "compiler explains one-sided dependency violations logically" {
    const mm0_src =
        \\provable sort wff;
        \\sort obj;
        \\term rel {x y: obj}: wff;
        \\axiom gen {x: obj} (p: wff): $ p $;
        \\theorem gen_bad {z: obj}: $ rel z z $;
    ;
    const proof_src =
        \\gen_bad
        \\-------
        \\l1: $ rel z z $ by gen (x := $ z $, p := $ rel z z $) []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.DepViolation,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DepViolation, diag.err);
    switch (diag.detail) {
        .dep_violation => |detail| {
            try std.testing.expectEqualStrings("x", detail.first_arg_name.?);
            try std.testing.expectEqualStrings("p", detail.second_arg_name.?);
            try std.testing.expect(detail.first_rule_bound);
            try std.testing.expect(!detail.second_rule_bound);
            try std.testing.expectEqualStrings(
                "z",
                detail.first_binding_text.?,
            );
            try std.testing.expectEqualStrings(
                "rel z z",
                detail.second_binding_text.?,
            );
        },
        else => return error.ExpectedDepViolationDetail,
    }
}

test "compiler reports checked-ir dep violations before emission" {
    const mm0_src = try readProofCase(
        std.testing.allocator,
        "fail_hidden_dummy_dep",
        "mm0",
    );
    defer std.testing.allocator.free(mm0_src);
    const proof_src = try readProofCase(
        std.testing.allocator,
        "fail_hidden_dummy_dep",
        "auf",
    );
    defer std.testing.allocator.free(proof_src);

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.DepViolation,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DepViolation, diag.err);
    try std.testing.expectEqual(.generic, diag.kind);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.theorem_application,
        diag.phase.?,
    );
    try std.testing.expectEqualStrings("nat_rec_dep_ty", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l7", diag.line_label.?);
    try std.testing.expectEqualStrings("sb_ty_congr", diag.rule_name.?);
    try std.testing.expectEqualStrings(
        "binder assignments violate the rule's dependency constraints",
        mm0.compilerDiagnosticSummary(diag),
    );
    switch (diag.detail) {
        .dep_violation => |detail| {
            try std.testing.expect(detail.first_arg_idx < detail.second_arg_idx);
            try std.testing.expect(detail.first_arg_name != null);
            try std.testing.expect(detail.second_arg_name != null);
            try std.testing.expect(detail.first_bound or detail.second_bound);
            try std.testing.expect(detail.first_deps != 0);
            try std.testing.expect(detail.second_deps != 0);
        },
        else => return error.ExpectedDepViolationDetail,
    }
}

test "compiler rejects def bodies that leave hidden binders free" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort obj;
        \\def bad {.x: obj}: obj = $ x $;
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        "",
    );
    try std.testing.expectError(
        error.DepViolation,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DepViolation, diag.err);
    try std.testing.expectEqual(.invalid_definition_body, diag.kind);
    try std.testing.expectEqualStrings(
        "definition body has free variables that the result type does not declare",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("bad", mm0_src[span.start..span.end]);
    switch (diag.detail) {
        .definition_body => |detail| {
            try std.testing.expectEqualStrings("obj", detail.declared_sort_name);
            try std.testing.expectEqualStrings("obj", detail.actual_sort_name);
            try std.testing.expectEqual(
                @as(usize, 1),
                detail.hidden_binder_count,
            );
            try std.testing.expect(detail.body_deps != 0);
        },
        else => return error.ExpectedDefinitionBodyDetail,
    }
    try std.testing.expectEqual(@as(usize, 2), diag.noteSlice().len);
    try expectNoteText(
        "definition bodies are checked before the def unify stream runs",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "every free variable of the body must be declared as a " ++
            "dependency of the result type",
        diag.noteSlice()[1],
    );
}

test "def result-type deps cover body free variables" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort tm;
        \\term sb {x: tm} (e: tm x) (a: tm): tm;
        \\def selfsub {x: tm} (e: tm x) (a: tm x): tm x = $ sb x e a $;
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        "",
    );
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
}

test "compiler rejects def bodies freed only by a term's result deps" {
    // `fresh x e` counts as mentioning `x` via fresh's result-type
    // dependency, so a bare `tm` result cannot cover the body.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort tm;
        \\term fresh {x: tm} (e: tm): tm x;
        \\def bad {x: tm} (e: tm): tm = $ fresh x e $;
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        "",
    );
    try std.testing.expectError(
        error.DepViolation,
        compiler.compileMmb(std.testing.allocator),
    );
}

test "parser rejects result-type deps naming a hidden binder" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort tm;
        \\term pair (a b: tm): tm;
        \\def bad {.y: tm} (a: tm): tm y = $ pair a a $;
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        "",
    );
    try std.testing.expectError(
        error.ResultDependencyOnDummy,
        compiler.compileMmb(std.testing.allocator),
    );
}

test "check rejects argument types depending on a hidden binder" {
    // Was raised only while emitting MMB, so `check` (the LSP and
    // `abc search`) accepted what `compile` rejected.
    const mm0_src =
        \\provable sort wff;
        \\sort set;
        \\term al {x: set} (a: wff x): wff;
        \\def foo (.y: set) (a: wff y): wff = $ al y a $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.ArgDependencyOnDummy, compiler.check());
}

test "exhausted @vars pool is reported, not a later tier's mismatch" {
    // Matching `l @ a` against `t_tapp` unfolds `Nat` and must name its
    // hidden `∀` dummy from the `ty` pool, but the theorem already binds
    // the pool's only token.  The session tier's failure used to be
    // swallowed as "no match", so the structural tier's generic unsolved
    // binder message was reported instead.
    const mm0_src =
        \\delimiter $ ( [ / $ $ / . : , ) ] @ $;
        \\strict provable sort jdg;
        \\sort ctx;
        \\--| @vars a
        \\sort ty;
        \\--| @vars x
        \\sort tm;
        \\term eq_ty (A B: ty): jdg;
        \\infixl eq_ty: $~$ prec 15;
        \\--| @relation ty eq_ty eq_ty_refl eq_ty_trans eq_ty_sym _
        \\axiom eq_ty_refl (A: ty): $ A ~ A $;
        \\axiom eq_ty_trans (A B C: ty): $ A ~ B $ > $ B ~ C $ > $ A ~ C $;
        \\axiom eq_ty_sym (A B: ty): $ A ~ B $ > $ B ~ A $;
        \\term has_ty (t: tm) (A: ty): jdg;
        \\infixl has_ty: $:$ prec 12;
        \\term nd (g: ctx) (J: jdg): jdg;
        \\infixl nd: $⊢$ prec 0;
        \\term join (g h: ctx): ctx;
        \\infixl join: $,$ prec 5;
        \\term hyp (J: jdg): ctx;
        \\coercion hyp: jdg > ctx;
        \\term arr (A B: ty): ty;
        \\infixr arr: $→$ prec 25;
        \\--| @congr
        \\axiom arr_congr (A1 A2 B1 B2: ty):
        \\  $ A1 ~ A2 $ > $ B1 ~ B2 $ > $ (A1 → B1) ~ (A2 → B2) $;
        \\term all {a: ty} (B: ty a): ty;
        \\notation all {a: ty} (B: ty a): ty = ($∀$:20) a ($.$:0) B;
        \\term tapp (f: tm) (A: ty): tm;
        \\infixl tapp: $@$ prec 70;
        \\term sb_ty {a: ty} (S: ty) (B: ty a): ty;
        \\notation sb_ty {a: ty} (S: ty) (B: ty a): ty =
        \\  ($[$:41) a ($/$:0) S ($]$:0) B;
        \\--| @rewrite
        \\axiom sb_ty_hit {a: ty} (S: ty): $ [a/S] a ~ S $;
        \\--| @rewrite
        \\axiom sb_ty_arr {a: ty} (S: ty) (A B: ty a):
        \\  $ [a/S] (A → B) ~ ([a/S] A → [a/S] B) $;
        \\axiom t_var (g: ctx) {x: tm} (A: ty): $ g , x : A ⊢ x : A $;
        \\axiom t_tapp {a: ty} (g: ctx a) (f: tm a) (B: ty a) (S: ty):
        \\  $ g ⊢ f : ∀ a. B $ > $ g ⊢ f @ S : [a/S] B $;
        \\def Nat {.a: ty}: ty = $ ∀ a. (a → a) → a → a $;
        \\theorem p (g: ctx) {a: ty} {l: tm}:
        \\  $ g , l : Nat ⊢ l @ a : (a → a) → a → a $;
    ;
    const proof_src =
        \\p
        \\--------
        \\l1: $ g , l : Nat ⊢ l : Nat $ by t_var
        \\l2: $ g , l : Nat ⊢ l @ a : (a → a) → a → a $ by t_tapp [l1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    if (compiler.compileMmb(std.testing.allocator)) |mmb| {
        std.testing.allocator.free(mmb);
        return error.ExpectedCompileFailure;
    } else |_| {}

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.HiddenWitnessNoAvailableVar, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticPhase.inference, diag.phase.?);
    try std.testing.expectEqualStrings("p", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l2", diag.line_label.?);
    try std.testing.expectEqualStrings("t_tapp", diag.rule_name.?);
    try std.testing.expectEqualStrings(
        "hidden def witness needed a fresh @vars token, but none was available",
        mm0.compilerDiagnosticSummary(diag),
    );
    switch (diag.detail) {
        .inference_failure => |detail| {
            try std.testing.expectEqual(.normalized_session_fallback, detail.path);
        },
        else => return error.ExpectedInferenceFailureDetail,
    }
}

const acui_hole_ctx_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\term iff (a b: wff): wff;
    \\infixr iff: $<->$ prec 20;
    \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (a: wff): $ a <-> a $;
    \\axiom iff_trans (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
    \\axiom iff_sym (a b: wff): $ a <-> b $ > $ b <-> a $;
    \\axiom iff_mp (a b: wff): $ a <-> b $ > $ a $ > $ b $;
    \\--| @hole _ctx
    \\sort ctx;
    \\term ctx_eq (g h: ctx): wff;
    \\term emp: ctx;
    \\--| @acui ctx_assoc ctx_comm emp ctx_idem
    \\term join (g h: ctx): ctx;
    \\infixl join: $,$ prec 5;
    \\term wk (g: ctx): ctx;
    \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
    \\axiom ctx_refl (g: ctx): $ ctx_eq g g $;
    \\axiom ctx_trans (g h i: ctx):
    \\  $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
    \\axiom ctx_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
    \\axiom ctx_assoc (g h i: ctx): $ ctx_eq ((g , h) , i) (g , (h , i)) $;
    \\axiom ctx_comm (g h: ctx): $ ctx_eq (g , h) (h , g) $;
    \\axiom ctx_idem (g: ctx): $ ctx_eq (g , g) g $;
    \\axiom ctx_unit (g: ctx): $ ctx_eq (emp , g) g $;
    \\--| @congr
    \\axiom join_congr (g1 g2 h1 h2: ctx):
    \\  $ ctx_eq g1 g2 $ > $ ctx_eq h1 h2 $ > $ ctx_eq (g1 , h1) (g2 , h2) $;
    \\--| @congr
    \\axiom wk_congr (g h: ctx): $ ctx_eq g h $ > $ ctx_eq (wk g) (wk h) $;
    \\term A: ctx;
    \\term B: ctx;
    \\term C: ctx;
    \\term ok (g: ctx): wff;
    \\term ok2 (g h: ctx): wff;
    \\--| @congr
    \\axiom ok2_congr (g h i j: ctx):
    \\  $ ctx_eq g h $ > $ ctx_eq i j $ > $ ok2 g i <-> ok2 h j $;
    \\axiom ok_ab: $ ok (A , B) $;
    \\axiom ok_abc: $ ok ((A , B) , C) $;
    \\axiom ok_abwc: $ ok ((A , B) , wk C) $;
    \\axiom dup (g: ctx): $ ok g $ > $ ok2 g g $;
    \\theorem t: $ ok2 (A , B) (A , B) $;
;

/// Compile `line` as the one proof line of `t` and expect `err` with `note`
/// on the hole at `token_offset` in `line`.
fn expectAcuiHoleNote(
    line: []const u8,
    err: anyerror,
    note: []const u8,
    token_offset: usize,
) !void {
    const header = "t\n---\n";
    const proof_src = try std.mem.concat(std.testing.allocator, u8, &.{
        header, line, "\n",
    });
    defer std.testing.allocator.free(proof_src);

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        acui_hole_ctx_mm0,
        proof_src,
    );
    try std.testing.expectError(err, compiler.compileMmb(std.testing.allocator));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    for (diag.noteSlice()) |found| {
        const text = try helpers.renderedNoteText(found);
        defer std.testing.allocator.free(text);
        if (!std.mem.eql(u8, text, note)) continue;
        const span = found.span orelse return error.ExpectedDiagnosticSpan;
        try std.testing.expectEqual(header.len + token_offset, span.start);
        try std.testing.expectEqualStrings(
            "_ctx",
            proof_src[span.start..span.end],
        );
        return;
    }
    return error.MissingExpectedNote;
}

test "two holes in one reordered ACUI context say why they were not filled" {
    const line = "l1: $ ok2 (A , B) (B , _ctx , _ctx) $ by dup [ok_ab []]";
    try expectAcuiHoleNote(
        line,
        error.HoleConclusionMismatch,
        "this 'join' combination has more than one hole standing for " ++
            "whole members; they could share out the members left over " ++
            "in any way",
        std.mem.lastIndexOf(u8, line, "_ctx").?,
    );
}

test "a wrong positional fill of two holes in one ACUI context says why" {
    const line = "l1: $ ok2 _ctx ((_ctx , _ctx) , A) $ by dup [ok_abc []]";
    try expectAcuiHoleNote(
        line,
        error.ConclusionMismatch,
        "this 'join' combination has more than one hole standing for " ++
            "whole members; they could share out the members left over " ++
            "in any way",
        std.mem.indexOf(u8, line, ", _ctx)").? + 2,
    );
}

const undetermined_names_mm0 =
    \\delimiter $ ( ) $;
    \\--| @hole _wff
    \\--| @unknown ?
    \\provable sort wff;
    \\term imp (a b: wff): wff;
    \\infixr imp: $->$ prec 25;
    \\term p: wff;
    \\term q: wff;
    \\axiom ax1 (a b: wff): $ a -> b -> a $;
    \\theorem t: $ p -> q -> p $;
;

test "a failing line notes the names the proof does not determine yet" {
    const proof_src =
        \\t
        \\---
        \\
        \\l1: $ ?x -> ?y -> ?x $ by ax1 []
        \\l2: $ p -> q -> p $ by ax1 []
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, undetermined_names_mm0, proof_src);
    try std.testing.expect(std.meta.isError(compiler.check()));
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try expectHasNote(diag, "the proof does not determine ?x, ?y yet; this line may check once it does");
}

test "a failing line names the line by which the lines clash and the terms" {
    const proof_src =
        \\t
        \\---
        \\
        \\l1: $ ?x -> q -> ?x $ by ax1 []
        \\l2: $ ?x -> q -> p $ by ax1 []
        \\l3: $ ?x -> q -> q $ by ax1 []
        \\l4: $ p -> q -> p $ by ax1 []
    ;
    // l1 and l2 agree on `?x := p` and are checked with it; l3 is where
    // the values disagree.
    var compiler = Compiler.initWithProof(std.testing.allocator, undetermined_names_mm0, proof_src);
    try std.testing.expect(std.meta.isError(compiler.check()));
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqualStrings("l3", diag.line_label.?);
    try expectHasNote(diag, "the proof does not solve ?x: the lines up to l3 give the named unknowns values that disagree (q cannot equal p)");
}

test "a clash between no two terms names only the line" {
    // `?x` would have to contain itself.
    const proof_src =
        \\t
        \\---
        \\
        \\l1: $ (?x -> p) -> q -> ?x $ by ax1 []
        \\l2: $ p -> q -> p $ by ax1 []
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, undetermined_names_mm0, proof_src);
    try std.testing.expect(std.meta.isError(compiler.check()));
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try expectHasNote(diag, "the proof does not solve ?x: the lines up to l1 give the named unknowns values that disagree");
}

test "a name a term binds cannot stand for a regular variable" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\provable sort wff;
        \\--| @unknown ?
        \\sort set;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term all {x: set} (p: wff x): wff;
        \\prefix all: $A.$ prec 41;
        \\term P (a: set): wff;
        \\axiom id (a: wff): $ a -> a $;
        \\axiom k (a b: wff): $ a $ > $ b $ > $ a $;
        \\theorem t (b: set): $ P b -> P b $;
    ;
    // `P b -> P ?x` makes `?x` the theorem's `b`, which `A. ?x` cannot
    // bind: before that line, on it, after it, and in a binding.
    const cases = [_]struct { proof: []const u8, line: []const u8, clash: []const u8 }{
        .{ .line = "l1", .clash = "l2", .proof =
        \\t
        \\---
        \\
        \\l1: $ (A. ?x (P ?x)) -> A. ?x (P ?x) $ by id
        \\l2: $ P b -> P ?x $ by id
        \\l3: $ P b -> P b $ by k [l2, l1]
        },
        .{ .line = "l1", .clash = "l1", .proof =
        \\t
        \\---
        \\
        \\l1: $ (A. ?x (P b)) -> A. ?x (P ?x) $ by id
        \\l2: $ P b -> P b $ by id
        \\l3: $ P b -> P b $ by k [l2, l1]
        },
        .{ .line = "l2", .clash = "l2", .proof =
        \\t
        \\---
        \\
        \\l1: $ P b -> P ?x $ by id
        \\l2: $ (A. ?x (P ?x)) -> A. ?x (P ?x) $ by id
        \\l3: $ P b -> P b $ by k [l1, l2]
        },
        .{ .line = "l2", .clash = "l2", .proof =
        \\t
        \\---
        \\
        \\l1: $ P b -> P ?x $ by id
        \\l2: $ _wff -> _wff $ by id (a := $ A. ?x (P ?x) $)
        \\l3: $ P b -> P b $ by k [l1, l2]
        },
    };
    for (cases) |case| {
        var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, case.proof);
        try std.testing.expectError(error.MissingBinderAssignment, compiler.check());
        const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
        try std.testing.expectEqualStrings(case.line, diag.line_label.?);
        var buffer: [160]u8 = undefined;
        try expectHasNote(diag, try std.fmt.bufPrint(
            &buffer,
            "the proof does not solve ?x: the lines up to {s} give the named unknowns values that disagree (?x cannot equal b)",
            .{case.clash},
        ));
    }
}

test "a substitution no rewrite can take to the other side's head is a clash" {
    // l1 is `sb x ?t (A. y P x)`, which only `sb_all` could take to l2's
    // `A.`, with `?t` avoiding `y`; but then l2's `sb y ?s (P ?t)` is
    // `P ?t`, not `Q u`. No rule can, so no value of `?a` checks, and the
    // note names the equation no rule could take.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\--| @unknown ?
        \\provable sort wff;
        \\sort obj;
        \\term iff (a b: wff): wff;
        \\infixr iff: $<->$ prec 20;
        \\term all {x: obj} (p: wff x): wff;
        \\prefix all: $A.$ prec 41;
        \\term sb {x: obj} (t: obj x) (p: wff x): wff;
        \\term P (a: obj): wff;
        \\prefix P: $P$ prec 50;
        \\term Q (a: obj): wff;
        \\prefix Q: $Q$ prec 50;
        \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
        \\axiom iff_refl (a: wff): $ a <-> a $;
        \\axiom iff_trans (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
        \\axiom iff_sym (a b: wff): $ a <-> b $ > $ b <-> a $;
        \\axiom iff_mp (a b: wff): $ a <-> b $ > $ a $ > $ b $;
        \\--| @congr
        \\axiom all_congr {x: obj} (p q: wff x): $ p <-> q $ > $ A. x p <-> A. x q $;
        \\--| @rewrite
        \\axiom sb_P {x: obj} (t: obj x): $ sb x t (P x) <-> P t $;
        \\--| @rewrite
        \\axiom sb_all {x y: obj} (t: obj x) (p: wff x y):
        \\  $ sb x t (A. y p) <-> A. y (sb x t p) $;
        \\--| @rewrite
        \\axiom sb_irrel {x: obj} (t: obj x) (p: wff): $ sb x t p <-> p $;
        \\axiom all_elim {x: obj} (t: obj) (p: wff x): $ A. x p $ > $ sb x t p $;
        \\theorem t (u: obj) {x y: obj}: $ A. x A. y (P x) $ > $ Q u $;
    ;
    const proof_src =
        \\t
        \\---
        \\
        \\l1: $ ?a $ by all_elim [#1]
        \\l2: $ Q u $ by all_elim [l1]
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof_src);
    try std.testing.expect(std.meta.isError(compiler.check()));
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try expectHasNote(diag, "the proof does not solve ?a: the lines up to l2 give the named unknowns values that disagree (sb x _ (A. y P x) cannot equal A. _ _wff)");
}

test "a malformed reference gets no undetermined-names note" {
    const proof_src =
        \\t
        \\---
        \\
        \\l1: $ ?x -> ?y -> ?x $ by ax1 [l0]
        \\l2: $ p -> q -> p $ by ax1 []
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, undetermined_names_mm0, proof_src);
    try std.testing.expect(std.meta.isError(compiler.check()));
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.RefCountMismatch, diag.err);
    try std.testing.expectError(
        error.MissingExpectedNote,
        expectHasNote(diag, "the proof does not determine ?x, ?y yet; this line may check once it does"),
    );
}
