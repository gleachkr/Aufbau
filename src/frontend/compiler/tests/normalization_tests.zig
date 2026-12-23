const helpers = @import("./helpers.zig");
const std = helpers.std;
const mm0 = helpers.mm0;
const Compiler = helpers.Compiler;
const FrontendEnv = helpers.FrontendEnv;
const FrontendExpr = helpers.FrontendExpr;
const Expr = helpers.Expr;
const CompilerInference = helpers.CompilerInference;
const MM0Parser = helpers.MM0Parser;
const ProofScript = helpers.ProofScript;
const expectNoteText = helpers.expectNoteText;

test "compiler rejects @congr binders declared old-old-new-new" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\term pair (a b: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff):
        \\  $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\--| @congr
        \\axiom pair_congr (a b c d: wff):
        \\  $ bi a c $ > $ bi b d $ >
        \\  $ bi (pair a b) (pair c d) $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(
        error.CongruenceBinderOrderMismatch,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.CongruenceBinderOrderMismatch, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("pair_congr", diag.name.?);
    try std.testing.expectEqualStrings(
        "@congr binders must be ordered old₀ new₀ old₁ new₁ ...",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@congr", mm0_src[span.start..span.end]);
}

test "compiler rejects @congr regular args reused on both sides" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\term box (a: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff):
        \\  $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\--| @congr
        \\axiom box_congr (a: wff): $ bi (box a) (box a) $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(
        error.CongruenceBinderOrderMismatch,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.CongruenceBinderOrderMismatch, diag.err);
    try std.testing.expectEqualStrings("box_congr", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@congr", mm0_src[span.start..span.end]);
}

test "compiler rejects @congr with wrong outer relation" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\term other (a b: wff): wff;
        \\term box (a: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff):
        \\  $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\--| Lifts an equivalence through `box`.
        \\--| @congr
        \\axiom box_congr (a b: wff):
        \\  $ bi a b $ > $ other (box a) (box b) $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(
        error.InvalidCongruenceAnnotation,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.InvalidCongruenceAnnotation, diag.err);
    try std.testing.expectEqualStrings("box_congr", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@congr", mm0_src[span.start..span.end]);
}

test "compiler rejects @congr binders missing head-term dependencies" {
    // `all`'s child position permits x, so lifts substitute x-containing
    // children; a congr rule whose old/new binders don't declare the x
    // dependency would make every such lift violate disjointness.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort var;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\term all {x: var} (p: wff x): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff):
        \\  $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\--| @congr
        \\axiom all_congr {x: var} (p q: wff):
        \\  $ bi p q $ > $ bi (all x p) (all x q) $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(
        error.CongruenceBinderMissingDeps,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.CongruenceBinderMissingDeps, diag.err);
    try std.testing.expectEqualStrings("all_congr", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@congr", mm0_src[span.start..span.end]);
}

test "compiler accepts @congr binders with full head-term dependencies" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort var;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\term all {x: var} (p: wff x): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff):
        \\  $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\--| @congr
        \\axiom all_congr {x: var} (p q: wff x):
        \\  $ bi p q $ > $ bi (all x p) (all x q) $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();
}

test "compiler rejects @relation bundle rule with a bound binder" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort var;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\term neg (a: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff):
        \\  $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym {x: var} (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\--| @conversion ltr
        \\axiom neg_invol (a: wff): $ bi (neg (neg a)) a $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.RelationSymmShape, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.RelationSymmShape, diag.err);
    try std.testing.expectEqualStrings("bisym", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("bisym", mm0_src[span.start..span.end]);
}

/// Compile `mm0_src` and expect it rejected with `err`, reported on the
/// statement `name` at the source text `span_text`.
fn expectShapeError(
    mm0_src: []const u8,
    err: anyerror,
    name: []const u8,
    span_text: []const u8,
) !void {
    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(err, compiler.check());
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(err, diag.err);
    try std.testing.expectEqualStrings(name, diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(span_text, mm0_src[span.start..span.end]);
}

const relation_prelude =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\term bi (a b: wff): wff;
    \\term imp (a b: wff): wff;
    \\term neg (a: wff): wff;
    \\
;

const relation_members =
    \\--| @relation wff bi biid bitr bisym mpbi
    \\axiom biid (a: wff): $ bi a a $;
    \\axiom bitr (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
    \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
    \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
    \\
;

test "compiler checks @relation members against the shapes proofs cite" {
    // A member declared after the annotation is checked at its declaration.
    try expectShapeError(relation_prelude ++
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff): $ bi a a $ > $ bi b c $ > $ bi a c $;
    , error.RelationTransShape, "bitr", "bitr");
    try expectShapeError(relation_prelude ++
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ a $;
    , error.RelationTransportShape, "mpbi", "mpbi");
    // One rule named for two roles is checked against both.
    try expectShapeError(relation_prelude ++
        \\--| @relation wff bi bitr bitr bisym mpbi
        \\axiom bitr (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
    , error.RelationReflShape, "bitr", "@relation wff bi bitr bitr bisym mpbi");
    // A member declared before the annotation is checked by the annotation.
    try expectShapeError(relation_prelude ++
        \\axiom bisym (a b: wff): $ bi a b $ > $ imp b a $;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
    , error.RelationSymmShape, "biid", "@relation wff bi biid bitr bisym mpbi");
    // Rules checked against the first relation would be cited under a
    // second one.
    try expectShapeError(relation_prelude ++ relation_members ++
        \\--| @relation wff imp impid imptr impsym mpimp
        \\axiom impid (a: wff): $ imp a a $;
    , error.DuplicateRelationForSort, "impid", "@relation wff imp impid imptr impsym mpimp");

    var compiler = Compiler.init(
        std.testing.allocator,
        relation_prelude ++ relation_members,
    );
    try compiler.check();
}

const framed_prelude =
    \\delimiter $ ( ) $;
    \\sort obj;
    \\sort fml;
    \\sort hyps;
    \\provable sort seq;
    \\term eq (a b: obj): fml;
    \\term iff (p q: fml): fml;
    \\term mem (a b: obj): fml;
    \\term al {x: obj} (p: fml x): fml;
    \\term same (p q: fml): seq;
    \\term entails (G: hyps) (p: fml): seq;
    \\
;

const framed_members =
    \\--| @relation obj eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (G: hyps) (a: obj): $ entails G (eq a a) $;
    \\axiom eq_sym (G: hyps) (a b: obj): $ entails G (eq a b) $ > $ entails G (eq b a) $;
    \\axiom eq_trans (a b c: obj) (G: hyps):
    \\  $ entails G (eq a b) $ > $ entails G (eq b c) $ > $ entails G (eq a c) $;
    \\--| @relation fml iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (G: hyps) (p: fml): $ entails G (iff p p) $;
    \\axiom iff_sym (G: hyps) (p q: fml): $ entails G (iff p q) $ > $ entails G (iff q p) $;
    \\axiom iff_trans (G: hyps) (p q r: fml):
    \\  $ entails G (iff p q) $ > $ entails G (iff q r) $ > $ entails G (iff p r) $;
    \\axiom iff_mp (G: hyps) (p q: fml):
    \\  $ entails G (iff p q) $ > $ entails G p $ > $ entails G q $;
    \\
;

test "compiler accepts @relation laws stated in a frame" {
    // A sort may hold one relation per frame: `same` bare and `iff`
    // inside `entails G _`, both on `fml`.
    var compiler = Compiler.init(
        std.testing.allocator,
        framed_prelude ++ framed_members ++
            \\--| @relation fml same same_refl same_trans same_sym _
            \\axiom same_refl (p: fml): $ same p p $;
            \\axiom same_trans (p q r: fml): $ same p q $ > $ same q r $ > $ same p r $;
            \\axiom same_sym (p q: fml): $ same p q $ > $ same q p $;
            \\--| @congr
            \\axiom mem_congr (G: hyps) (a a2 b b2: obj):
            \\  $ entails G (eq a a2) $ > $ entails G (eq b b2) $ >
            \\  $ entails G (iff (mem a b) (mem a2 b2)) $;
            \\--| @congr
            \\axiom al_congr (G: hyps) {x: obj} (p q: fml x):
            \\  $ entails G (iff p q) $ > $ entails G (iff (al x p) (al x q)) $;
            \\
        ,
    );
    try compiler.check();
}

test "compiler checks framed @relation laws and @congr rules" {
    // Every statement of a law stands at the same parameter.
    try expectShapeError(framed_prelude ++
        \\--| @relation obj eq eq_refl eq_trans eq_sym _
        \\axiom eq_refl (G: hyps) (a: obj): $ entails G (eq a a) $;
        \\axiom eq_sym (G H: hyps) (a b: obj): $ entails G (eq a b) $ > $ entails H (eq b a) $;
    , error.RelationSymmShape, "eq_sym", "eq_sym");
    // A law in another frame than the first one declared.
    try expectShapeError(framed_prelude ++
        \\--| @relation fml iff iff_refl iff_trans iff_sym _
        \\axiom iff_refl (G: hyps) (p: fml): $ entails G (iff p p) $;
        \\axiom iff_sym (p q: fml): $ same p q $ > $ same q p $;
    , error.RelationSymmShape, "iff_sym", "iff_sym");
    // `entails G _` holds a `fml`, so `eq` on `obj` has no transport.
    try expectShapeError(framed_prelude ++
        \\--| @relation obj eq eq_refl eq_trans eq_sym eq_mp
        \\axiom eq_refl (G: hyps) (a: obj): $ entails G (eq a a) $;
        \\axiom eq_mp (G: hyps) (a b: obj) (p: fml):
        \\  $ entails G (eq a b) $ > $ entails G p $ > $ entails G p $;
    , error.RelationTransportShape, "eq_mp", "eq_mp");
    // The relation term must occur once in the law that fixes the frame.
    try expectShapeError(framed_prelude ++
        \\--| @relation fml iff iff_refl iff_trans iff_sym _
        \\axiom iff_refl (G: hyps) (p: fml): $ entails G (iff (iff p p) (iff p p)) $;
    , error.RelationReflShape, "iff_refl", "@relation fml iff iff_refl iff_trans iff_sym _");
    // One relation per sort and frame.
    try expectShapeError(framed_prelude ++ framed_members ++
        \\term iff2 (p q: fml): fml;
        \\--| @relation fml iff2 iff2_refl iff2_trans iff2_sym _
        \\axiom iff2_refl (G: hyps) (p: fml): $ entails G (iff2 p p) $;
    , error.DuplicateRelationForSort, "iff2_refl", "@relation fml iff2 iff2_refl iff2_trans iff2_sym _");
    // A congruence premise at another parameter.
    try expectShapeError(framed_prelude ++ framed_members ++
        \\--| @congr
        \\axiom mem_congr (G H: hyps) (a a2 b b2: obj):
        \\  $ entails G (eq a a2) $ > $ entails H (eq b b2) $ >
        \\  $ entails G (iff (mem a b) (mem a2 b2)) $;
    , error.InvalidCongruenceAnnotation, "mem_congr", "@congr");
    // A congruence premise by the wrong relation for its argument.
    try expectShapeError(framed_prelude ++ framed_members ++
        \\--| @congr
        \\axiom al_congr (G: hyps) {x: obj} (p q: fml x):
        \\  $ entails G (eq x x) $ > $ entails G (iff (al x p) (al x q)) $;
    , error.CongruenceBinderOrderMismatch, "al_congr", "@congr");
}

test "compiler rejects @rewrite rules that are not bare relation steps" {
    try expectShapeError(relation_prelude ++ relation_members ++
        \\--| @rewrite
        \\axiom neg_neg (a: wff): $ imp (neg (neg a)) a $;
    , error.RewriteConclusionNotRelation, "neg_neg", "@rewrite");
    try expectShapeError(relation_prelude ++ relation_members ++
        \\--| @rewrite
        \\axiom neg_bi (a b: wff): $ a $ > $ bi (neg a) b $;
    , error.RewriteRuleHasHypotheses, "neg_bi", "@rewrite");
    try expectShapeError(relation_prelude ++ relation_members ++
        \\--| @rewrite
        \\axiom bi_neg_neg (a: wff): $ bi a (neg (neg a)) $;
    , error.RewriteBareLhs, "bi_neg_neg", "@rewrite");
}

test "compiler rejects @alpha rules that are not relation steps" {
    // Freshening cites the rule as a step of the operand sort's relation.
    try expectShapeError(relation_prelude ++ relation_members ++
        \\sort obj;
        \\term al {x: obj} (p: wff x): wff;
        \\--| @alpha x y
        \\axiom al_alpha {x y: obj} (p: wff x): $ imp (al x p) (al y p) $;
    , error.AlphaConclusionMustBeBinaryRelation, "al_alpha", "@alpha x y");
}

const acui_prelude =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort ctx;
    \\term ceq (g h: ctx): wff;
    \\term emp: ctx;
    \\term top: wff;
    \\term hyp (a: wff): ctx;
    \\--| @relation ctx ceq crefl ctrans csym _
    \\axiom crefl (g: ctx): $ ceq g g $;
    \\axiom ctrans (g h i: ctx): $ ceq g h $ > $ ceq h i $ > $ ceq g i $;
    \\axiom csym (g h: ctx): $ ceq g h $ > $ ceq h g $;
    \\
;

const acui_assoc =
    \\axiom cassoc (g h i: ctx):
    \\  $ ceq (join (join g h) i) (join g (join h i)) $;
    \\
;

const acui_comm =
    \\axiom ccomm (g h: ctx): $ ceq (join g h) (join h g) $;
    \\
;

test "compiler checks @acui combiners, units, and laws" {
    // A unary combiner used to recurse without end in the ACUI matcher.
    try expectShapeError(acui_prelude ++
        \\--| @acui cassoc ccomm emp
        \\term join (g: ctx): ctx;
    , error.AcuiCombinerShape, "join", "@acui cassoc ccomm emp");
    try expectShapeError(acui_prelude ++
        \\--| @acui cassoc ccomm top
        \\term join (g h: ctx): ctx;
    , error.AcuiUnitShape, "join", "@acui cassoc ccomm top");
    try expectShapeError(acui_prelude ++
        \\--| @acui cassoc ccomm emp
        \\term join (g h: ctx): ctx;
        \\axiom cassoc (g h i: ctx):
        \\  $ ceq (join g (join h i)) (join (join g h) i) $;
    , error.AcuiAssocShape, "cassoc", "cassoc");
    try expectShapeError(acui_prelude ++
        \\--| @acui cassoc ccomm emp
        \\term join (g h: ctx): ctx;
    ++ acui_assoc ++
        \\axiom ccomm (g h: ctx): $ ceq (join g h) (join g h) $;
    , error.AcuiCommShape, "ccomm", "ccomm");
    try expectShapeError(acui_prelude ++
        \\--| @acui cassoc ccomm emp cidem
        \\term join (g h: ctx): ctx;
    ++ acui_assoc ++ acui_comm ++
        \\axiom cidem (g: ctx): $ ceq (join g g) emp $;
    , error.AcuiIdemShape, "cidem", "cidem");
    // A second unit law for one side is reported where it is declared,
    // whichever orientation either one has.
    try expectShapeError(acui_prelude ++
        \\--| @acui cassoc _ emp
        \\term join (g h: ctx): ctx;
    ++ acui_assoc ++
        \\axiom cunit (g: ctx): $ ceq (join emp g) g $;
        \\axiom cunit2 (g: ctx): $ ceq g (join emp g) $;
    , error.AmbiguousStructuralUnitRule, "cunit2", "cunit2");
    // Without a relation the laws wait for one: emission cannot use the
    // combiner before then.
    try expectShapeError(
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort ctx;
        \\term ceq (g h: ctx): wff;
        \\term emp: ctx;
        \\--| @acui cassoc _ emp
        \\term join (g h: ctx): ctx;
        \\axiom cassoc (g h i: ctx): $ ceq (join g h) (join h g) $;
        \\--| @relation ctx ceq crefl ctrans csym _
        \\axiom crefl (g: ctx): $ ceq g g $;
    , error.AcuiAssocShape, "crefl", "@relation ctx ceq crefl ctrans csym _");
    // A law no statement declares is reported at the annotation naming it,
    // once every statement is in (a law may follow its annotation).
    try expectShapeError(acui_prelude ++
        \\--| @acui cassoc ccomm emp
        \\term join (g h: ctx): ctx;
    ++ acui_assoc, error.UndeclaredAnnotationLaw, "ccomm", "@acui cassoc ccomm emp");
    try expectShapeError(
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort ctx;
        \\term ceq (g h: ctx): wff;
        \\--| @relation ctx ceq crefl ctrans csym _
        \\axiom crefl (g: ctx): $ ceq g g $;
        \\axiom ctrans (g h i: ctx): $ ceq g h $ > $ ceq h i $ > $ ceq g i $;
    , error.UndeclaredAnnotationLaw, "csym", "@relation ctx ceq crefl ctrans csym _");

    var compiler = Compiler.init(std.testing.allocator, acui_prelude ++
        \\--| @acui cassoc ccomm emp cidem
        \\term join (g h: ctx): ctx;
    ++ acui_assoc ++ acui_comm ++
        \\axiom cidem (g: ctx): $ ceq (join g g) g $;
    );
    try compiler.check();
}

test "compiler normalizes conclusions with automatic normalization" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term bi (a b: wff): wff; infixr bi: $<->$ prec 20;
        \\term sb (a b: wff): wff;
        \\term pair (a b: wff): wff;
        \\term P: wff;
        \\term Q: wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ a <-> a $;
        \\axiom bitr (a b c: wff):
        \\  $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
        \\axiom bisym (a b: wff): $ a <-> b $ > $ b <-> a $;
        \\axiom mpbi (a b: wff): $ a <-> b $ > $ a $ > $ b $;
        \\--| @rewrite
        \\axiom sb_P (a: wff): $ sb a P <-> a $;
        \\--| @congr
        \\axiom pair_congr (a b c d: wff):
        \\  $ a <-> b $ > $ c <-> d $ >
        \\  $ pair a c <-> pair b d $;
        \\axiom all_elim (b: wff): $ pair (sb P P) b $;
        \\theorem test_normalize: $ pair P Q $;
    ;
    const proof_src =
        \\test_normalize
        \\--------------
        \\l1: $ pair P Q $ by all_elim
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

test "compiler reports normalized comparison snapshots on mismatch" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term im (a b: wff): wff; infixr im: $->$ prec 25;
        \\term bi (a b: wff): wff; infixr bi: $<->$ prec 20;
        \\term sb (a b: wff): wff;
        \\term P: wff;
        \\term Q: wff;
        \\term R: wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ a <-> a $;
        \\axiom bitr (a b c: wff):
        \\  $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
        \\axiom bisym (a b: wff): $ a <-> b $ > $ b <-> a $;
        \\axiom mpbi (a b: wff): $ a <-> b $ > $ a $ > $ b $;
        \\--| @rewrite
        \\axiom sb_im (a b c: wff):
        \\  $ sb a (b -> c) <-> (sb a b -> sb a c) $;
        \\--| @rewrite
        \\axiom sb_P (a: wff): $ sb a P <-> a $;
        \\--| @congr
        \\axiom im_congr (a b c d: wff):
        \\  $ a <-> b $ > $ c <-> d $ > $ (a -> c) <-> (b -> d) $;
        \\axiom all_elim (a b: wff): $ sb a b $;
        \\theorem test_normalize_bad: $ R -> R $;
    ;
    const proof_src =
        \\test_normalize_bad
        \\------------------
        \\l1: $ R -> R $ by all_elim (a := $ Q $, b := $ P -> P $)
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
    try std.testing.expectEqual(.conclusion_mismatch, diag.kind);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.theorem_application,
        diag.phase.?,
    );
    try std.testing.expectEqual(@as(usize, 5), diag.noteSlice().len);
    try expectNoteText(
        "expected: sb Q (P -> P)",
        diag.noteSlice()[0],
    );
    try expectNoteText(
        "actual: R -> R",
        diag.noteSlice()[1],
    );
    try expectNoteText(
        "attempted normalized comparison",
        diag.noteSlice()[2],
    );
    try expectNoteText(
        "normalized expected: Q -> Q",
        diag.noteSlice()[3],
    );
    try expectNoteText(
        "normalized actual: R -> R",
        diag.noteSlice()[4],
    );
}

test "compiler reports missing congruence rules for normalization" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term im (a b: wff): wff; infixr im: $->$ prec 25;
        \\term bi (a b: wff): wff; infixr bi: $<->$ prec 20;
        \\term P: wff;
        \\term Q: wff;
        \\term sb (a b: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ a <-> a $;
        \\axiom bitr (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
        \\axiom bisym (a b: wff): $ a <-> b $ > $ b <-> a $;
        \\axiom mpbi (a b: wff): $ a <-> b $ > $ a $ > $ b $;
        \\--| @rewrite
        \\axiom sb_im (a b c: wff): $ sb a (b -> c) <-> (sb a b -> sb a c) $;
        \\--| @rewrite
        \\axiom sb_P (a: wff): $ sb a P <-> a $;
        \\axiom im_congr (a b c d: wff):
        \\  $ a <-> b $ > $ c <-> d $ > $ (a -> c) <-> (b -> d) $;
        \\axiom all_elim (a b: wff): $ sb a b $;
        \\theorem test_normalize: $ Q -> Q $;
    ;
    const proof_src =
        \\test_normalize
        \\--------------
        \\l1: $ Q -> Q $ by all_elim (a := $ Q $, b := $ P -> P $)
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.MissingCongruenceRule,
        compiler.compileMmb(std.testing.allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.MissingCongruenceRule, diag.err);
    try std.testing.expectEqual(.generic, diag.kind);
    try std.testing.expectEqualStrings(
        "test_normalize",
        diag.theorem_name.?,
    );
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("all_elim", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "$ Q -> Q $",
        proof_src[span.start..span.end],
    );
    switch (diag.detail) {
        .missing_congruence_rule => |detail| {
            try std.testing.expectEqual(.missing_rule, detail.reason);
            try std.testing.expectEqualStrings("im", detail.term_name.?);
            try std.testing.expectEqualStrings("wff", detail.sort_name.?);
            try std.testing.expect(detail.arg_index == null);
        },
        else => return error.ExpectedMissingCongruenceDetail,
    }
}

test "transparent def comparison does not leak temp binders" {
    const mm0_src =
        \\strict provable sort wff;
        \\delimiter $ ( @ [ / $ $ . : ; ) ] $;
        \\term im: wff > wff > wff;
        \\infixr im: $⊢$ prec 0;
        \\strict sort type;
        \\term bool: type;
        \\notation bool: type = ($𝔹$:max);
        \\term obj: type;
        \\notation obj: type = ($𝕆$:max);
        \\sort term;
        \\term app: term > term > term;
        \\infixl app: $·$ prec 1000;
        \\term eq: type > term;
        \\def eqc (A: type) (t u: term): term = $ eq A · t · u $;
        \\notation eqc (A: type) (t u: term): term =
        \\  ($≃[$:50) A ($]$:0) t ($=$:50) u;
        \\notation eqc (A: type) (t u: term): term =
        \\  ($=[$:50) A ($]$:0) t ($=$:50) u;
        \\term thm: term > wff;
        \\coercion thm: term > wff;
        \\def bic (p q: term): term = $ ≃[𝔹] p = q $;
        \\infixr bic: $⇔$ prec 20;
        \\axiom sym (G: wff) (A: type) (a b: term):
        \\  $ G ⊢ ≃[A] a = b $ > $ G ⊢ ≃[A] b = a $;
        \\axiom eqmp (G: wff) (P Q: term):
        \\  $ G ⊢ P ⇔ Q $ > $ G ⊢ P $ > $ G ⊢ Q $;
        \\term T: term;
        \\theorem crash (G: wff) (s: term):
        \\  $ G ⊢ ≃[𝔹] T = =[𝕆] s = s $ >
        \\  $ G ⊢ =[𝕆] s = s $ >
        \\  $ G ⊢ T $;
    ;
    const proof_src =
        \\crash
        \\-----
        \\l1: $ G ⊢ ≃[𝔹] (=[𝕆] s = s) = T $ by sym [#1]
        \\l2: $ G ⊢ T $ by eqmp [l1, #2]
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

test "transparent transport verifies eqmp over bic symmetry" {
    const mm0_src =
        \\strict provable sort wff;
        \\delimiter $ ( @ [ / $ $ . : ; ) ] $;
        \\term im: wff > wff > wff;
        \\infixr im: $⊢$ prec 0;
        \\strict sort type;
        \\term bool: type;
        \\notation bool: type = ($𝔹$:max);
        \\sort term;
        \\term app: term > term > term;
        \\infixl app: $·$ prec 1000;
        \\term eq: type > term;
        \\def eqc (A: type) (t u: term): term = $ eq A · t · u $;
        \\notation eqc (A: type) (t u: term): term =
        \\  ($≃[$:50) A ($]$:0) t ($=$:50) u;
        \\term thm: term > wff;
        \\coercion thm: term > wff;
        \\def bic (p q: term): term = $ ≃[𝔹] p = q $;
        \\infixr bic: $⇔$ prec 20;
        \\axiom symt (G: wff) (A: type) (a b: term):
        \\  $ G ⊢ ≃[A] a = b $ > $ G ⊢ ≃[A] b = a $;
        \\axiom eqmp (G: wff) (P Q: term):
        \\  $ G ⊢ P ⇔ Q $ > $ G ⊢ P $ > $ G ⊢ Q $;
        \\theorem eqmpr (G: wff) (P Q: term):
        \\  $ G ⊢ Q ⇔ P $ > $ G ⊢ P $ > $ G ⊢ Q $;
    ;
    const proof_src =
        \\eqmpr
        \\-----
        \\l1: $ G ⊢ P ⇔ Q $ by symt [#1]
        \\l2: $ G ⊢ Q $ by eqmp [l1, #2]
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

test "transparent final line matching unfolds allc notation" {
    // The last proof line is raw `all A · (λ x: A. t)`, while the theorem
    // statement uses the surface `!x: A. t` notation.
    const mm0_src =
        \\strict provable sort wff;
        \\delimiter $ ( @ [ / ! $ $ . : ; ) ] $;
        \\term im: wff > wff > wff;
        \\infixr im: $⊢$ prec 0;
        \\term an: wff > wff > wff;
        \\infixl an: $∧$ prec 1;
        \\strict sort type;
        \\term bool: type;
        \\notation bool: type = ($𝔹$:max);
        \\sort term;
        \\term ty: term > type > wff;
        \\infixl ty: $:$ prec 2;
        \\term app: term > term > term;
        \\infixl app: $·$ prec 1000;
        \\term lam {x: term}: type > term x > term;
        \\notation lam {x: term} (A: type) (t: term x): term =
        \\  ($λ$:20) x ($:$:2) A ($.$:0) t;
        \\term all: type > term;
        \\def allc {x: term} (A: type) (t: term x): term =
        \\  $ all A · (λ x: A. t) $;
        \\notation allc {x: term} (A: type) (t: term x): term =
        \\  ($!$:20) x ($:$:2) A ($.$:0) t;
        \\axiom allc_raw (G: wff) (A: type) {x: term} (t: term x):
        \\  $ G ∧ x: A ⊢ t: 𝔹 $ >
        \\  $ G ⊢ all A · (λ x: A. t): 𝔹 $;
        \\theorem final_allc (G: wff) (A: type) {x: term} (t: term x):
        \\  $ G ∧ x: A ⊢ t: 𝔹 $ >
        \\  $ G ⊢ !x: A. t: 𝔹 $;
    ;
    const proof_src =
        \\final_allc
        \\----------
        \\l1: $ G ⊢ all A · (λ x: A. t): 𝔹 $ by allc_raw [#1]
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

test "transparent final line matching unfolds bic and allc under coercion" {
    const mm0_src =
        \\strict provable sort wff;
        \\delimiter $ ( @ [ / ! $ $ . : ; ) ] $;
        \\strict sort type;
        \\term bool: type;
        \\notation bool: type = ($𝔹$:max);
        \\sort term;
        \\term app: term > term > term;
        \\infixl app: $·$ prec 1000;
        \\term lam {x: term}: type > term x > term;
        \\notation lam {x: term} (A: type) (t: term x): term =
        \\  ($λ$:20) x ($:$:2) A ($.$:0) t;
        \\term eq: type > term;
        \\def eqc (A: type) (t u: term): term = $ eq A · t · u $;
        \\notation eqc (A: type) (t u: term): term =
        \\  ($≃[$:50) A ($]$:0) t ($=$:50) u;
        \\term thm: term > wff;
        \\coercion thm: term > wff;
        \\def bic (p q: term): term = $ ≃[𝔹] p = q $;
        \\infixr bic: $⇔$ prec 20;
        \\term all: type > term;
        \\def allc {x: term} (A: type) (t: term x): term =
        \\  $ all A · (λ x: A. t) $;
        \\notation allc {x: term} (A: type) (t: term x): term =
        \\  ($!$:20) x ($:$:2) A ($.$:0) t;
        \\axiom all_bic_raw (A: type) {x: term} (t u: term x):
        \\  $ ≃[𝔹] all A · (λ x: A. t) = all A · (λ x: A. u) $;
        \\theorem final_bic_allc (A: type) {x: term} (t u: term x):
        \\  $ (!x: A. t) ⇔ (!x: A. u) $;
    ;
    const proof_src =
        \\final_bic_allc
        \\--------------
        \\l1: $ ≃[𝔹] all A · (λ x: A. t) = all A · (λ x: A. u) $ by all_bic_raw []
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

test "transparent betacv matching handles quantified bic operands" {
    const mm0_src =
        \\strict provable sort wff;
        \\
        \\delimiter $ ( @ [ / ! $ $ . : ; ) ] $;
        \\
        \\term im: wff > wff > wff;
        \\infixr im: $⊢$ prec 0;
        \\
        \\term an: wff > wff > wff;
        \\infixl an: $∧$ prec 1;
        \\
        \\strict sort type;
        \\term bool: type;
        \\notation bool: type = ($𝔹$:max);
        \\
        \\sort term;
        \\term ty: term > type > wff;
        \\infixl ty: $:$ prec 2;
        \\term app: term > term > term;
        \\infixl app: $·$ prec 1000;
        \\term lam {x: term}: type > term x > term;
        \\notation lam {x: term} (A: type) (t: term x): term =
        \\  ($λ$:20) x ($:$:2) A ($.$:0) t;
        \\term eq: type > term;
        \\def eqc (A: type) (t u: term): term = $ eq A · t · u $;
        \\notation eqc (A: type) (t u: term): term =
        \\  ($≃[$:50) A ($]$:0) t ($=$:50) u;
        \\term thm: term > wff;
        \\coercion thm: term > wff;
        \\def bic (p q: term): term = $ ≃[𝔹] p = q $;
        \\infixr bic: $⇔$ prec 20;
        \\term imp: term;
        \\def impc (p q: term): term = $ imp · p · q $;
        \\infixr impc: $⇒$ prec 30;
        \\term all: type > term;
        \\def allc {x: term} (A: type) (t: term x): term =
        \\  $ all A · (λ x: A. t) $;
        \\notation allc {x: term} (A: type) (t: term x): term =
        \\  ($!$:20) x ($:$:2) A ($.$:0) t;
        \\
        \\axiom betacv (G: wff) (A B: type) {x: term} (t u v: term x):
        \\  $ G ∧ x: A ⊢ u: B $ >
        \\  $ G ⊢ t: A $ >
        \\  $ G ⊢ v: B $ >
        \\  $ G ∧ ≃[A] x = t ⊢ ≃[B] u = v $ >
        \\  $ G ⊢ ≃[B] (λ x: A. u) · t = v $;
        \\
        \\theorem orc_betacv_probe (G: wff) (a b: term) {q r: term}:
        \\  $ G ∧ q: 𝔹 ⊢ !r: 𝔹. (a ⇒ r) ⇒ (q ⇒ r) ⇒ r: 𝔹 $ >
        \\  $ G ⊢ b: 𝔹 $ >
        \\  $ G ⊢ all 𝔹 · (λ r: 𝔹. (a ⇒ r) ⇒ (b ⇒ r) ⇒ r): 𝔹 $ >
        \\  $ G ∧ ≃[𝔹] q = b ⊢
        \\      (!r: 𝔹. (a ⇒ r) ⇒ (q ⇒ r) ⇒ r) ⇔
        \\      (all 𝔹 · (λ r: 𝔹. (a ⇒ r) ⇒ (b ⇒ r) ⇒ r)) $ >
        \\  $ G ⊢ ≃[𝔹]
        \\      ((λ q: 𝔹. !r: 𝔹. (a ⇒ r) ⇒ (q ⇒ r) ⇒ r) · b) =
        \\      (all 𝔹 · (λ r: 𝔹. (a ⇒ r) ⇒ (b ⇒ r) ⇒ r)) $;
    ;
    const omitted_proof_src =
        "orc_betacv_probe\n" ++
        "----------------\n" ++
        "l1: $ G ⊢ ≃[𝔹] ((λ q: 𝔹. !r: 𝔹. (a ⇒ r) ⇒ (q ⇒ r) ⇒ r) ·" ++
        " b) = (all 𝔹 · (λ r: 𝔹. (a ⇒ r) ⇒ (b ⇒ r) ⇒ r)) $" ++
        " by betacv [#1, #2, #3, #4]\n";
    const explicit_proof_src =
        "orc_betacv_probe\n" ++
        "----------------\n" ++
        "l1: $ G ⊢ ≃[𝔹] ((λ q: 𝔹. !r: 𝔹. (a ⇒ r) ⇒ (q ⇒ r) ⇒ r) ·" ++
        " b) = (all 𝔹 · (λ r: 𝔹. (a ⇒ r) ⇒ (b ⇒ r) ⇒ r)) $ by" ++
        " betacv (G := $ G $, A := $ 𝔹 $, B := $ 𝔹 $, x := $ q $," ++
        " t := $ b $, u := $ !r: 𝔹. (a ⇒ r) ⇒ (q ⇒ r) ⇒ r $," ++
        " v := $ all 𝔹 · (λ r: 𝔹. (a ⇒ r) ⇒ (b ⇒ r) ⇒ r) $)" ++
        " [#1, #2, #3, #4]\n";

    {
        var compiler = Compiler.initWithProof(
            std.testing.allocator,
            mm0_src,
            omitted_proof_src,
        );
        const mmb = try compiler.compileMmb(std.testing.allocator);
        defer std.testing.allocator.free(mmb);
        try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
    }

    {
        var compiler = Compiler.initWithProof(
            std.testing.allocator,
            mm0_src,
            explicit_proof_src,
        );
        const mmb = try compiler.compileMmb(std.testing.allocator);
        defer std.testing.allocator.free(mmb);
        try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
    }
}

test "compiler reports dependency slot exhaustion clearly" {
    const allocator = std.testing.allocator;

    var mm0_buf = std.ArrayListUnmanaged(u8).empty;
    defer mm0_buf.deinit(allocator);
    try mm0_buf.appendSlice(allocator,
        \\--| @vars y
        \\provable sort wff;
        \\term top: wff;
        \\--| @fresh y
        \\axiom use_fresh {y: wff}: $ top $;
        \\theorem overflow
    );
    for (0..FrontendExpr.tracked_bound_dep_limit) |idx| {
        try mm0_buf.print(allocator, " {{x{d}: wff}}", .{idx});
    }
    try mm0_buf.appendSlice(allocator, ": $ top $;\n");

    const proof_src =
        \\overflow
        \\--------
        \\l1: $ top $ by use_fresh []
    ;

    var compiler = Compiler.initWithProof(
        allocator,
        mm0_buf.items,
        proof_src,
    );
    try std.testing.expectError(
        error.DependencySlotExhausted,
        compiler.compileMmb(allocator),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DependencySlotExhausted, diag.err);
    try std.testing.expectEqualStrings("overflow", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("use_fresh", diag.rule_name.?);
    try std.testing.expectEqualStrings("y", diag.name.?);
    try std.testing.expectEqualStrings(
        "theorem exceeded the 55 tracked bound-variable dependency slots",
        mm0.compilerDiagnosticSummary(diag),
    );
}

test "strict replay does not open defs during omitted inference" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\def id (a: wff): wff = $ a -> a $;
        \\axiom ax_id (a: wff): $ id a $;
        \\theorem strict_infer_expected (a: wff): $ a -> a $;
    ;
    const proof_src =
        \\strict_infer_expected
        \\---------------------
        \\l1: $ a -> a $ by ax_id []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var parser = MM0Parser.init(mm0_src, arena.allocator());
    var env = FrontendEnv.GlobalEnv.init(arena.allocator());
    var theorem = FrontendExpr.TheoremContext.init(arena.allocator());
    defer theorem.deinit();
    var theorem_vars = std.StringHashMap(*const Expr).init(
        arena.allocator(),
    );
    defer theorem_vars.deinit();

    const assertion = blk: {
        while (try parser.next()) |stmt| {
            try env.addStmt(stmt);
            switch (stmt) {
                .assertion => |value| {
                    if (value.kind != .theorem) continue;
                    if (!std.mem.eql(
                        u8,
                        value.name,
                        "strict_infer_expected",
                    )) continue;
                    break :blk value;
                },
                else => {},
            }
        }
        return error.MissingAssertion;
    };
    const rule_id = env.getRuleId("ax_id") orelse return error.MissingRule;
    const rule = &env.rules.items[rule_id];

    try theorem.seedAssertion(assertion);
    for (assertion.arg_names, assertion.arg_exprs) |name, expr| {
        if (name) |actual_name| {
            try theorem_vars.put(actual_name, expr);
        }
    }

    const parsed_line = try parser.parseFormulaText(" a -> a ", &theorem_vars);
    const line_expr = try theorem.internParsedExpr(parsed_line);
    const partial_bindings = [_]?FrontendExpr.ExprId{null};
    const ref_exprs = [_]FrontendExpr.ExprId{};
    const line = ProofScript.ProofLine{
        .label = "l1",
        .label_span = .{ .start = 0, .end = 0 },
        .assertion = .{
            .text = " a -> a ",
            .span = .{ .start = 0, .end = 0 },
        },
        .application = .{
            .rule_name = "ax_id",
            .rule_span = .{ .start = 0, .end = 0 },
            .binding_list_span = null,
            .arg_bindings = &.{},
            .refs_span = null,
            .refs = &.{},
            .span = .{ .start = 0, .end = 0 },
        },
        .span = .{ .start = 0, .end = 0 },
    };

    var compiler_context = mm0.CompilerSupport.Context.CompilerContext.init(
        mm0_src,
        proof_src,
        compiler.debug,
        &compiler.diagnostics,
    );
    const registry = helpers.RewriteRegistry.init(arena.allocator());
    try std.testing.expectError(
        error.TermMismatch,
        CompilerInference.strictInferBindings(
            &compiler_context,
            arena.allocator(),
            &env,
            &registry,
            &theorem,
            assertion,
            rule,
            line,
            &partial_bindings,
            &ref_exprs,
            line_expr,
        ),
    );
}

/// `(x{a} & (x{b} & …))` over `members`.
fn appendNestedBag(
    out: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    members: []const usize,
) !void {
    if (members.len == 1) return try out.print(allocator, "x{d}", .{members[0]});
    try out.print(allocator, "(x{d} & ", .{members[0]});
    try appendNestedBag(out, allocator, members[1..]);
    try out.append(allocator, ')');
}

test "compiler proves a near-identical ACUI bag by moving the members out of place" {
    // Written in reverse of their sorted order, the two bags differ by one
    // swap at the front. Sorting both sides to their normal forms takes a
    // proof the square of the bag's size (45 KB); the swap takes 5 KB.
    const n = 20;
    const allocator = std.testing.allocator;
    var reversed: [n]usize = undefined;
    for (&reversed, 0..) |*member, idx| member.* = n - 1 - idx;
    var swapped = reversed;
    std.mem.swap(usize, &swapped[0], &swapped[1]);

    var mm0_src: std.ArrayListUnmanaged(u8) = .empty;
    defer mm0_src.deinit(allocator);
    try mm0_src.appendSlice(allocator,
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\sort rc;
        \\term rnil: rc;
        \\--| @acui rc_assoc rc_comm rnil _
        \\term rjoin (g h: rc): rc; infixr rjoin: $&$ prec 6;
        \\term rc_eq (g h: rc): wff;
        \\--| @relation rc rc_eq rc_refl rc_trans rc_sym _
        \\axiom rc_refl (g: rc): $ rc_eq g g $;
        \\axiom rc_trans (g h i: rc): $ rc_eq g h $ > $ rc_eq h i $ > $ rc_eq g i $;
        \\axiom rc_sym (g h: rc): $ rc_eq g h $ > $ rc_eq h g $;
        \\axiom rc_assoc (g h i: rc): $ rc_eq ((g & h) & i) (g & (h & i)) $;
        \\axiom rc_comm (g h: rc): $ rc_eq (g & h) (h & g) $;
        \\axiom rc_unit (g: rc): $ rc_eq (g & rnil) g $;
        \\--| @congr
        \\axiom rjoin_congr (g1 g2 h1 h2: rc):
        \\  $ rc_eq g1 g2 $ > $ rc_eq h1 h2 $ > $ rc_eq (g1 & h1) (g2 & h2) $;
        \\term okr (g: rc): wff;
        \\--| @congr
        \\axiom okr_congr (g h: rc): $ rc_eq g h $ > $ bi (okr g) (okr h) $;
        \\axiom okr_ax (g: rc): $ okr g $;
        \\theorem t (
    );
    for (0..n) |idx| try mm0_src.print(allocator, "x{d} ", .{idx});
    try mm0_src.appendSlice(allocator, ": rc): $ okr ");
    try appendNestedBag(&mm0_src, allocator, &reversed);
    try mm0_src.appendSlice(allocator, " $;\n");

    var proof_src: std.ArrayListUnmanaged(u8) = .empty;
    defer proof_src.deinit(allocator);
    try proof_src.appendSlice(allocator, "t\n---\nl1: $ okr ");
    try appendNestedBag(&proof_src, allocator, &reversed);
    try proof_src.appendSlice(allocator, " $ by okr_ax (g := $ ");
    try appendNestedBag(&proof_src, allocator, &swapped);
    try proof_src.appendSlice(allocator, " $) []\n");

    var compiler = Compiler.initWithProof(allocator, mm0_src.items, proof_src.items);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);
    try mm0.verifyPair(allocator, mm0_src.items, mmb);
    try std.testing.expect(mmb.len < 10_000);
}

test "compiler merges a bag joined to itself in one step" {
    // Merged member by member, the two copies take a proof the square of
    // the bag's size (35 KB).
    const n = 20;
    const allocator = std.testing.allocator;
    var members: [n]usize = undefined;
    for (&members, 0..) |*member, idx| member.* = idx;

    var mm0_src: std.ArrayListUnmanaged(u8) = .empty;
    defer mm0_src.deinit(allocator);
    try mm0_src.appendSlice(allocator,
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term bi (a b: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\sort rc;
        \\term rnil: rc;
        \\--| @acui rc_assoc rc_comm rnil rc_idem
        \\term rjoin (g h: rc): rc; infixr rjoin: $&$ prec 6;
        \\term rc_eq (g h: rc): wff;
        \\--| @relation rc rc_eq rc_refl rc_trans rc_sym _
        \\axiom rc_refl (g: rc): $ rc_eq g g $;
        \\axiom rc_trans (g h i: rc): $ rc_eq g h $ > $ rc_eq h i $ > $ rc_eq g i $;
        \\axiom rc_sym (g h: rc): $ rc_eq g h $ > $ rc_eq h g $;
        \\axiom rc_assoc (g h i: rc): $ rc_eq ((g & h) & i) (g & (h & i)) $;
        \\axiom rc_comm (g h: rc): $ rc_eq (g & h) (h & g) $;
        \\axiom rc_idem (g: rc): $ rc_eq (g & g) g $;
        \\axiom rc_unit (g: rc): $ rc_eq (g & rnil) g $;
        \\--| @congr
        \\axiom rjoin_congr (g1 g2 h1 h2: rc):
        \\  $ rc_eq g1 g2 $ > $ rc_eq h1 h2 $ > $ rc_eq (g1 & h1) (g2 & h2) $;
        \\term okr (g: rc): wff;
        \\--| @congr
        \\axiom okr_congr (g h: rc): $ rc_eq g h $ > $ bi (okr g) (okr h) $;
        \\axiom okr_ax (g: rc): $ okr g $;
        \\theorem t (
    );
    for (0..n) |idx| try mm0_src.print(allocator, "x{d} ", .{idx});
    try mm0_src.appendSlice(allocator, ": rc): $ okr ");
    try appendNestedBag(&mm0_src, allocator, &members);
    try mm0_src.appendSlice(allocator, " $;\n");

    var proof_src: std.ArrayListUnmanaged(u8) = .empty;
    defer proof_src.deinit(allocator);
    try proof_src.appendSlice(allocator, "t\n---\nl1: $ okr ");
    try appendNestedBag(&proof_src, allocator, &members);
    try proof_src.appendSlice(allocator, " $ by okr_ax (g := $ ");
    try appendNestedBag(&proof_src, allocator, &members);
    try proof_src.appendSlice(allocator, " & ");
    try appendNestedBag(&proof_src, allocator, &members);
    try proof_src.appendSlice(allocator, " $) []\n");

    var compiler = Compiler.initWithProof(allocator, mm0_src.items, proof_src.items);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);
    try mm0.verifyPair(allocator, mm0_src.items, mmb);
    try std.testing.expect(mmb.len < 10_000);
}
