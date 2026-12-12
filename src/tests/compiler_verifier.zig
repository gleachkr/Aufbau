const std = @import("std");
const mm0 = @import("../lib.zig");

const Compiler = mm0.Compiler;
const FrontendEnv = mm0.Frontend.Env;
const FrontendExpr = mm0.Frontend.Expr;
const Expr = mm0.Expr;
const CompilerInference = mm0.CompilerSupport.Inference;
const MM0Parser = mm0.MM0Parser;
const Mmb = mm0.Mmb;
const Proof = mm0.Proof;
const ProofScript = mm0.ProofScript;

const NoopChecker = struct {
    pub fn checkSort(_: @This(), _: u32, _: mm0.Sort) !void {}

    pub fn checkTerm(
        _: @This(),
        _: u32,
        _: mm0.Term,
        _: []const u8,
    ) !void {}

    pub fn checkAssertion(
        _: @This(),
        _: mm0.AssertionKind,
        _: mm0.Theorem,
        _: []const u8,
    ) !void {}

    pub fn finish(_: @This()) !void {}
};

fn verifyNativeOnly(
    allocator: std.mem.Allocator,
    mmb_bytes: []const u8,
) !void {
    const mmb = try Mmb.parse(allocator, mmb_bytes);
    const verifier = try mm0.Verifier.init(
        allocator,
        mmb.file_bytes,
        mmb.sort_table,
        mmb.term_table,
        mmb.theorem_table,
        mmb.index,
    );
    defer verifier.deinit(allocator);
    try verifier.verifyProofStream(mmb.header.p_proof, NoopChecker{});
}

fn collectStatementCmds(
    allocator: std.mem.Allocator,
    mmb: Mmb,
) ![]Proof.StmtCmd {
    var cmds = std.ArrayListUnmanaged(Proof.StmtCmd).empty;
    var pos: usize = @intCast(mmb.header.p_proof);

    while (true) {
        const stmt_start = pos;
        const cmd = try Proof.Cmd.read(
            mmb.file_bytes,
            pos,
            mmb.file_bytes.len,
        );
        const stmt_cmd: Proof.StmtCmd = @fromBackingInt(@intCast(cmd.op));
        try cmds.append(allocator, stmt_cmd);
        if (stmt_cmd == .End) break;
        if (cmd.data == 0) return error.BadStatementLength;
        pos = stmt_start + cmd.data;
    }

    return try cmds.toOwnedSlice(allocator);
}

const readProofCase = mm0.readProofCase;

const proof_case_ext = "auf";

test "compiler emits a valid hidden-dummy targeted unfold proof" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(
        allocator,
        "pass_def_unfold_dummy",
        "mm0",
    );
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "pass_def_unfold_dummy",
        proof_case_ext,
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler handles normalize-plus-unfold hidden-dummy proof" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(
        allocator,
        "pass_def_hidden_dummy_all_elim_ctx_unfold",
        "mm0",
    );
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "pass_def_hidden_dummy_all_elim_ctx_unfold",
        proof_case_ext,
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "a line whose statement is already proved is written as a reference" {
    // Every line of a theorem has the theorem's hypotheses, so `l2`, which
    // proves `q` again by its own route, is written as `l1`'s proof: the
    // proof equals the one that cites `l1` twice, byte for byte.
    const allocator = std.testing.allocator;
    const mm0_src =
        \\provable sort wff;
        \\term im (a b: wff): wff;
        \\infixr im: $->$ prec 25;
        \\term an (a b: wff): wff;
        \\infixr an: $/\\$ prec 35;
        \\axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
        \\axiom and_i (a b: wff): $ a $ > $ b $ > $ a /\\ b $;
        \\theorem twice (p q: wff): $ p $ > $ p -> p $ > $ p -> q $ > $ q /\\ q $;
    ;
    const reproved =
        \\twice
        \\-----
        \\l1: $ q $ by mp [#3, #1]
        \\l2: $ p $ by mp [#2, #1]
        \\l3: $ q $ by mp [#3, l2]
        \\l4: $ q /\\ q $ by and_i [l1, l3]
    ;
    const cited =
        \\twice
        \\-----
        \\l1: $ q $ by mp [#3, #1]
        \\l4: $ q /\\ q $ by and_i [l1, l1]
    ;
    var first = Compiler.initWithProof(allocator, mm0_src, reproved);
    const reproved_mmb = try first.compileMmb(allocator);
    defer allocator.free(reproved_mmb);
    var second = Compiler.initWithProof(allocator, mm0_src, cited);
    const cited_mmb = try second.compileMmb(allocator);
    defer allocator.free(cited_mmb);

    try mm0.verifyPair(allocator, mm0_src, reproved_mmb);
    try std.testing.expectEqualSlices(u8, cited_mmb, reproved_mmb);
}

test "compiler rejects hidden-dummy dep violations before emission" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(
        allocator,
        "fail_hidden_dummy_dep",
        "mm0",
    );
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "fail_hidden_dummy_dep",
        proof_case_ext,
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    try std.testing.expectError(
        error.DepViolation,
        compiler.compileMmb(allocator),
    );
}

test "compiler reserves unify heap slots for single-use dummies" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\delimiter $ ( ) . : ; $;
        \\sort term;
        \\term bind {x: term} (t: term x): term;
        \\def d {.x .y: term}: term = $ bind x (bind y y) $;
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, "");
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler verifies bodyful constant defs with lambda bodies" {
    const mm0_src =
        \\delimiter $ ( @ [ $ $ . : ; ) ] $;
        \\strict sort type;
        \\term bool: type;
        \\notation bool: type = ($𝔹$:max);
        \\term fun: type > type > type;
        \\infixr fun: $→$ prec 25;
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
        \\def T {.x: term}: term =
        \\  $ ≃[𝔹 → 𝔹] (λ x: 𝔹. x) = (λ x: 𝔹. x) $;
        \\def and {.x .y .f: term}: term =
        \\  $ λ x: 𝔹. λ y: 𝔹. ≃[(𝔹 → 𝔹 → 𝔹) → 𝔹]
        \\      (λ f: 𝔹 → 𝔹 → 𝔹. f · x · y) =
        \\      (λ f: 𝔹 → 𝔹 → 𝔹. f · T · T) $;
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        "",
    );
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);

    try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
}

test "a proof needing a larger verifier heap compiles with a warning" {
    // Reversing a context of n members takes about n^2 / 2 moves, so the
    // proof outgrows the heap verifiers give by default near n = 209.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const n = 210;
    var binders: std.ArrayListUnmanaged(u8) = .empty;
    var forward: std.ArrayListUnmanaged(u8) = .empty;
    var reversed: std.ArrayListUnmanaged(u8) = .empty;
    for (0..n) |idx| {
        if (idx > 0) {
            try forward.appendSlice(a, " , ");
            try reversed.appendSlice(a, " , ");
        }
        try binders.print(a, " v{d}", .{idx});
        try forward.print(a, "v{d}", .{idx});
        try reversed.print(a, "v{d}", .{n - 1 - idx});
    }
    const mm0_src = try std.fmt.allocPrint(a,
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort ctx;
        \\term bi (a b: wff): wff;
        \\--| @relation wff bi biid bitr bisym mpbi
        \\axiom biid (a: wff): $ bi a a $;
        \\axiom bitr (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bisym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\term emp: ctx;
        \\--| @acui ctx_assoc ctx_comm emp ctx_idem
        \\term join (g h: ctx): ctx; infixl join: $,$ prec 5;
        \\term hyp (a: wff): ctx; coercion hyp: wff > ctx;
        \\term ctx_eq (g h: ctx): wff;
        \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
        \\axiom ctx_refl (g: ctx): $ ctx_eq g g $;
        \\axiom ctx_trans (g h i: ctx): $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
        \\axiom ctx_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
        \\axiom ctx_assoc (g h i: ctx): $ ctx_eq ((g , h) , i) (g , (h , i)) $;
        \\axiom ctx_comm (g h: ctx): $ ctx_eq (g , h) (h , g) $;
        \\axiom ctx_idem (g: ctx): $ ctx_eq (g , g) g $;
        \\axiom ctx_unit (g: ctx): $ ctx_eq (emp , g) g $;
        \\--| @congr
        \\axiom join_congr (g1 g2 h1 h2: ctx):
        \\  $ ctx_eq g1 g2 $ > $ ctx_eq h1 h2 $ > $ ctx_eq (g1 , h1) (g2 , h2) $;
        \\term ok (g: ctx): wff;
        \\--| @congr
        \\axiom ok_congr (g h: ctx): $ ctx_eq g h $ > $ bi (ok g) (ok h) $;
        \\axiom ok_ax (g: ctx): $ ok g $;
        \\theorem t ({s}: wff): $ ok ({s}) $;
        \\
    , .{ binders.items, reversed.items });
    const proof_src = try std.fmt.allocPrint(a,
        \\t
        \\---
        \\l1: $ ok ({s}) $ by ok_ax (g := $ {s} $) []
        \\
    , .{ reversed.items, forward.items });

    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);

    const warnings = compiler.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.ProofHeapLarge, warnings[0].err);
    try std.testing.expect(warnings[0].detail.proof_heap.heap_len > 65536);
    // Our verifier is one with the default heap.
    try std.testing.expectError(
        error.HeapOverflow,
        verifyNativeOnly(std.testing.allocator, mmb),
    );
}

test "compiler rejects repeated binders before emitting bad MMB" {
    const mm0_src =
        \\strict provable sort wff;
        \\delimiter $ ( @ [ $ $ . : ; ) ] $;
        \\term im: wff > wff > wff;
        \\infixr im: $⊢$ prec 0;
        \\term an: wff > wff > wff;
        \\infixl an: $∧$ prec 1;
        \\axiom anr (P Q: wff): $ P ∧ Q ⊢ Q $;
        \\
        \\strict sort type;
        \\term bool: type;
        \\notation bool: type = ($𝔹$:max);
        \\term fun: type > type > type;
        \\infixr fun: $→$ prec 25;
        \\
        \\sort term;
        \\term ty: term > type > wff;
        \\infixl ty: $:$ prec 2;
        \\term app: term > term > term;
        \\infixl app: $·$ prec 1000;
        \\term lam {x: term}: type > term x > term;
        \\notation lam {x: term} (A: type) (t: term x): term =
        \\  ($λ$:20) x ($:$:2) A ($.$:0) t;
        \\
        \\axiom appT (G: wff) (A B: type) (f x: term):
        \\  $ G ⊢ f: A → B $ > $ G ⊢ x: A $ > $ G ⊢ f · x: B $;
        \\axiom lamT (G: wff) (A B: type) {x: term} (t: term x):
        \\  $ G ∧ x: A ⊢ t: B $ > $ G ⊢ λ x: A. t: A → B $;
        \\
        \\term eq: type > term;
        \\def eqc (A: type) (t u: term): term = $ eq A · t · u $;
        \\notation eqc (A: type) (t u: term): term =
        \\  ($≃[$:50) A ($]$:0) t ($=$:50) u;
        \\term thm: term > wff;
        \\coercion thm: term > wff;
        \\
        \\axiom leq (G: wff) (A B: type) {x: term} (a b: term x):
        \\  $ G ∧ x: A ⊢ ≃[B] a = b $ >
        \\  $ G ⊢ ≃[A → B] (λ x: A. a) = (λ x: A. b) $;
        \\axiom beta (A B: type) {x: term} (G: wff x) (t: term x):
        \\  $ G ⊢ (λ x: A. t) · x: B $ >
        \\  $ G ⊢ ≃[B] (λ x: A. t) · x = t $;
        \\
        \\theorem id_bool_has_type (G: wff) {x: term}:
        \\  $ G ⊢ λ x: 𝔹. x: 𝔹 → 𝔹 $;
        \\theorem id_bool_beta (G: wff) {x: term}:
        \\  $ G ⊢ x: 𝔹 $ > $ G ⊢ ≃[𝔹] ((λ x: 𝔹. x) · x) = x $;
        \\theorem bad_eta (G: wff) {x: term}:
        \\  $ G ⊢ ≃[𝔹 → 𝔹]
        \\      (λ x: 𝔹. (λ x: 𝔹. x) · x)
        \\      = (λ x: 𝔹. x) $;
    ;
    const proof_src =
        \\id_bool_has_type
        \\----------------
        \\l1: $ G ∧ x: 𝔹 ⊢ x: 𝔹 $ by anr []
        \\l2: $ G ⊢ λ x: 𝔹. x: 𝔹 → 𝔹 $ by lamT [l1]
        \\
        \\id_bool_beta
        \\------------
        \\l1: $ G ⊢ λ x: 𝔹. x: 𝔹 → 𝔹 $ by id_bool_has_type []
        \\l2: $ G ⊢ (λ x: 𝔹. x) · x: 𝔹 $ by appT [l1, #1]
        \\l3: $ G ⊢ ≃[𝔹] ((λ x: 𝔹. x) · x) = x $ by beta [l2]
        \\
        \\bad_eta
        \\-------
        \\l1: $ G ∧ x: 𝔹 ⊢ x: 𝔹 $ by anr []
        \\l2: $ G ∧ x: 𝔹 ⊢ ≃[𝔹] ((λ x: 𝔹. x) · x) = x $ by id_bool_beta [l1]
        \\l3: $ G ⊢ ≃[𝔹 → 𝔹] (λ x: 𝔹. (λ x: 𝔹. x) · x) = (λ x: 𝔹. x) $ by leq [l2]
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
}

test "compiler compiles lemma proof blocks" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\axiom ax_1 (a b: wff): $ a -> b -> a $;
        \\axiom ax_2 (a b c: wff):
        \\$ (a -> b -> c) -> (a -> b) -> a -> c $;
        \\axiom ax_mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
        \\theorem main (a: wff): $ a -> a $;
    ;
    const proof_src =
        \\lemma id (a: wff): $ a -> a $
        \\---------------------------
        \\l1: $ a -> ((a -> a) -> a) $ by ax_1 []
        \\l2: $ a -> (a -> a) $ by ax_1 []
        \\l3: $ (a -> ((a -> a) -> a)) -> ((a -> (a -> a)) -> (a -> a)) $ by ax_2 []
        \\l4: $ (a -> (a -> a)) -> (a -> a) $ by ax_mp (a := $ a -> ((a -> a) -> a) $, b := $ (a -> (a -> a)) -> (a -> a) $) [l3, l1]
        \\l5: $ a -> a $ by ax_mp (a := $ a -> (a -> a) $, b := $ a -> a $) [l4, l2]
        \\
        \\main
        \\----
        \\l1: $ a -> a $ by id (a := $ a $) []
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler interleaves LocalThm and Thm statements in MMB order" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem first: $ top $;
        \\theorem second: $ top $;
        \\theorem third: $ top $;
    ;
    const proof_src =
        \\first
        \\-----
        \\l1: $ top $ by top_i []
        \\
        \\lemma helper0: $ top $
        \\--------------------
        \\l1: $ top $ by top_i []
        \\
        \\second
        \\------
        \\l1: $ top $ by helper0 []
        \\
        \\lemma helper1: $ top $
        \\--------------------
        \\l1: $ top $ by helper0 []
        \\
        \\third
        \\-----
        \\l1: $ top $ by helper1 []
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb_bytes = try compiler.compileMmb(allocator);
    defer allocator.free(mmb_bytes);

    try mm0.verifyPair(allocator, mm0_src, mmb_bytes);

    const mmb = try Mmb.parse(allocator, mmb_bytes);
    const cmds = try collectStatementCmds(allocator, mmb);
    defer allocator.free(cmds);

    const expected_cmds = [_]Proof.StmtCmd{
        .Sort,
        .TermDef,
        .Axiom,
        .Thm,
        .LocalThm,
        .Thm,
        .LocalThm,
        .Thm,
        .End,
    };
    try std.testing.expectEqual(expected_cmds.len, cmds.len);
    for (expected_cmds, cmds) |expected, actual| {
        try std.testing.expectEqual(expected, actual);
    }

    try std.testing.expectEqualStrings("top_i", (try mmb.theoremName(0)).?);
    try std.testing.expectEqualStrings("first", (try mmb.theoremName(1)).?);
    try std.testing.expectEqualStrings("helper0", (try mmb.theoremName(2)).?);
    try std.testing.expectEqualStrings("second", (try mmb.theoremName(3)).?);
    try std.testing.expectEqualStrings("helper1", (try mmb.theoremName(4)).?);
    try std.testing.expectEqualStrings("third", (try mmb.theoremName(5)).?);
}

test "strict replay still infers exact omitted binders" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\axiom ax_keep (a b: wff): $ a $ > $ a -> b -> a $;
        \\theorem keep_exact (a b: wff): $ a $ > $ a -> b -> a $;
    ;
    const proof_src =
        \\keep_exact
        \\----------
        \\l1: $ a -> b -> a $ by ax_keep [#1]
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

test "compiler normalizes conclusions then transports through defs" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(
        allocator,
        "pass_normalize_def_transport_concl",
        "mm0",
    );
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "pass_normalize_def_transport_concl",
        proof_case_ext,
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler fills public bodyless defs from proof source" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\def alias: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ alias $;
    ;
    const proof_src =
        \\def alias = $ top $
        \\
        \\thm
        \\---
        \\p: $ alias $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler fills public bodyless defs with filler-declared dummies" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort obj;
        \\provable sort wff;
        \\term all {x: obj} (p: wff x): wff;
        \\term eq (a b: obj): wff;
        \\term conj (a b: wff): wff;
        \\def mix (.m: obj): wff;
        \\def pick: wff;
    ;
    const proof_src =
        \\def mix (.d: obj) = $ conj (all m (eq m m)) (all d (eq d d)) $
        \\def pick (.a .b: obj) = $ all a (all b (eq a b)) $
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler rejects invalid filler binder tails" {
    const mm0_src =
        \\sort obj;
        \\def alias: obj;
    ;

    const cases = [_]struct { proof: []const u8, err: anyerror }{
        .{
            .proof = "def alias (x: obj) = $ x $",
            .err = error.FillerBinderMustBeDummy,
        },
        .{
            .proof = "def alias (.d .d: obj) = $ d $",
            .err = error.DuplicateFillerBinderName,
        },
        .{
            .proof = "def alias (.d: nope) = $ d $",
            .err = error.UnknownSort,
        },
        .{
            .proof = "def alias (x: obj): obj = $ x $",
            .err = error.PublicDefBodyMustBeHeaderless,
        },
    };
    for (cases) |case| {
        var compiler = Compiler.initWithProof(
            std.testing.allocator,
            mm0_src,
            case.proof,
        );
        try std.testing.expectError(
            case.err,
            compiler.compileMmb(std.testing.allocator),
        );
        const diag = compiler.diagnostics.last_diagnostic orelse
            return error.ExpectedDiagnostic;
        try std.testing.expectEqual(case.err, diag.err);
    }
}

test "filler dummies in a free sort are rejected" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\delimiter $ ( ) $;
        \\free sort obj;
        \\provable sort wff;
        \\term all {x: obj} (p: wff x): wff;
        \\term eq (a b: obj): wff;
        \\def alias: wff;
    ;
    const proof_src =
        \\def alias (.d: obj) = $ all d (eq d d) $
    ;

    // Checked where the dummy is declared, as for a `.mm0` def, instead of
    // compiling to a stream the kernel rejects with `FreeSort`.
    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    try std.testing.expectError(
        error.DummyInFreeSort,
        compiler.compileMmb(allocator),
    );
}

test "compiler rejects missing public body filler" {
    const mm0_src =
        \\provable sort wff;
        \\def alias: wff;
    ;

    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, "");
    try std.testing.expectError(
        error.MissingPublicDefBody,
        compiler.compileMmb(std.testing.allocator),
    );
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.missing_public_def_body, diag.kind);
}

test "compiler rejects mismatched public body filler name" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\def alias: wff;
    ;
    const proof_src =
        \\def other = $ top $
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.PublicDefBodyNameMismatch,
        compiler.compileMmb(std.testing.allocator),
    );
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.public_def_body_name_mismatch, diag.kind);
    try std.testing.expectEqualStrings("alias", diag.expected_name.?);
}

test "compiler rejects public body fillers that leak hidden dummies" {
    const mm0_src =
        \\sort obj;
        \\def bad {.x: obj}: obj;
    ;
    const proof_src =
        \\def bad = $ x $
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
    try std.testing.expectEqual(.invalid_definition_body, diag.kind);
}

test "compiler emits local defs before an anchored theorem" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\def alias: wff = $ top $
        \\
        \\thm
        \\---
        \\p: $ alias $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb_bytes = try compiler.compileMmb(allocator);
    defer allocator.free(mmb_bytes);

    try mm0.verifyPair(allocator, mm0_src, mmb_bytes);

    const mmb = try Mmb.parse(allocator, mmb_bytes);
    const cmds = try collectStatementCmds(allocator, mmb);
    defer allocator.free(cmds);

    const expected_cmds = [_]Proof.StmtCmd{
        .Sort,
        .TermDef,
        .Axiom,
        .LocalDef,
        .Thm,
        .End,
    };
    try std.testing.expectEqual(expected_cmds.len, cmds.len);
    for (expected_cmds, cmds) |expected, actual| {
        try std.testing.expectEqual(expected, actual);
    }
    try std.testing.expectEqualStrings("top", (try mmb.termName(0)).?);
    try std.testing.expectEqualStrings("alias", (try mmb.termName(1)).?);
}

test "compiler allows local defs in later local lemmas" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\def alias: wff = $ top $
        \\
        \\lemma helper: $ alias $
        \\---------------------
        \\p: $ alias $ by ax_top []
        \\
        \\thm
        \\---
        \\p: $ alias $ by helper []
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);

    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler lets public body fillers use prior local defs" {
    const allocator = std.testing.allocator;
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\def public_alias: wff;
        \\term later: wff;
        \\axiom ax_public: $ public_alias $;
        \\theorem thm: $ public_alias $;
    ;
    const proof_src =
        \\def local_alias: wff = $ top $
        \\def public_alias = $ local_alias $
        \\
        \\thm
        \\---
        \\p: $ public_alias $ by ax_public []
    ;

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb_bytes = try compiler.compileMmb(allocator);
    defer allocator.free(mmb_bytes);

    try verifyNativeOnly(allocator, mmb_bytes);

    const mmb = try Mmb.parse(allocator, mmb_bytes);
    try std.testing.expectEqualStrings("top", (try mmb.termName(0)).?);
    try std.testing.expectEqualStrings("local_alias", (try mmb.termName(1)).?);
    try std.testing.expectEqualStrings("public_alias", (try mmb.termName(2)).?);
    try std.testing.expectEqualStrings("later", (try mmb.termName(3)).?);
}

test "compiler rejects local def sort mismatches" {
    const mm0_src =
        \\provable sort wff;
        \\sort obj;
        \\term top: wff;
        \\term thing: obj;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\def bad: wff = $ thing $
        \\
        \\thm
        \\---
        \\p: $ top $ by missing []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.SortMismatch,
        compiler.compileMmb(std.testing.allocator),
    );
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.generic, diag.kind);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
}

test "compiler rejects local defs that leak hidden dummies" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\sort obj;
        \\term keep: obj;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\def bad {.x: obj}: obj = $ x $
        \\
        \\thm
        \\---
        \\p: $ keep $ by missing []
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
    try std.testing.expectEqual(.invalid_definition_body, diag.kind);
}

test "compiler analyze accepts valid local defs" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\def alias: wff = $ top $
        \\
        \\thm
        \\---
        \\p: $ alias $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();
    try std.testing.expectEqual(
        @as(usize, 0),
        compiler.primaryDiagnostics().len,
    );
}

test "compiler analyze accepts filler-declared dummies" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort obj;
        \\provable sort wff;
        \\term all {x: obj} (p: wff x): wff;
        \\term eq (a b: obj): wff;
        \\def refl_closure: wff;
        \\axiom ax_rc: $ refl_closure $;
        \\theorem thm: $ refl_closure $;
    ;
    const proof_src =
        \\def refl_closure (.d: obj) = $ all d (eq d d) $
        \\
        \\thm
        \\---
        \\p: $ refl_closure $ by ax_rc []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();
    try std.testing.expectEqual(
        @as(usize, 0),
        compiler.primaryDiagnostics().len,
    );
}

test "compiler analyze recovers after malformed local defs" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\def bad: wff = $ missing $
        \\
        \\thm
        \\---
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.UnknownMathToken, diags[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diags[0].source);
}

test "compiler analyze does not cascade a broken predecessor onto dependents" {
    // The embeddable editor's v2 (assembled) model stitches every cell into one
    // document and uses the analyze path's per-theorem diagnostics as the
    // correctness signal. A broken upstream cell must NOT red-line downstream
    // cells that reference it, or every edit-in-progress would spuriously fail.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem helper: $ top $;
        \\theorem main: $ top $;
    ;
    const proof_src =
        \\helper
        \\------
        \\l1: $ top $ by bogus_rule []
        \\
        \\main
        \\----
        \\l1: $ top $ by helper []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    // Exactly one diagnostic — on `helper`. `main`, which references the broken
    // `helper`, is left clean (the recovery suppresses the dependent failure).
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.UnknownRule, diags[0].err);
    try std.testing.expectEqualStrings("helper", diags[0].theorem_name.?);
}

test "compiler rejects annotations on public def body fillers" {
    // The .mm0 declaration carries a public def's annotations; a directive
    // on the .auf filler has nowhere to attach.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\def alias: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ alias $;
    ;
    const proof_src =
        \\--| @rewrite
        \\def alias = $ top $
        \\
        \\thm
        \\---
        \\p: $ alias $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(
        error.UnsupportedProofDefAnnotation,
        diags[0].err,
    );
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diags[0].source);
}

test "compiler accepts term directives on proof-side local defs" {
    // A local def takes the same directives as an .mm0 term. An unknown one
    // warns at the def's name under the proof source, as on a lemma.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\--| Documented and annotated.
        \\--| @syntax keyword
        \\--| @bogus thing
        \\def alias: wff = $ top $
        \\
        \\thm
        \\---
        \\p: $ alias $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    try std.testing.expectEqual(@as(usize, 0), compiler.primaryDiagnostics().len);
    const warnings = compiler.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.UnknownAnnotation, warnings[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, warnings[0].source);
    try std.testing.expectEqualStrings("alias", warnings[0].name.?);
}

test "compiler rejects .mm0 statements that name a proof-local def" {
    // The .mm0 file must stand on its own: a standalone MM0 reader has no
    // declaration for a proof-local def, so a later .mm0 statement naming
    // one is rejected at that statement, in both pipeline paths.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem use_local: $ top $;
        \\theorem leak: $ local_top $;
    ;
    const proof_src =
        \\def local_top: wff = $ top $
        \\
        \\use_local
        \\---------
        \\p: $ local_top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.LocalTermInMm0, diags[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diags[0].source);
    try std.testing.expectEqualStrings("leak", diags[0].name.?);
    try std.testing.expectEqualStrings(
        "local_top",
        diags[0].detail.local_term_reference.term_name,
    );

    var compile = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.LocalTermInMm0,
        compile.compileMmb(std.testing.allocator),
    );
}

test "compiler rejects .mm0 notation declared on a proof-local def" {
    // The parser consumes notation silently, so the violation is reported
    // on the statement that follows the declaration.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term imp (a b: wff): wff;
        \\axiom ax_top: $ top $;
        \\theorem use_local: $ top $;
        \\infixl local_imp: $->$ prec 25;
        \\theorem after: $ top $;
    ;
    const proof_src =
        \\def local_imp (a b: wff): wff = $ imp a b $
        \\
        \\use_local
        \\---------
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.LocalTermInMm0, diags[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diags[0].source);
    try std.testing.expectEqualStrings("after", diags[0].name.?);
    try std.testing.expectEqualStrings(
        "local_imp",
        diags[0].detail.local_term_reference.term_name,
    );

    var compile = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.LocalTermInMm0,
        compile.compileMmb(std.testing.allocator),
    );
}

test "compiler accepts proof-side notation on a local def" {
    // The token is proof-side sugar: later proof math parses it, the MMB
    // carries no notation, and the standalone verifier accepts the output.
    const allocator = std.testing.allocator;
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term top: wff;
        \\axiom ax_k (a b: wff): $ a -> b -> a $;
        \\theorem thm (a: wff): $ a -> top -> a $;
    ;
    const proof_src =
        \\def limp (a b: wff): wff = $ a -> b $
        \\--| @bogus dropped
        \\infixr limp: $=>$ prec 25;
        \\
        \\lemma limp_k (a b: wff): $ a => b => a $
        \\----
        \\l1: $ a => b => a $ by ax_k []
        \\
        \\thm
        \\---
        \\p: $ a => top => a $ by limp_k []
    ;

    var analyzed = Compiler.initWithProof(allocator, mm0_src, proof_src);
    try analyzed.analyze();
    try std.testing.expectEqual(@as(usize, 0), analyzed.primaryDiagnostics().len);
    // The `@bogus` directive before the notation item attaches to nothing.
    const warnings = analyzed.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.UnattachedAnnotation, warnings[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, warnings[0].source);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb_bytes = try compiler.compileMmb(allocator);
    defer allocator.free(mmb_bytes);
    try verifyNativeOnly(allocator, mmb_bytes);
}

test "compiler rejects proof-side notation on a public term" {
    // Notation on an .mm0-declared term would let later .mm0 math use a
    // token a standalone reader lacks, with nothing in the expression to
    // catch it; it belongs in the .mm0 file.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term imp (a b: wff): wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\infixr imp: $=>$ prec 25;
        \\
        \\thm
        \\---
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.LocalNotationOnPublicTerm, diags[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diags[0].source);
    try std.testing.expectEqualStrings("imp", diags[0].name.?);

    var compile = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.LocalNotationOnPublicTerm,
        compile.compileMmb(std.testing.allocator),
    );
}

test "compiler rejects a tab in a proof-side notation item" {
    // A notation item is an MM0 statement, so its whitespace is MM0's:
    // spaces and newlines only, as in the .mm0 file.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        "def lid (a: wff): wff = $ a $\n" ++
        "prefix lid:\t$!$ prec 25;\n" ++
        "\n" ++
        "thm\n" ++
        "---\n" ++
        "p: $ top $ by ax_top []\n";

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.IllegalWhitespace, diags[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diags[0].source);
    try std.testing.expectEqualStrings("\t", proof_src[diags[0].span.?.start..diags[0].span.?.end]);
}

test "compiler rejects .mm0 math written with proof-side notation" {
    // The token parses to the local term, so the reference check from the
    // local-def rule catches it at the .mm0 statement.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem use_local: $ top $;
        \\theorem leak (a: wff): $ a => top $;
    ;
    const proof_src =
        \\def limp (a b: wff): wff = $ a -> b $
        \\infixr limp: $=>$ prec 25;
        \\
        \\use_local
        \\---------
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.LocalTermInMm0, diags[0].err);
    try std.testing.expectEqualStrings("leak", diags[0].name.?);
    try std.testing.expectEqualStrings(
        "limp",
        diags[0].detail.local_term_reference.term_name,
    );
}

test "compiler still rejects .mm0 notation on a local def that has proof-side notation" {
    // The .mm0's declaration is told apart from the proof file's by token.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem use_local: $ top $;
        \\infixl limp: $##$ prec 30;
        \\theorem after: $ top $;
    ;
    const proof_src =
        \\def limp (a b: wff): wff = $ a -> b $
        \\infixr limp: $=>$ prec 25;
        \\
        \\use_local
        \\---------
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.LocalTermInMm0, diags[0].err);
    try std.testing.expectEqualStrings("after", diags[0].name.?);
}

test "compiler rejects .mm0 notation on a local def consumed before the proof-side one" {
    // The .mm0 declaration between `main` and `later` registers before the
    // proof item anchored at `later` does. Only the token that item
    // introduces is recorded as proof-side, so the .mm0's stays foreign.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem main: $ top $;
        \\infixl limp: $##$ prec 30;
        \\theorem later: $ top $;
    ;
    const proof_src =
        \\def limp (a b: wff): wff = $ a -> b $
        \\
        \\main
        \\----
        \\p: $ top $ by ax_top []
        \\
        \\infixr limp: $=>$ prec 25;
        \\
        \\later
        \\-----
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    // The failed `later` statement is skipped, and its proof block with it.
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.LocalTermInMm0, diags[0].err);
    try std.testing.expectEqualStrings("later", diags[0].name.?);

    var compile = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.LocalTermInMm0,
        compile.compileMmb(std.testing.allocator),
    );
}

test "compiler rejects a public-term notation hidden behind comment dollars" {
    // A `$` inside a comment must not pair with a later one, or one proof
    // item would carry two statements past the local-target check.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem main: $ top $;
    ;
    const proof_src =
        \\def limp (a b: wff): wff = $ a -> b $
        \\infixr limp: $=>$ prec 25 -- $
        \\;
        \\-- $
        \\prefix top: $truth$ prec max;
        \\
        \\main
        \\----
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.LocalNotationOnPublicTerm, diags[0].err);
    try std.testing.expectEqualStrings("top", diags[0].name.?);

    var compile = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.LocalNotationOnPublicTerm,
        compile.compileMmb(std.testing.allocator),
    );
}

test "compiler rolls back a rejected proof-side notation" {
    // The core claims the token's precedence before it checks the arity, so
    // without a rollback the later, valid .mm0 declaration of `foo` would
    // fail with a precedence mismatch.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem main: $ top $;
        \\prefix top: $foo$ prec 30;
        \\theorem later: $ top $;
    ;
    const proof_src =
        \\def unary (x: wff): wff = $ x $
        \\infixr unary: $foo$ prec 25;
        \\
        \\main
        \\----
        \\p: $ top $ by ax_top []
        \\
        \\later
        \\-----
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.ExpectedBinaryOperator, diags[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diags[0].source);
}

test "compiler notes proof-side notation when a later .mm0 declaration collides" {
    // The token tables are shared, so the .mm0 statement fails even though
    // the .mm0 file is valid on its own; the note names the local notation.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem use_local: $ top $;
        \\term and (a b: wff): wff;
        \\infixl and: $=>$ prec 35;
        \\theorem after: $ top $;
    ;
    const proof_src =
        \\def limp (a b: wff): wff = $ a -> b $
        \\infixr limp: $=>$ prec 25;
        \\
        \\use_local
        \\---------
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.PrecedenceMismatch,
        compiler.compileMmb(std.testing.allocator),
    );
    const diag = compiler.getDiagnostic().?;
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    const note = diag.noteSlice()[0].message.local_notation_token;
    try std.testing.expectEqualStrings("limp", note.term_name);
    try std.testing.expectEqualStrings("=>", note.token);
}

test "compiler notes proof-side notation when a later .mm0 binder collides" {
    // A proof-side token also shadows binder names in later .mm0
    // declarations; the note has to name the local notation here too.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem use_local: $ top $;
        \\theorem later (x: wff): $ top $;
    ;
    const proof_src =
        \\def local_top: wff = $ top $
        \\prefix local_top: $x$ prec max;
        \\
        \\use_local
        \\---------
        \\p: $ top $ by ax_top []
        \\
        \\later
        \\-----
        \\p: $ top $ by ax_top []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(
        error.BinderTokenCollision,
        compiler.compileMmb(std.testing.allocator),
    );
    const diag = compiler.getDiagnostic().?;
    try std.testing.expectEqual(@as(usize, 1), diag.noteSlice().len);
    const note = diag.noteSlice()[0].message.local_notation_token;
    try std.testing.expectEqualStrings("local_top", note.term_name);
    try std.testing.expectEqualStrings("x", note.token);
}

test "compiler analyze accepts trailing local defs after proof blocks" {
    // A trailing local def, like a trailing lemma, has no public block to
    // anchor to at end of stream but is self-contained; it is processed
    // rather than reported as an extra proof item.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax_top: $ top $;
        \\theorem thm: $ top $;
    ;
    const proof_src =
        \\thm
        \\---
        \\p: $ top $ by ax_top []
        \\
        \\def stray: wff = $ top $
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 0), diags.len);
}

fn findStatement(
    items: []const mm0.StatementSink.Statement,
    name: []const u8,
) ?mm0.StatementSink.Statement {
    for (items) |stmt| {
        if (std.mem.eql(u8, stmt.name, name)) return stmt;
    }
    return null;
}

test "statement sink captures pretty-printed statements" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort obj;
        \\provable sort wff;
        \\term top: wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\term all {x: obj} (p: wff x): wff;
        \\term eq (a b: obj): wff;
        \\axiom ax_i: $ top $;
        \\axiom ax_k (a b: wff): $ a $ > $ b -> a $;
        \\def mid: wff;
        \\def rc: wff;
        \\theorem mid_thm: $ mid $;
    ;
    const proof_src =
        \\def mid = $ top -> top $
        \\
        \\def rc (.d: obj) = $ all d (eq d d) $
        \\
        \\mid_thm
        \\----
        \\l1: $ top $ by ax_i []
        \\l2: $ top -> top $ by ax_k (a := $ top $, b := $ top $) [l1]
        \\
        \\lemma lemma_k (a: wff): $ a $ > $ top -> a $
        \\----
        \\l1: $ top -> a $ by ax_k (a := $ a $, b := $ top $) [#1]
    ;

    var sink = mm0.StatementSink.init(std.testing.allocator);
    defer sink.deinit();

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    compiler.statement_sink = &sink;
    const mmb_bytes = try compiler.compileMmb(std.testing.allocator);
    std.testing.allocator.free(mmb_bytes);

    const ax_k = findStatement(sink.items(), "ax_k").?;
    try std.testing.expectEqual(mm0.StatementSink.Kind.axiom, ax_k.kind);
    try std.testing.expect(ax_k.is_local == false);
    try std.testing.expectEqual(@as(usize, 1), ax_k.hyps.len);
    try std.testing.expectEqualStrings("a", ax_k.hyps[0]);
    try std.testing.expectEqualStrings("b -> a", ax_k.concl.?);

    const lemma_k = findStatement(sink.items(), "lemma_k").?;
    try std.testing.expectEqual(mm0.StatementSink.Kind.theorem, lemma_k.kind);
    try std.testing.expect(lemma_k.is_local);
    try std.testing.expectEqualStrings("top -> a", lemma_k.concl.?);

    // Definition entries: signature plus the current definiens, rendered with
    // notation (mid) and in prefix form for notationless terms (rc, whose
    // body also exercises hidden-dummy binder naming).
    const mid = findStatement(sink.items(), "mid").?;
    try std.testing.expectEqual(mm0.StatementSink.Kind.def, mid.kind);
    try std.testing.expectEqualStrings(": wff", mid.signature.?);
    try std.testing.expectEqualStrings("top -> top", mid.body.?);

    const rc = findStatement(sink.items(), "rc").?;
    try std.testing.expectEqualStrings("all d (eq d d)", rc.body.?);

    // The analyze (recovery) path captures through the same seam.
    var analysis = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    analysis.statement_sink = &sink;
    try analysis.analyze();
    try std.testing.expect(findStatement(sink.items(), "mid_thm") != null);
    try std.testing.expectEqualStrings(
        "top -> top",
        findStatement(sink.items(), "mid").?.body.?,
    );
}
