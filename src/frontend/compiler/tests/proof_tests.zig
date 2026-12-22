const helpers = @import("./helpers.zig");
const std = helpers.std;
const mm0 = helpers.mm0;
const Compiler = helpers.Compiler;
const FrontendEnv = helpers.FrontendEnv;
const FrontendExpr = helpers.FrontendExpr;
const Expr = helpers.Expr;
const MM0Parser = helpers.MM0Parser;
const CompilerViews = helpers.CompilerViews;
const DefOps = helpers.DefOps;
const readProofCase = helpers.readProofCase;
const processAnnotatedMetadata = helpers.processAnnotatedMetadata;

test "compiler env converts rules into binder-indexed templates" {
    const src =
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\axiom ax_mp (a b: wff): $ imp a b $ > $ a $ > $ b $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var parser = MM0Parser.init(src, arena.allocator());
    var env = FrontendEnv.GlobalEnv.init(arena.allocator());
    while (try parser.next()) |stmt| {
        try env.addStmt(stmt);
    }

    try std.testing.expectEqual(@as(usize, 1), env.rules.items.len);
    const rule = env.rules.items[0];
    try std.testing.expect(rule.kind == .axiom);
    try std.testing.expectEqual(@as(usize, 2), rule.arg_names.len);
    try std.testing.expectEqualStrings("a", rule.arg_names[0].?);
    try std.testing.expectEqualStrings("b", rule.arg_names[1].?);
    try std.testing.expectEqual(@as(usize, 2), rule.hyps.len);
    switch (rule.hyps[0]) {
        .app => |app| {
            try std.testing.expectEqual(@as(u32, 0), app.term_id);
            try std.testing.expectEqual(@as(usize, 2), app.args.len);
            switch (app.args[0]) {
                .binder => |idx| try std.testing.expectEqual(@as(usize, 0), idx),
                else => return error.UnexpectedTemplateExpr,
            }
            switch (app.args[1]) {
                .binder => |idx| try std.testing.expectEqual(@as(usize, 1), idx),
                else => return error.UnexpectedTemplateExpr,
            }
        },
        else => return error.UnexpectedTemplateExpr,
    }
    switch (rule.hyps[1]) {
        .binder => |idx| try std.testing.expectEqual(@as(usize, 0), idx),
        else => return error.UnexpectedTemplateExpr,
    }
    switch (rule.concl) {
        .binder => |idx| try std.testing.expectEqual(@as(usize, 1), idx),
        else => return error.UnexpectedTemplateExpr,
    }
}

test "compiler checks proof blocks in theorem order" {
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
        \\l1: $ top $ by top_i []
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
    try compiler.check();
}

test "compiler accepts multiline proof-line whitespace" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem first: $ top $;
    ;
    const proof_src =
        \\first
        \\-----
        \\l1:
        \\  $ top $
        \\  -- this comment should not break the line
        \\  by
        \\  top_i
        \\  [
        \\  ]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.check();
}

test "compiler accepts multiline local lemma headers" {
    const mm0_src =
        \\provable sort wff;
        \\axiom keep (a: wff): $ a $ > $ a $;
        \\theorem target (a: wff): $ a $ > $ a $;
    ;
    const proof_src =
        \\lemma helper (a: wff):
        \\  $ a $ >
        \\  $ a $
        \\----------------------
        \\l1: $ a $ by keep [#1]
        \\
        \\target
        \\------
        \\l1: $ a $ by helper [#1]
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

test "compiler applies rewrite annotations on local lemmas" {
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
        \\axiom sb_P_base (a: wff): $ sb a P <-> a $;
        \\--| @congr
        \\axiom pair_congr (a b c d: wff):
        \\  $ a <-> b $ > $ c <-> d $ >
        \\  $ pair a c <-> pair b d $;
        \\axiom all_elim (b: wff): $ pair (sb P P) b $;
        \\theorem target: $ pair P Q $;
    ;
    const proof_src =
        \\lemma prelude: $ P <-> P $
        \\---------------------------
        \\l1: $ P <-> P $ by biid
        \\
        \\--| @rewrite
        \\lemma sb_local (a: wff): $ sb a P <-> a $
        \\-------------------------------------------
        \\l1: $ sb a P <-> a $ by sb_P_base
        \\
        \\target
        \\------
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

test "compiler rejects lemma names that collide with earlier rules" {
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
        \\l1: $ top $ by top_i []
        \\
        \\lemma first: $ top $
        \\------------------
        \\l1: $ top $ by top_i []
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
    try std.testing.expectError(error.DuplicateRuleName, compiler.check());
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DuplicateRuleName, diag.err);
    try std.testing.expectEqualStrings("first", diag.name.?);
    try std.testing.expect(diag.span != null);
    // The earlier declaration is named too: the theorem, in the `.mm0`.
    const related = diag.relatedSlice();
    try std.testing.expectEqual(@as(usize, 1), related.len);
    try std.testing.expectEqual(.earlier_declaration_here, related[0].label);
    try std.testing.expectEqual(.mm0, related[0].source);
    try std.testing.expectEqualStrings(
        "first",
        mm0_src[related[0].span.start..related[0].span.end],
    );
}

test "compiler rejects theorem names that collide with earlier lemmas" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem helper: $ top $;
    ;
    const proof_src =
        \\lemma helper: $ top $
        \\-------------------
        \\l1: $ top $ by top_i []
        \\
        \\helper
        \\------
        \\l1: $ top $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.DuplicateRuleName, compiler.check());
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DuplicateRuleName, diag.err);
    try std.testing.expectEqualStrings("helper", diag.name.?);
    // The earlier declaration is the lemma, which no `.mm0` shows.
    const related = diag.relatedSlice();
    try std.testing.expectEqual(@as(usize, 1), related.len);
    try std.testing.expectEqual(.proof, related[0].source);
    try std.testing.expectEqual(@as(usize, 6), related[0].span.start);
    try std.testing.expectEqualStrings(
        "helper",
        proof_src[related[0].span.start..related[0].span.end],
    );
}

test "compiler rejects term names that collide with earlier local defs" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem first: $ top $;
        \\term helper: wff;
    ;
    const proof_src =
        \\def helper: wff = $ top $
        \\
        \\first
        \\-----
        \\l1: $ top $ by top_i []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.DuplicateTermName, compiler.check());
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DuplicateTermName, diag.err);
    try std.testing.expectEqualStrings("helper", diag.name.?);
}

test "compiler preserves local lemma diagnostics after check returns" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\lemma helper: $ top $
        \\--------------------
        \\l1: $ top $ by missing_rule []
        \\
        \\target
        \\------
        \\l1: $ top $ by helper []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.UnknownRule, compiler.check());

    var churn_arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer churn_arena.deinit();
    const churn = try churn_arena.allocator().alloc(u8, 4096);
    @memset(churn, 0xaa);

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnknownRule, diag.err);
    try std.testing.expectEqualStrings("helper", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("missing_rule", diag.rule_name.?);
}

test "compiler rejects out-of-order and extra proof blocks" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem first: $ top $;
    ;

    var mismatch = Compiler.initWithProof(std.testing.allocator, mm0_src,
        \\second
        \\------
    );
    try std.testing.expectError(error.TheoremNameMismatch, mismatch.check());

    var extra = Compiler.initWithProof(std.testing.allocator, mm0_src,
        \\first
        \\-----
        \\l1: $ top $ by top_i []
        \\
        \\second
        \\------
    );
    try std.testing.expectError(error.ExtraProofBlock, extra.check());
}

test "compiler accepts trailing local lemmas with no anchor" {
    // A local lemma after the last public block has nothing to anchor to, but
    // it is self-contained; it should be checked/emitted, not rejected.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem first: $ top $;
    ;

    var trailing = Compiler.initWithProof(std.testing.allocator, mm0_src,
        \\first
        \\-----
        \\l1: $ top $ by top_i []
        \\
        \\lemma tail_lemma: $ top $
        \\------------------------
        \\l1: $ top $ by top_i []
    );
    const trailing_mmb = try trailing.compileMmb(std.testing.allocator);
    std.testing.allocator.free(trailing_mmb);

    // A lemmas-only proof against a theorem-free theory is also fine (the
    // embeddable-editor "isolated lemma cell" case).
    const axioms_only =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
    ;
    var solo = Compiler.initWithProof(std.testing.allocator, axioms_only,
        \\lemma solo: $ top $
        \\-------------------
        \\l1: $ top $ by top_i []
    );
    const solo_mmb = try solo.compileMmb(std.testing.allocator);
    std.testing.allocator.free(solo_mmb);
}

test "compiler records proof diagnostics for failing proof lines" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\axiom ax_keep (a b: wff): $ a $ > $ a -> b -> a $;
        \\theorem keep_label (a b: wff): $ a $ > $ a -> b -> a $;
    ;
    const proof_src =
        \\keep_label
        \\----------
        \\l1: $ a -> b -> a $ by ax_keep (a := $ a $, b := $ b $) [missing]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.UnknownLabel, compiler.compileMmb(
        std.testing.allocator,
    ));
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnknownLabel, diag.err);
    try std.testing.expectEqualStrings("keep_label", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("missing", diag.name.?);
    try std.testing.expect(diag.span != null);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diag.source);
}

test "compiler pinpoints wrong reference count at the ref list" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom keep (a: wff): $ a $ > $ a $;
        \\theorem bad_refs (a: wff): $ a $ > $ a $;
    ;
    const proof_src =
        \\bad_refs
        \\--------
        \\l1: $ a $ by keep []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.RefCountMismatch, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.RefCountMismatch, diag.err);
    try std.testing.expectEqualStrings("bad_refs", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("keep", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("[]", proof_src[span.start..span.end]);
}

test "compiler accepts nested rule applications as refs" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\axiom keep: $ top $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [top_i []]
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

const nested_keep_mm0 =
    \\provable sort wff;
    \\term top: wff;
    \\axiom top_i: $ top $;
    \\axiom keep: $ top $ > $ top $;
    \\theorem target: $ top $;
;

/// `keep [keep [... top_i [] ...]]` nested `depth` reference lists deep.
fn nestedKeepProof(allocator: std.mem.Allocator, depth: usize) ![]u8 {
    var text: std.ArrayListUnmanaged(u8) = .empty;
    errdefer text.deinit(allocator);
    try text.appendSlice(allocator, "target\n------\nl1: $ top $ by ");
    for (1..depth) |_| try text.appendSlice(allocator, "keep [");
    try text.appendSlice(allocator, "top_i []");
    try text.appendNTimes(allocator, ']', depth - 1);
    return text.toOwnedSlice(allocator);
}

test "compiler accepts deeply nested rule applications as refs" {
    const proof_src = try nestedKeepProof(std.testing.allocator, 32);
    defer std.testing.allocator.free(proof_src);

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        nested_keep_mm0,
        proof_src,
    );
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, nested_keep_mm0, mmb);
}

test "compiler checks lines whose values double per line" {
    // Line k is `l(k-1) /\ l(k-1)`: 61 shared nodes, 2^60 leaves as a tree.
    // Every per-line walk must see the DAG, not the tree.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _w
        \\provable sort wff;
        \\term an (a b: wff): wff;
        \\infixl an: $/\$ prec 20;
        \\axiom dup (a: wff): $ a $ > $ a /\ a $;
        \\axiom idr (a: wff): $ a $ > $ a $;
        \\theorem th (p: wff): $ p $ > $ p $;
    ;
    var proof: std.ArrayListUnmanaged(u8) = .empty;
    defer proof.deinit(std.testing.allocator);
    try proof.appendSlice(std.testing.allocator, "th\n---\nl1: $ _w $ by dup [#1]\n");
    for (2..61) |k| {
        try proof.print(std.testing.allocator, "l{d}: $ _w $ by dup [l{d}]\n", .{ k, k - 1 });
    }
    try proof.appendSlice(std.testing.allocator, "l0: $ p $ by idr [#1]\n");

    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof.items);
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
}

test "compiler checks named unknowns whose values double per line" {
    // As above, with each line a name the pre-pass solves: a solved value
    // goes into its lines as the shared term it is.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @unknown ?
        \\provable sort wff;
        \\term an (a b: wff): wff;
        \\infixl an: $/\\$ prec 20;
        \\axiom dup (a: wff): $ a $ > $ a /\\ a $;
        \\axiom idr (a: wff): $ a $ > $ a $;
        \\theorem th (p: wff): $ p $ > $ p $;
    ;
    var proof: std.ArrayListUnmanaged(u8) = .empty;
    defer proof.deinit(std.testing.allocator);
    try proof.appendSlice(std.testing.allocator, "th\n---\nl1: $ ?a1 $ by dup [#1]\n");
    for (2..61) |k| {
        try proof.print(std.testing.allocator, "l{d}: $ ?a{d} $ by dup [l{d}]\n", .{ k, k, k - 1 });
    }
    try proof.appendSlice(std.testing.allocator, "l0: $ p $ by idr [#1]\n");

    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof.items);
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
}

/// `ex_elim` may rename the variables bound inside its conclusion `c`.
const bound_unknown_mm0_src =
    \\delimiter $ ( ) $;
    \\--| @unknown ?
    \\provable sort wff;
    \\--| @hole _o
    \\--| @unknown ?o
    \\sort obj;
    \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
    \\term all {x: obj} (p: wff x): wff; prefix all: $A.$ prec 41;
    \\term ex {x: obj} (p: wff x): wff; prefix ex: $E.$ prec 41;
    \\term P (a: obj): wff;
    \\term q: wff;
    \\axiom keep (a: wff): $ a $ > $ a $;
    \\--| @freshen c x
    \\axiom ex_elim {x: obj} (p: wff x) (c: wff): $ E. x p $ > $ A. x (p -> c) $ > $ c $;
    \\theorem t {x: obj}: $ E. x (P x) $ > $ A. x (P x -> q) $ > $ q $;
;

test "compiler checks a named unknown standing for a bound variable" {
    const proof_src =
        \\t
        \\---
        \\l1: $ E. ?oy ?f $ by keep [#1]
        \\l2: $ q $ by ex_elim [l1, #2]
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, bound_unknown_mm0_src, proof_src);
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, bound_unknown_mm0_src, mmb);
}

test "compiler solves named unknowns through a rule with @freshen" {
    // Only `ex_elim`'s premises fix `?oy` and `?f`. `@freshen c x` lets
    // the walk rename inside `c`, which leaves its other arguments exact.
    const proof_src =
        \\t
        \\---
        \\l1: $ E. ?oy ?f $ by ?
        \\l2: $ q $ by ex_elim [l1, #2]
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, bound_unknown_mm0_src, proof_src);
    compiler.allow_search_placeholders = true;
    try compiler.analyze();
    try std.testing.expectEqual(@as(usize, 0), compiler.primaryDiagnostics().len);
    const warnings = compiler.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.OpenGoal, warnings[0].err);
    try std.testing.expectEqualStrings("E. x P x", warnings[0].detail.open_goal.goal.?);
}

test "compiler rejects an anonymous hole where a term takes a bound variable" {
    const proof_src =
        \\t
        \\---
        \\l1: $ E. _o (P x) $ by keep [#1]
        \\l2: $ q $ by ex_elim [l1, #2]
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, bound_unknown_mm0_src, proof_src);
    try std.testing.expectError(error.BoundnessMismatch, compiler.compileMmb(std.testing.allocator));
}

const hidden_bound_mm0_head =
    \\delimiter $ ( ) $;
    \\--| @unknown ?
    \\provable sort wff;
    \\
;

const hidden_bound_mm0_tail =
    \\--| @unknown ?o
    \\sort obj;
    \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
    \\term ex {x: obj} (p: wff x): wff; prefix ex: $E.$ prec 41;
    \\term R (a b: obj): wff;
    \\term q: wff;
    \\def D {.k: obj} (a: obj): wff = $ E. k (R a k) $;
    \\axiom unf (a: obj) {k: obj}: $ D a $ > $ E. k (R a k) $;
    \\axiom use (a b: obj): $ R a b -> q $;
    \\axiom ex_elim {x: obj} (p: wff x) (c: wff): $ E. x p $ > $ p -> c $ > $ c $;
    \\theorem t (a: obj): $ D a $ > $ q $;
;

/// `unf`'s bound `k` faces only named unknowns in `E. ?ox ?f`, and no
/// premise mentions it. `vars` is the `obj` sort's `@vars` line, if any.
fn hiddenBoundMm0(comptime vars: []const u8) []const u8 {
    return hidden_bound_mm0_head ++ vars ++ hidden_bound_mm0_tail;
}

const hidden_bound_proof_src =
    \\t
    \\---
    \\l1: $ E. ?ox ?f $ by unf [#1]
    \\l2: $ ?f -> q $ by use
    \\l3: $ q $ by ex_elim [l1, l2]
;

test "compiler names a bound rule variable only named unknowns face from the @vars pool" {
    const mm0_src = comptime hiddenBoundMm0("--| @vars k m\n");
    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, hidden_bound_proof_src);
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
}

test "compiler leaves a hidden bound rule variable open without an @vars pool" {
    const mm0_src = comptime hiddenBoundMm0("");
    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, hidden_bound_proof_src);
    try std.testing.expectError(error.MissingBinderAssignment, compiler.compileMmb(std.testing.allocator));
}

test "compiler leaves a hidden bound rule variable an argument may depend on open" {
    // `A. x (P x)` and the vacuous `A. k (P x)` both follow from `P x`.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _wff
        \\provable sort wff;
        \\--| @vars k m
        \\sort obj;
        \\term all {x: obj} (p: wff x): wff; prefix all: $A.$ prec 41;
        \\term P (a: obj): wff;
        \\axiom gen {x: obj} (p: wff x): $ p $ > $ A. x p $;
        \\axiom keep (a: wff): $ a $ > $ a $;
        \\theorem t {x: obj}: $ P x $ > $ P x $;
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ _wff $ by gen [#1]
        \\l2: $ P x $ by keep [#1]
    ;
    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof_src);
    try std.testing.expectError(error.MissingBinderAssignment, compiler.compileMmb(std.testing.allocator));
}

test "compiler stops inline proofs nested past its stack guard" {
    // The deepest nesting the parser accepts is deeper than the checker's
    // stack allows in any build mode.
    const proof_src = try nestedKeepProof(
        std.testing.allocator,
        mm0.ProofScript.max_inline_depth,
    );
    defer std.testing.allocator.free(proof_src);

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        nested_keep_mm0,
        proof_src,
    );
    try std.testing.expectError(
        error.CheckStackExhausted,
        compiler.compileMmb(std.testing.allocator),
    );
    const diag = compiler.diagnostics.last_diagnostic orelse
        return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.CheckStackExhausted, diag.err);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expect(std.mem.startsWith(u8, proof_src[span.start..], "keep ["));
}

test "compiler rejects inline proofs nested past the parser's limit" {
    const proof_src = try nestedKeepProof(
        std.testing.allocator,
        mm0.ProofScript.max_inline_depth + 1,
    );
    defer std.testing.allocator.free(proof_src);

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        nested_keep_mm0,
        proof_src,
    );
    try std.testing.expectError(
        error.InlineProofTooDeep,
        compiler.compileMmb(std.testing.allocator),
    );
}

test "compiler accepts inline applications using refs and bindings" {
    const mm0_src =
        \\provable sort wff;
        \\axiom keep (a: wff): $ a $ > $ a $;
        \\theorem target (a: wff): $ a $ > $ a $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ a $ by keep [#1]
        \\l2: $ a $ by keep [keep (a := $ a $) [l1]]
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

test "compiler infers inline application conclusions from refs" {
    const mm0_src =
        \\provable sort wff;
        \\axiom keep (a: wff): $ a $ > $ a $;
        \\theorem target (a: wff): $ a $ > $ a $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ a $ by keep [keep [#1]]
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

test "compiler infers inline child binders through views" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term raw (a: wff): wff;
        \\def surf (a: wff): wff = $ raw a $;
        \\axiom surf_top: $ surf top $;
        \\axiom keep (a: wff): $ a $ > $ a $;
        \\--| @view (a: wff): $ surf a $ > $ raw a $
        \\axiom raw_keep (a: wff): $ raw a $ > $ raw a $;
        \\theorem target: $ raw top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ raw top $ by keep [raw_keep [surf_top []]]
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

test "compiler infers nested transparent view binders" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(
        allocator,
        "pass_nested_transparent_view_infer",
        "mm0",
    );
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "pass_nested_transparent_view_infer",
        "auf",
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try mm0.verifyPair(std.testing.allocator, mm0_src, mmb);
}

test "a view leaves only shares nothing else fixes open" {
    // With no fact cited, a context the view's conclusion splits into shares
    // meets any part of the goal, but only when the shares are all open and
    // mentioned nowhere else, and a unit law lets any context split: a share
    // fixed by a binding or by another place in the conclusion is still
    // compared. The empty context splits only one way.
    const allocator = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort ctx;
        \\term PA: wff;
        \\term PB: wff;
        \\term PP: wff;
        \\term ctx_eq (g h: ctx): wff;
        \\term emp: ctx;
        \\notation emp: ctx = ($_$:max);
        \\--| @acui bag_assoc bag_comm emp _
        \\term join (g h: ctx): ctx;
        \\infixl join: $,$ prec 5;
        \\term hyp (p: wff): ctx;
        \\coercion hyp: wff > ctx;
        \\term nd (g: ctx) (p: wff): wff;
        \\infixl nd: $|-$ prec 0;
        \\term nd2 (g d: ctx) (p: wff): wff;
        \\--| @relation ctx ctx_eq bag_refl bag_trans bag_sym _
        \\axiom bag_refl (g: ctx): $ ctx_eq g g $;
        \\axiom bag_trans (g h i: ctx): $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
        \\axiom bag_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
        \\axiom bag_assoc (g h i: ctx): $ ctx_eq ((g , h) , i) (g , (h , i)) $;
        \\axiom bag_comm (g h: ctx): $ ctx_eq (g , h) (h , g) $;
        \\axiom bag_unit (g: ctx): $ ctx_eq (emp , g) g $;
        \\--| @view (g h: ctx) (p: wff): $ g |- p $ > $ g , h |- p $
        \\axiom wk (g h: ctx) (p: wff): $ g |- p $ > $ g , h |- p $;
        \\--| @view (g h: ctx) (p: wff): $ g |- p $ > $ nd2 (g , h) g p $
        \\axiom wk2 (g h: ctx) (p: wff): $ g |- p $ > $ nd2 (g , h) g p $;
        \\term emp2: ctx;
        \\--| @acui bag2_assoc bag2_comm emp2 _
        \\term join2 (g h: ctx): ctx;
        \\axiom bag2_assoc (g h i: ctx): $ ctx_eq (join2 (join2 g h) i) (join2 g (join2 h i)) $;
        \\axiom bag2_comm (g h: ctx): $ ctx_eq (join2 g h) (join2 h g) $;
        \\--| @view (g h: ctx) (p: wff): $ g |- p $ > $ join2 g h |- p $
        \\axiom wk3 (g h: ctx) (p: wff): $ g |- p $ > $ join2 g h |- p $;
        \\theorem t: $ PP $;
        \\
    ;
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    var parser = MM0Parser.init(mm0_src, arena.allocator());
    var theorem = FrontendExpr.TheoremContext.init(allocator);
    defer theorem.deinit();
    var theorem_vars = std.StringHashMap(*const Expr).init(allocator);
    defer theorem_vars.deinit();
    while (try parser.next()) |stmt| switch (stmt) {
        .assertion => |value| if (std.mem.eql(u8, value.name, "t")) try theorem.seedAssertion(value),
        else => {},
    };

    const Case = struct { rule: []const u8, goal: []const u8, g: ?[]const u8, meets: bool, empty: bool = false };
    const cases = [_]Case{
        .{ .rule = "wk", .goal = " PA |- PP ", .g = null, .meets = true },
        .{ .rule = "wk", .goal = " emp |- PP ", .g = null, .meets = true, .empty = true },
        // `join2` has no unit law: `PA` has no split into two shares.
        .{ .rule = "wk3", .goal = " PA |- PP ", .g = null, .meets = false },
        // `g` is bound, so the bag is matched as before, and `PB , h`
        // has no reading as `PA`.
        .{ .rule = "wk", .goal = " PA |- PP ", .g = " PB |- PP ", .meets = false },
        // `g` is also the second context, which fixes it to `PB`.
        .{ .rule = "wk2", .goal = " nd2 PA PB PP ", .g = null, .meets = false },
    };
    for (cases, 0..) |case, case_idx| {
        errdefer std.debug.print("case {d} ({s} on{s})\n", .{ case_idx, case.rule, case.goal });
        const rule_id = metadata.env.getRuleId(case.rule) orelse return error.MissingRule;
        // No fact is cited, so the view has no premise to match.
        var view = metadata.views.get(rule_id) orelse return error.MissingView;
        view.hyps = &.{};
        const goal = try theorem.internParsedExpr(try parser.parseFormulaText(case.goal, &theorem_vars));
        var bindings = [_]?FrontendExpr.ExprId{ null, null, null };
        // `g`'s value is the context of the sequent `text`.
        if (case.g) |text| {
            const sequent = try theorem.internParsedExpr(try parser.parseFormulaText(text, &theorem_vars));
            bindings[0] = theorem.interner.node(sequent).app.args[0];
        }
        const result = CompilerViews.applyViewBindings(
            allocator,
            &theorem,
            &metadata.env,
            &metadata.registry,
            &view,
            goal,
            &.{},
            &bindings,
            null,
            null,
            null,
            false,
        );
        if (case.meets) {
            try result;
            const empty = theorem.interner.node(goal).app.args[0];
            try std.testing.expectEqual(if (case.empty) empty else null, bindings[1]);
        } else {
            try std.testing.expectError(error.ViewConclusionMismatch, result);
        }
    }
}

fn expectNestedView(
    allocator: std.mem.Allocator,
    with_semantic: bool,
) !void {
    const mm0_src = try readProofCase(
        allocator,
        "pass_nested_transparent_view_infer",
        "mm0",
    );

    var metadata = try processAnnotatedMetadata(allocator, mm0_src);

    var parser = MM0Parser.init(mm0_src, allocator);
    var theorem = FrontendExpr.TheoremContext.init(allocator);
    defer theorem.deinit();
    var theorem_vars = std.StringHashMap(*const Expr).init(allocator);
    defer theorem_vars.deinit();

    const assertion = blk: {
        while (try parser.next()) |stmt| {
            switch (stmt) {
                .assertion => |value| {
                    if (!std.mem.eql(
                        u8,
                        value.name,
                        "pass_nested_transparent_view_infer",
                    )) continue;
                    try theorem.seedAssertion(value);
                    for (value.arg_names, value.arg_exprs) |name, expr| {
                        if (name) |actual_name| {
                            try theorem_vars.put(actual_name, expr);
                        }
                    }
                    break :blk value;
                },
                else => {},
            }
        }
        return error.MissingAssertion;
    };
    _ = assertion;

    const view_rule = metadata.env.getRuleId("sep_elim") orelse {
        return error.MissingRule;
    };
    const view = metadata.views.get(view_rule) orelse {
        return error.MissingView;
    };
    const parsed_line = try parser.parseFormulaText(
        " im (outer a b x y) (body (opair x y) a b) ",
        &theorem_vars,
    );
    const line_expr = try theorem.internParsedExpr(parsed_line);
    const partial_bindings = try allocator.alloc(?FrontendExpr.ExprId, 5);
    defer allocator.free(partial_bindings);
    @memset(partial_bindings, null);

    if (with_semantic) {
        try CompilerViews.applyViewBindings(
            allocator,
            &theorem,
            &metadata.env,
            &metadata.registry,
            &view,
            line_expr,
            &.{},
            partial_bindings,
            null,
            null,
            null,
            false,
        );
        // Success here means the view/recover pipeline carried enough
        // symbolic state to accept the nested hidden-dummy match. The full
        // compiler test above finalizes that state through MMB emission.
    } else {
        var def_ops = DefOps.Context.initWithRegistry(
            allocator,
            &theorem,
            &metadata.env,
            &metadata.registry,
        );
        defer def_ops.deinit();
        var seeds = [_]DefOps.BindingSeed{
            .none,
            .none,
            .none,
            .none,
            .none,
        };
        var session = try def_ops.beginRuleMatch(view.arg_infos, &seeds);
        defer session.deinit();
        try std.testing.expect(try session.matchModuloRewrites(
            view.concl,
            line_expr,
        ));

        const bad_line = try parser.parseFormulaText(
            " im (mem (opair x y) (carrier a b)) " ++
                "(body (opair x y) a b) ",
            &theorem_vars,
        );
        const bad_expr = try theorem.internParsedExpr(bad_line);
        var bad_session = try def_ops.beginRuleMatch(view.arg_infos, &seeds);
        defer bad_session.deinit();
        try std.testing.expect(!try bad_session.matchModuloRewrites(
            view.concl,
            bad_expr,
        ));
    }
}

test "nested view matching rejects non-separation actual" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try expectNestedView(arena.allocator(), false);
}

test "nested view matching preserves hidden dummy witnesses" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try expectNestedView(arena.allocator(), true);
}

test "nested transparent view proof case keeps binders omitted" {
    const allocator = std.testing.allocator;
    const proof = try readProofCase(
        allocator,
        "pass_nested_transparent_view_infer",
        "auf",
    );
    defer allocator.free(proof);

    const line_formula =
        "l1: $ im (outer a b x y) (body (opair x y) a b) $";
    const start = std.mem.indexOf(u8, proof, line_formula) orelse {
        return error.ExpectedNeedle;
    };
    const rest = proof[start..];
    const line_end = std.mem.indexOfScalar(u8, rest, '\n') orelse rest.len;
    const line = rest[0..line_end];
    try std.testing.expect(std.mem.containsAtLeast(
        u8,
        line,
        1,
        "by sep_elim",
    ));
    try std.testing.expect(!std.mem.containsAtLeast(u8, line, 1, ":="));
}

test "euclid ex_elim infers symbolic view witness" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(allocator, "euclid", "mm0");
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(allocator, "euclid", "auf");
    defer allocator.free(proof_src);

    const witness_free_application = "by ex_elim [#1, l2]";
    try std.testing.expect(std.mem.containsAtLeast(
        u8,
        proof_src,
        1,
        witness_free_application,
    ));
    try std.testing.expect(!std.mem.containsAtLeast(
        u8,
        proof_src,
        1,
        "by ex_elim (x := $ k $) [#1, l2]",
    ));

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);
    try mm0.verifyPair(allocator, mm0_src, mmb);
}

// This proof needs the structural solver to keep symbolic view seeds
// available while @recover derives the rule-side witness.
// A view-bindings-only snapshot loses the hidden hole inside `P x`.
//
// The full integration suite also covers this case, but keeping it here makes
// the symbolic @recover requirement visible next to the binder-inference
// regression test.
test "structural view recover uses symbolic snapshot" {
    const allocator = std.testing.allocator;
    const stem = "pass_view_acui_joint_cover";
    const mm0_src = try readProofCase(allocator, stem, "mm0");
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(allocator, stem, "auf");
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb = try compiler.compileMmb(allocator);
    defer allocator.free(mmb);
    try mm0.verifyPair(allocator, mm0_src, mmb);
}

test "compiler does not treat hidden applications as proof labels" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\axiom keep: $ top $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [top_i []]
        \\top_i: $ top $ by top_i []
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

test "compiler cannot reference hidden applications by rule name" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\axiom keep: $ top $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [top_i []]
        \\l2: $ top $ by keep [top_i]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.UnknownLabel, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnknownLabel, diag.err);
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l2", diag.line_label.?);
    try std.testing.expectEqualStrings("top_i", diag.name.?);
}

test "compiler pinpoints unknown nested rule applications" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom keep: $ top $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [missing_rule []]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.UnknownRule, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnknownRule, diag.err);
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("missing_rule", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "missing_rule",
        proof_src[span.start..span.end],
    );
}

test "compiler pinpoints nested application ref-count mismatches" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom keep: $ top $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [keep []]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.RefCountMismatch, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.RefCountMismatch, diag.err);
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("keep", diag.rule_name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("[]", proof_src[span.start..span.end]);
}

test "compiler pinpoints missing nested application bindings" {
    const mm0_src =
        \\provable sort wff;
        \\axiom need_b (a b: wff): $ a $;
        \\axiom keep (a: wff): $ a $ > $ a $;
        \\theorem target (a b: wff): $ a $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ a $ by keep [need_b (a := $ a $) []]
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
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("need_b", diag.rule_name.?);
    try std.testing.expectEqualStrings("b", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "(a := $ a $)",
        proof_src[span.start..span.end],
    );
}

test "compiler reports child applications rejected by parent hypotheses" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term bot: wff;
        \\axiom top_i: $ top $;
        \\axiom need_bot: $ bot $ > $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by need_bot [top_i []]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try std.testing.expectError(error.HypothesisMismatch, compiler.compileMmb(
        std.testing.allocator,
    ));

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.HypothesisMismatch, diag.err);
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("need_bot", diag.rule_name.?);
    try std.testing.expectEqualStrings("top_i", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("top_i []", proof_src[span.start..span.end]);
}

test "compiler pinpoints nested binding validation failures" {
    const mm0_src =
        \\sort obj;
        \\provable sort wff;
        \\term top: wff;
        \\axiom keep: $ top $ > $ top $;
        \\axiom use_obj (x: obj): $ top $;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by keep [use_obj (x := $ top $) []]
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
    try std.testing.expectEqual(error.SortMismatch, diag.err);
    try std.testing.expectEqual(.parse_binding, diag.kind);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticPhase.parse,
        diag.phase.?,
    );
    try std.testing.expectEqualStrings("target", diag.theorem_name.?);
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("use_obj", diag.rule_name.?);
    try std.testing.expectEqualStrings("x", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "$ top $",
        proof_src[span.start..span.end],
    );
}
