const helpers = @import("./helpers.zig");
const std = helpers.std;
const mm0 = helpers.mm0;
const Compiler = helpers.Compiler;
const FrontendExpr = helpers.FrontendExpr;
const Expr = helpers.Expr;
const MM0Parser = helpers.MM0Parser;
const CompilerViews = helpers.CompilerViews;

test "compiler primary diagnostic overflow records omitted summary" {
    var compiler = Compiler.init(std.testing.allocator, "");
    for (0..Compiler.max_primary_diagnostics + 7) |_| {
        compiler.addPrimaryDiagnostic(.{
            .kind = .generic,
            .err = error.UnknownTerm,
            .source = .mm0,
        });
    }

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(
        Compiler.max_primary_diagnostics,
        diags.len,
    );
    const omitted = compiler.omittedPrimaryDiagnostic(.mm0) orelse {
        return error.ExpectedDiagnostic;
    };
    try std.testing.expectEqual(.omitted_diagnostics, omitted.kind);
    switch (omitted.detail) {
        .omitted_diagnostics => |info| {
            try std.testing.expectEqual(@as(usize, 7), info.count);
        },
        else => return error.ExpectedDiagnosticDetail,
    }
    try std.testing.expect(compiler.omittedPrimaryDiagnostic(.proof) == null);
}

test "a line admitted with sorry! is reported however many warnings come before it" {
    const unused = "axiom a{d} (a b: wff): $ a $ > $ a $;\n";
    var mm0_src: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer mm0_src.deinit();
    try mm0_src.writer.writeAll("provable sort wff;\nterm P: wff;\n");
    for (0..Compiler.max_warnings + 7) |i| try mm0_src.writer.print(unused, .{i});
    try mm0_src.writer.writeAll("theorem t: $ P $;\n");

    var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src.written(), "t\n---\nl1: $ P $ by sorry!\n");
    std.testing.allocator.free(try compiler.compileMmb(std.testing.allocator));
    const warnings = compiler.warningDiagnostics();
    try std.testing.expectEqual(Compiler.max_warnings + 1, warnings.len);
    try std.testing.expectEqual(error.SorryLine, warnings[warnings.len - 1].err);
    try std.testing.expectEqual(7, compiler.diagnostics.dropped_warning_count);
}

test "compiler analyze mm0 collects multiple statement diagnostics" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @fallback missing
        \\axiom bad: $ top $;
        \\--| @fallback still_missing
        \\axiom still_bad: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expect(compiler.diagnostics.last_diagnostic == null);

    try std.testing.expectEqual(error.UnknownFallbackRule, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
    try std.testing.expectEqual(error.UnknownFallbackRule, diags[1].err);
    try std.testing.expectEqualStrings("still_bad", diags[1].name.?);
}

test "compiler analyze mm0 suppresses fallback follow-on diagnostics" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @fallback missing
        \\axiom bad: $ top $;
        \\--| @fallback bad
        \\axiom dependent: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.UnknownFallbackRule, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
}

test "compiler analyze mm0 recovers after malformed statements" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom bad $ top $;
        \\--| @fallback missing
        \\axiom still_bad: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);

    try std.testing.expectEqual(error.UnexpectedChar, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
    try std.testing.expectEqual(error.UnknownFallbackRule, diags[1].err);
    try std.testing.expectEqualStrings("still_bad", diags[1].name.?);
}

test "compiler analyze mm0 rejects a tab outside a comment" {
    const mm0_src =
        "provable sort wff;\n" ++
        "--\ta tab in a comment is fine\n" ++
        "term top: wff;\n" ++
        "axiom bad:\t$ top $;\n" ++
        "axiom still_bad: $ top $;\n" ++
        "--| @fallback missing\n" ++
        "axiom worse: $ top $;\n";

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqual(error.IllegalWhitespace, diags[0].err);
    try std.testing.expectEqualStrings("\t", mm0_src[diags[0].span.?.start..diags[0].span.?.end]);
    try std.testing.expectEqual(error.UnknownFallbackRule, diags[1].err);
    try std.testing.expectEqualStrings("worse", diags[1].name.?);
}

test "compiler analyze mm0 skips only the statement a tab rejects" {
    const mm0_src =
        "provable sort wff;\n" ++
        "term\tP: wff;\n" ++
        "term Q: wff;\n" ++
        "term sbbi (a b: wff): wff;\n" ++
        "def pp: wff = $ P $;\n" ++
        "def qq: wff = $ Q $;\n";

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqual(error.IllegalWhitespace, diags[0].err);
    try std.testing.expectEqualStrings("\t", mm0_src[diags[0].span.?.start..diags[0].span.?.end]);
    try std.testing.expectEqual(error.UnknownMathToken, diags[1].err);
    try std.testing.expectEqualStrings("pp", diags[1].name.?);
}

test "compiler analyze mm0 rejects a NUL even in a comment" {
    const mm0_src =
        "provable sort wff;\n" ++
        "-- a NUL \x00 in a comment\n" ++
        "term top: wff;\n";

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.NullCharacter, diags[0].err);
    try std.testing.expectEqualStrings("\x00", mm0_src[diags[0].span.?.start..diags[0].span.?.end]);
}

test "compiler analyze mm0 accepts a tab in a @view annotation" {
    const mm0_src =
        "provable sort wff;\n" ++
        "term imp (a b: wff): wff;\n" ++
        "--| @view (a b:\twff): $ imp a b $ > $ a $ > $ b $\n" ++
        "axiom mp (a b: wff): $ imp a b $ > $ a $ > $ b $;\n";

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();
    try std.testing.expectEqual(@as(usize, 0), compiler.primaryDiagnostics().len);
}

test "compiler analyze mm0 discards annotations from malformed statements" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @fallback missing
        \\axiom bad $ top $;
        \\axiom good: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.UnexpectedChar, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
}

test "compiler analyze mm0 records unknown-annotation warning" {
    const mm0_src =
        \\provable sort wff;
        \\--| @bogus hello
        \\term top: wff;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    try std.testing.expectEqual(
        @as(usize, 0),
        compiler.primaryDiagnostics().len,
    );
    const warnings = compiler.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.UnknownAnnotation, warnings[0].err);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticSeverity.warning,
        warnings[0].severity,
    );
    try std.testing.expectEqualStrings("top", warnings[0].name.?);
    const span = warnings[0].span orelse return error.ExpectedSpan;
    try std.testing.expectEqualStrings(
        "@bogus hello",
        mm0_src[span.start..span.end],
    );
}

test "compiler analyze mm0 ignores semicolons in comments" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom bad $ top $
        \\-- comment ; not a boundary
        \\;
        \\--| @fallback missing
        \\axiom still_bad: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqual(error.UnexpectedChar, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
    try std.testing.expectEqual(error.UnknownFallbackRule, diags[1].err);
    try std.testing.expectEqualStrings("still_bad", diags[1].name.?);
}

test "compiler analyze with proof collects multiple block diagnostics" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad_one: $ top $;
        \\theorem bad_two: $ top $;
    ;
    const proof_src =
        \\bad_one
        \\-------
        \\l1: $ top $ by missing_one []
        \\
        \\bad_two
        \\-------
        \\l1: $ top $ by missing_two []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expect(compiler.diagnostics.last_diagnostic == null);

    try std.testing.expectEqual(error.UnknownRule, diags[0].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diags[0].source);
    try std.testing.expectEqualStrings("bad_one", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.proof, diags[1].source);
    try std.testing.expectEqualStrings("bad_two", diags[1].theorem_name.?);
}

test "compiler analyze keeps a theorem or lemma whose proof fails in scope" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term bot: wff;
        \\theorem broken: $ top $;
        \\theorem uses: $ top $;
        \\theorem misuses: $ bot $;
        \\theorem uses_lemma: $ top $;
        \\theorem misuses_lemma: $ bot $;
    ;
    const proof_src =
        \\broken
        \\------
        \\l1: $ top $ by missing []
        \\
        \\uses
        \\----
        \\l1: $ top $ by broken []
        \\
        \\misuses
        \\-------
        \\l1: $ bot $ by broken []
        \\
        \\lemma helper: $ top $
        \\--------------------
        \\l1: $ top $ by missing_helper []
        \\
        \\uses_lemma
        \\----------
        \\l1: $ top $ by helper []
        \\
        \\misuses_lemma
        \\-------------
        \\l1: $ bot $ by helper []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    // Each failed proof reports its own error. A line citing one is
    // checked against its statement: `uses` and `uses_lemma` pass, and
    // `misuses` and `misuses_lemma` fail on their own account.
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 4), diags.len);
    try std.testing.expectEqual(error.UnknownRule, diags[0].err);
    try std.testing.expectEqualStrings("broken", diags[0].theorem_name.?);
    try std.testing.expect(diags[1].err != error.UnknownRule);
    try std.testing.expectEqualStrings("misuses", diags[1].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[2].err);
    try std.testing.expectEqualStrings("helper", diags[2].theorem_name.?);
    try std.testing.expect(diags[3].err != error.UnknownRule);
    try std.testing.expectEqualStrings("misuses_lemma", diags[3].theorem_name.?);
}

test "compiler analyze leaves no unit law behind for a rejected declaration" {
    // `bad` has the shape of `join`'s left unit law but is rejected as
    // `meet`'s associativity law. It has no directives, so analysis keeps
    // no registry snapshot for it: had it been noted as `join`'s unit law
    // before the rejection, `filler` would inherit its rule id and `cunit`
    // would read as a second unit law for that side.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort ctx;
        \\term ceq (g h: ctx): wff;
        \\term emp: ctx;
        \\--| @relation ctx ceq crefl ctrans csym _
        \\axiom crefl (g: ctx): $ ceq g g $;
        \\axiom ctrans (g h i: ctx): $ ceq g h $ > $ ceq h i $ > $ ceq g i $;
        \\axiom csym (g h: ctx): $ ceq g h $ > $ ceq h g $;
        \\--| @acui cassoc _ emp
        \\term join (g h: ctx): ctx;
        \\--| @acui bad _ emp
        \\term meet (g h: ctx): ctx;
        \\axiom cassoc (g h i: ctx):
        \\  $ ceq (join (join g h) i) (join g (join h i)) $;
        \\axiom bad (g: ctx): $ ceq (join emp g) g $;
        \\axiom filler (g: ctx): $ ceq g g $;
        \\axiom cunit (g: ctx): $ ceq (join emp g) g $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyze();

    for (compiler.primaryDiagnostics()) |diag| {
        try std.testing.expect(diag.err != error.AmbiguousStructuralUnitRule);
    }
    try std.testing.expectEqual(
        error.AcuiAssocShape,
        compiler.primaryDiagnostics()[0].err,
    );
}

test "compiler analyze with proof recovers after failing lemma blocks" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\lemma helper: $ top $
        \\--------------------
        \\l1: $ top $ by missing_helper []
        \\
        \\target
        \\------
        \\l1: $ top $ by missing_target []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);

    try std.testing.expectEqual(error.UnknownRule, diags[0].err);
    try std.testing.expectEqualStrings("helper", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("target", diags[1].theorem_name.?);
}

test "compiler analyze reads lines with holes that use a rejected term" {
    // The term is not registered, but the line still parses with it, and
    // the pass over the proof's unknowns reads its arguments.
    const theory =
        \\delimiter $ ( ) $;
        \\--| @hole _w
        \\--| @unknown ?
        \\provable sort wff;
        \\axiom ax (a: wff): $ a $;
        \\
    ;
    const theorem = "theorem t {x: wff} (a: wff): $ a $;\n";
    const annotation = "--| @acui a b c d e f\n";
    const proof =
        \\t
        \\---
        \\l1: $ both x ?y $ by ax
        \\l2: $ a $ by ax
    ;
    for ([_][2][]const u8{
        .{ theory ++ annotation ++ "term both {a: wff} (b: wff): wff;\n" ++ theorem, proof },
        .{ theory ++ theorem, annotation ++ "def both {a: wff} (b: wff): wff = $ b $\n\n" ++ proof },
        // Its value depends on `x`, which its type does not say.
        .{ theory ++ theorem, "def both {x: wff} (b: wff): wff = $ x $\n\n" ++ proof },
    }) |case| {
        var compiler = Compiler.initWithProof(std.testing.allocator, case[0], case[1]);
        try compiler.analyze();
        const diags = compiler.primaryDiagnostics();
        try std.testing.expect(diags.len != 0);
        try std.testing.expectEqualStrings("both", diags[0].name orelse diags[0].theorem_name.?);
    }
}

test "compiler analyze drops a failed lemma's partial annotations" {
    // `bad` registers its @rewrite before its @view fails. The rewrite must
    // not survive under the freed rule id, which `next` takes over, or `t`
    // would check through it.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\term iff (a b: wff): wff; infixr iff: $<->$ prec 20;
        \\term top: wff;
        \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
        \\axiom iff_refl (a: wff): $ a <-> a $;
        \\axiom iff_trans (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
        \\axiom iff_sym (a b: wff): $ a <-> b $ > $ b <-> a $;
        \\axiom iff_mp (a b: wff): $ a <-> b $ > $ a $ > $ b $;
        \\--| @congr
        \\axiom imp_congr (a b c d: wff):
        \\  $ a <-> b $ > $ c <-> d $ > $ (a -> c) <-> (b -> d) $;
        \\axiom imp_top (a: wff): $ (a -> top) <-> top $;
        \\axiom id (a: wff): $ a -> a $;
        \\theorem t (b: wff): $ top $ > $ b -> top $;
    ;
    const proof_src =
        \\--| @rewrite
        \\--| @view (a: wff): $ zzz $
        \\lemma bad (a: wff): $ (a -> top) <-> top $
        \\---
        \\l1: $ (a -> top) <-> top $ by imp_top
        \\
        \\lemma next (a: wff): $ a -> a $
        \\---
        \\l1: $ a -> a $ by id
        \\
        \\t
        \\---
        \\l1: $ top <-> top $ by iff_refl
        \\l2: $ b -> top $ by iff_mp [l1, #1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqualStrings("bad", diags[0].theorem_name.?);
    try std.testing.expectEqualStrings("t", diags[1].theorem_name.?);
}

test "compiler analyze with proof recovers after malformed theorem blocks" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad_parse: $ top $;
        \\theorem later_bad: $ top $;
    ;
    const proof_src =
        \\bad_parse
        \\---------
        \\l1: $ top $ by [#1]
        \\
        \\later_bad
        \\---------
        \\l1: $ top $ by missing_rule []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);

    try std.testing.expectEqual(error.ExpectedIdentifier, diags[0].err);
    try std.testing.expectEqualStrings("bad_parse", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("later_bad", diags[1].theorem_name.?);
}

test "compiler analyze with proof recovers to later lemmas with binders" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\target
        \\------
        \\l1: $ top $ by [#1]
        \\
        \\lemma helper (a: wff): $ a $
        \\--------------------------
        \\l1: $ a $ by missing_helper [#1]
        \\
        \\target
        \\------
        \\l1: $ top $ by missing_target []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    // The lenient parse keeps the first `target` block as THE proof of
    // `target`: its broken line is reported in place and ends the block,
    // which leaves `target` proved, so the trailing duplicate block is
    // extra. The lemma in between is still processed.
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 3), diags.len);

    try std.testing.expectEqual(error.ExpectedIdentifier, diags[0].err);
    try std.testing.expectEqualStrings("target", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("helper", diags[1].theorem_name.?);
    try std.testing.expectEqual(error.ExtraProofBlock, diags[2].err);
    try std.testing.expectEqualStrings("target", diags[2].block_name.?);
}

// #156, editor semantics: with placeholders tolerated, a broken proof line
// reports the parse failure the strict parse would have raised (same error,
// pinpointed span) and stops the block there — like a placeholder line — so
// the theorem still enters the environment and its dependents stay quiet.
test "compiler analyze in editor mode contains a broken proof line" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem t: $ top $;
        \\theorem u: $ top $;
    ;
    const proof_src =
        \\t
        \\----
        \\l1: $ top $ by [#1]
        \\
        \\u
        \\----
        \\l1: $ top $ by t []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    compiler.allow_search_placeholders = true;
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.ExpectedIdentifier, diags[0].err);
    try std.testing.expectEqualStrings("t", diags[0].theorem_name.?);
    try std.testing.expectEqualStrings("l1", diags[0].line_label.?);
    // Pinned to where the line stopped parsing.
    try std.testing.expectEqualStrings(
        "[",
        proof_src[diags[0].span.?.start..diags[0].span.?.end],
    );
}

test "compiler analyze with proof ignores stray proof-line comments" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad_parse: $ top $;
        \\theorem later_bad: $ top $;
    ;
    const proof_src =
        \\bad_parse
        \\---------
        \\l1: $ top $ by [#1]
        \\l2 -- stray comment on a broken proof line
        \\
        \\later_bad
        \\---------
        \\l1: $ top $ by missing_rule []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);

    try std.testing.expectEqual(error.ExpectedIdentifier, diags[0].err);
    try std.testing.expectEqualStrings("bad_parse", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("later_bad", diags[1].theorem_name.?);
}

test "compiler analyze with proof ignores bare identifier fragments" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad_parse: $ top $;
        \\theorem later_bad: $ top $;
    ;
    const proof_src =
        \\bad_parse
        \\---------
        \\l1: $ top $ by [#1]
        \\l2
        \\
        \\later_bad
        \\---------
        \\l1: $ top $ by missing_rule []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);

    try std.testing.expectEqual(error.ExpectedIdentifier, diags[0].err);
    try std.testing.expectEqualStrings("bad_parse", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("later_bad", diags[1].theorem_name.?);
}

test "compiler analyze with proof recovers after malformed lemma blocks" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem target: $ top $;
    ;
    const proof_src =
        \\lemma helper: $ top $
        \\--------------------
        \\l1: $ top $ by [#1]
        \\
        \\target
        \\------
        \\l1: $ top $ by missing_target []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);

    try std.testing.expectEqual(error.ExpectedIdentifier, diags[0].err);
    try std.testing.expectEqualStrings("helper", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("target", diags[1].theorem_name.?);
}

test "compiler analyze mm0 suppresses blocked sort follow-ons" {
    const mm0_src =
        \\provable sort wff;
        \\--| @vars x
        \\strict sort nat;
        \\term zero: nat;
        \\sort obj;
        \\term id: obj;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.VarsStrictSort, diags[0].err);
    try std.testing.expectEqualStrings("nat", diags[0].name.?);
}

test "compiler rejects @vars tokens that conflict with hole syntax" {
    const mm0_src =
        \\--| @vars _wff
        \\--| @hole _wff
        \\provable sort wff;
        \\term top: wff;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler rejects theorem binders that conflict with hole syntax" {
    const mm0_src =
        \\--| @hole _wff
        \\provable sort wff;
        \\theorem bad (_wff: wff): $ _wff $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler rejects term names that conflict with hole syntax" {
    const mm0_src =
        \\--| @hole _wff
        \\provable sort wff;
        \\term _wff: wff;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler rejects notation tokens that conflict with hole syntax" {
    const mm0_src =
        \\--| @hole _wff
        \\provable sort wff;
        \\term top: wff;
        \\prefix top: $_wff$ prec 10;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler rejects bare notation markers with hole syntax" {
    const mm0_src =
        \\--| @hole _wff
        \\provable sort wff;
        \\notation "_wff";
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler rejects general notation tokens with hole syntax" {
    const mm0_src =
        \\--| @hole _wff
        \\provable sort wff;
        \\term box (a: wff): wff;
        \\notation box (a: wff): wff = ($_wff$:10) a;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler rejects sorts that make existing tokens into holes" {
    const mm0_src =
        \\sort base;
        \\term _wff: base;
        \\--| @hole _wff
        \\provable sort wff;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler permits underscore sort-like tokens without @hole" {
    const mm0_src =
        \\provable sort wff;
        \\term _wff: wff;
        \\theorem ok: $ _wff $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();
}

test "compiler accepts custom proof hole tokens" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole HOLE
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_i: $ top $;
        \\theorem ok: $ top $;
    ;
    const proof_src =
        \\ok
        \\---
        \\l1: $ HOLE $ by top_i []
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

test "compiler rejects duplicate hole annotations on one sort" {
    const mm0_src =
        \\--| @hole _wff
        \\--| @hole HOLE
        \\provable sort wff;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.DuplicateHoleAnnotation, diags[0].err);
}

test "compiler rejects duplicate hole tokens across sorts" {
    const mm0_src =
        \\--| @hole _hole
        \\provable sort wff;
        \\--| @hole _hole
        \\sort obj;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.DuplicateHoleToken, diags[0].err);
}

test "compiler rejects @vars tokens registered after hole tokens" {
    const mm0_src =
        \\--| @hole _wff
        \\provable sort wff;
        \\--| @vars _wff
        \\sort obj;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.HoleTokenNameCollision, diags[0].err);
}

test "compiler analyze mm0 suppresses blocked term follow-ons" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort nat;
        \\--| @conversion
        \\term bad: nat;
        \\def alias: nat = $ bad $;
        \\term good: nat;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.analyzeMm0();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.InvalidConversionAnnotation, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
}

test "compiler analyze with proof suppresses blocked theorem follow-ons" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad: $ top $;
        \\theorem blocked: $ top $;
        \\theorem later_bad: $ top $;
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ top $ by missing []
        \\
        \\blocked
        \\-------
        \\l1: $ top $ by bad []
        \\
        \\later_bad
        \\---------
        \\l1: $ top $ by missing_again []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqual(error.UnknownRule, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("later_bad", diags[1].theorem_name.?);
}

test "compiler analyze with proof suppresses missing blocks after eof parse failure" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad_rule: $ top $;
        \\theorem bad_parse: $ top $;
        \\theorem blocked_after_eof: $ top $;
    ;
    // The second block's failure is at the HEADER level (no underline, and
    // EOF right after): line-level breakage no longer aborts the stream
    // under the lenient parse, but an unrecoverable header failure still
    // must suppress the missing-block cascade for the theorems behind it.
    const proof_src =
        \\bad_rule
        \\--------
        \\l1: $ top $ by missing []
        \\
        \\bad_parse
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqual(error.UnknownRule, diags[0].err);
    try std.testing.expectEqualStrings("bad_rule", diags[0].theorem_name.?);
    try std.testing.expectEqual(error.ExpectedBlockUnderline, diags[1].err);
    try std.testing.expectEqualStrings("bad_parse", diags[1].theorem_name.?);
}

test "compiler analyze with proof stops after unrecoverable mm0 parse failure" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\theorem bad: $ top $
    ;
    const proof_src =
        \\bad
        \\---
        \\l1: $ top $ by keep []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.UnexpectedChar, diags[0].err);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticSource.mm0,
        diags[0].source,
    );
}

test "compiler analyze with proof suppresses malformed blocks for blocked theorems" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src =
        \\provable sort wff;
        \\--| @conversion
        \\term bad: wff;
        \\term good: wff;
        \\theorem blocked: $ bad $;
        \\theorem later: $ good $;
    ;
    const proof_src =
        \\blocked
        \\-------
        \\l1: $ bad $ by [#1]
        \\
        \\later
        \\-----
        \\l1: $ good $ by missing_rule []
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqual(error.InvalidConversionAnnotation, diags[0].err);
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticSource.proof,
        diags[1].source,
    );
    try std.testing.expectEqualStrings("later", diags[1].theorem_name.?);
}

test "compiler analyze with proof ignores malformed blocks for blocked trailing theorems" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src =
        \\provable sort wff;
        \\--| @conversion
        \\term bad: wff;
        \\theorem blocked: $ bad $;
    ;
    const proof_src =
        \\blocked
        \\-------
        \\l1: $ bad $ by [#1]
    ;

    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();

    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.InvalidConversionAnnotation, diags[0].err);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticSource.mm0,
        diags[0].source,
    );
    try std.testing.expectEqualStrings("bad", diags[0].name.?);
}

test "runtime locale switch renders the German catalogue" {
    mm0.setCompilerLang(.de);
    defer mm0.setCompilerLang(.en);

    try std.testing.expectEqualStrings(
        "dem Compiler ist der Speicher ausgegangen",
        mm0.compilerErrorSummary(error.OutOfMemory),
    );

    var buf: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer buf.deinit();
    const writer = &buf.writer;
    try mm0.renderCompilerNoteMessage(writer, .{
        .assignment_parses_as_sort = .{
            .actual_sort = "wff",
            .expected_sort = "nat",
        },
    });
    try std.testing.expectEqualStrings(
        "die Zuweisung parst, aber mit Sorte 'wff'; " ++
            "dieser Binder erwartet Sorte 'nat'",
        buf.written(),
    );
}

test "locale names parse and unknown names are rejected" {
    try std.testing.expectEqual(mm0.CompilerLang.en, mm0.parseCompilerLang("en").?);
    try std.testing.expectEqual(mm0.CompilerLang.de, mm0.parseCompilerLang("de").?);
    try std.testing.expectEqual(@as(?mm0.CompilerLang, null), mm0.parseCompilerLang("xx"));
}

// The residual-completion fixtures cannot observe the subtraction semantics
// end-to-end (the structural tier rescues a failed view match), so the
// operation is locked here directly.
test "subtractMembers: multiset order, duplicates, set semantics, strictness" {
    var arena_state = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    const allocator = arena_state.allocator();

    const mm0_src =
        "provable sort wff; term PA: wff; term PB: wff; term PC: wff;";
    var parser = MM0Parser.init(mm0_src, allocator);
    var theorem = FrontendExpr.TheoremContext.init(allocator);
    defer theorem.deinit();
    var theorem_vars = std.StringHashMap(*const Expr).init(allocator);
    defer theorem_vars.deinit();
    while (try parser.next()) |_| {}

    const pa = try theorem.internParsedExpr(
        try parser.parseFormulaText(" PA ", &theorem_vars),
    );
    const pb = try theorem.internParsedExpr(
        try parser.parseFormulaText(" PB ", &theorem_vars),
    );
    const pc = try theorem.internParsedExpr(
        try parser.parseFormulaText(" PC ", &theorem_vars),
    );
    const Subtract = CompilerViews.subtractMembers;

    // Multiset subtraction preserves the order of the remaining items —
    // an order-scrambling removal breaks noncommutative (AU) combiners.
    {
        var residual = (try Subtract(
            allocator,
            &theorem,
            &.{ pa, pb, pc },
            &.{pa},
            false,
            true,
        )).?;
        defer residual.deinit(allocator);
        try std.testing.expectEqualSlices(
            FrontendExpr.ExprId,
            &.{ pb, pc },
            residual.items,
        );
    }
    // Duplicates around the removal boundary: exactly one (the first)
    // occurrence is removed and the rest keep their positions.
    {
        var residual = (try Subtract(
            allocator,
            &theorem,
            &.{ pa, pb, pa, pc },
            &.{pa},
            false,
            true,
        )).?;
        defer residual.deinit(allocator);
        try std.testing.expectEqualSlices(
            FrontendExpr.ExprId,
            &.{ pb, pa, pc },
            residual.items,
        );
    }
    // Multiset counting: one occurrence per covered occurrence, so a
    // duplicated goal member survives a single subtraction (set-diff would
    // wrongly drop both).
    {
        var residual = (try Subtract(
            allocator,
            &theorem,
            &.{ pa, pa, pb },
            &.{pa},
            false,
            true,
        )).?;
        defer residual.deinit(allocator);
        try std.testing.expectEqualSlices(
            FrontendExpr.ExprId,
            &.{ pa, pb },
            residual.items,
        );
    }
    // Set semantics (idempotent combiners): a covered member absorbs every
    // equal occurrence.
    {
        var residual = (try Subtract(
            allocator,
            &theorem,
            &.{ pa, pb, pa },
            &.{pa},
            true,
            true,
        )).?;
        defer residual.deinit(allocator);
        try std.testing.expectEqualSlices(
            FrontendExpr.ExprId,
            &.{pb},
            residual.items,
        );
    }
    // Strict subtraction: a covered member with no occurrence means no
    // residual exists, in both semantics.
    try std.testing.expectEqual(
        @as(?std.ArrayListUnmanaged(FrontendExpr.ExprId), null),
        try Subtract(allocator, &theorem, &.{pa}, &.{pb}, false, true),
    );
    try std.testing.expectEqual(
        @as(?std.ArrayListUnmanaged(FrontendExpr.ExprId), null),
        try Subtract(allocator, &theorem, &.{pa}, &.{pb}, true, true),
    );
    // Non-strict subtraction skips missing covered members.
    {
        var residual = (try Subtract(
            allocator,
            &theorem,
            &.{pa},
            &.{pb},
            false,
            false,
        )).?;
        defer residual.deinit(allocator);
        try std.testing.expectEqualSlices(
            FrontendExpr.ExprId,
            &.{pa},
            residual.items,
        );
    }
}

test "a check keeps no inline conclusion from an aborted fallback attempt" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term bot: wff;
        \\axiom top_i: $ top $;
        \\axiom outer_good: $ top $ > $ top $;
        \\--| @fallback outer_good
        \\axiom outer_bad: $ bot $ > $ top $;
        \\theorem outer_fallback: $ top $;
    ;
    const proof_src =
        \\outer_fallback
        \\--------------
        \\l1: $ top $ by outer_bad [top_i []]
    ;

    var arena_state = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    var sink = mm0.CompilerSupport.Context.InlineConclusionSink{
        .allocator = std.testing.allocator,
    };
    defer sink.deinit();
    const arena = arena_state.allocator();
    const inline_start = std.mem.indexOf(u8, proof_src, "top_i []").?;
    const block = (try mm0.ProofScript.blockTouching(arena, proof_src, inline_start)).?;
    const point = try mm0.CompilerSupport.Analyze.blockPoint(arena, mm0_src, proof_src, block, null, null);
    try point.checkAlone(arena, mm0_src, proof_src, block, .{ .inline_conclusions = &sink });

    // `outer_bad` elaborates the inline `top_i []` before its hypothesis
    // mismatch aborts it; only the `outer_good` fallback's entry survives.
    var count: usize = 0;
    for (sink.items.items) |item| {
        if (item.span.start == inline_start) count += 1;
    }
    try std.testing.expectEqual(@as(usize, 1), count);
}

const placeholder_chain_mm0 =
    \\delimiter $ ( ) $;
    \\--| @hole HOLE
    \\provable sort wff;
    \\term P: wff;
    \\term Q: wff;
    \\term R: wff;
    \\axiom pq: $ P $ > $ Q $;
    \\axiom qr: $ Q $ > $ R $;
    \\axiom r: $ R $;
    \\axiom id (a: wff): $ a $ > $ a $;
    \\axiom aq (a: wff): $ a $ > $ Q $;
    \\axiom ar (a: wff): $ a $ > $ R $;
    \\theorem t: $ R $;
;

test "a check goes past the failed lines it is told to" {
    // `l1`, `l3` and `l4` fail.
    const proof_src =
        \\t
        \\---
        \\l1: $ P $ by pq
        \\l2: $ Q $ by pq [l1]
        \\l3: $ R $ by qr [l1]
        \\l4: $ Q $ by pq [l3]
        \\l5: $ R $ by qr [l2]
    ;
    var arena_state = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const block = (try mm0.ProofScript.blockTouching(arena, proof_src, proof_src.len)).?;
    const point = try mm0.CompilerSupport.Analyze.blockPoint(arena, placeholder_chain_mm0, proof_src, block, null, null);
    var first: std.StringHashMapUnmanaged(void) = .empty;
    try first.put(arena, "l1", {});
    const PastFailures = mm0.CompilerSupport.Analyze.BlockPoint.PastFailures;
    for ([_]struct { past: PastFailures, failed: []const []const u8 }{
        .{ .past = .none, .failed = &.{"l1"} },
        .{ .past = .{ .of_lines = &first }, .failed = &.{"l3"} },
        .{ .past = .all, .failed = &.{ "l1", "l3", "l4" } },
    }) |case| {
        const sink = try arena.create(mm0.CompilerSupport.DiagnosticSink.DiagnosticSink);
        sink.* = .init(placeholder_chain_mm0, proof_src);
        point.checkAlone(arena, placeholder_chain_mm0, proof_src, block, .{
            .past_failures = case.past,
            .diagnostics = sink,
        }) catch {};
        const last = sink.last_diagnostic orelse return error.ExpectedDiagnostic;
        // The last failure is the check's own error.
        const reported = sink.primaryDiagnostics();
        try std.testing.expectEqual(case.failed.len, reported.len + 1);
        for (case.failed[0..reported.len], reported) |label, diag| {
            try std.testing.expectEqualStrings(label, diag.line_label.?);
        }
        try std.testing.expectEqualStrings(case.failed[reported.len], last.line_label.?);
    }
}

test "analysis admits a concrete placeholder line and checks past it" {
    const proof_src =
        \\t
        \\---
        \\l1: $ P $ by auto?
        \\l2: $ Q $ by pq [l1]
        \\l3: $ R $ by qr [l2]
    ;
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        proof_src,
    );
    compiler.allow_search_placeholders = true;
    try compiler.analyze();
    try std.testing.expectEqual(@as(usize, 0), compiler.primaryDiagnostics().len);
    try std.testing.expectEqual(@as(usize, 0), compiler.warningDiagnostics().len);

    // A mistake after the placeholder is reported.
    const broken_src =
        \\t
        \\---
        \\l1: $ P $ by exact?
        \\l2: $ R $ by pq [l1]
    ;
    var broken = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        broken_src,
    );
    broken.allow_search_placeholders = true;
    try broken.analyze();
    const diags = broken.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqualStrings("l2", diags[0].line_label.?);
}

test "analysis warns on a line citing a holey placeholder line" {
    const proof_src =
        \\t
        \\---
        \\l1: $ HOLE $ by auto?
        \\l2: $ Q $ by aq [l1]
        \\l3: $ R $ by qr [l2]
    ;
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        proof_src,
    );
    compiler.allow_search_placeholders = true;
    try compiler.analyze();
    try std.testing.expectEqual(@as(usize, 0), compiler.primaryDiagnostics().len);
    const warnings = compiler.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(.cites_unfinished_line, warnings[0].kind);
    try std.testing.expectEqualStrings("l2", warnings[0].line_label.?);
    try std.testing.expectEqualStrings("l1", warnings[0].name.?);
    try std.testing.expectEqualStrings(
        "l1",
        proof_src[warnings[0].span.?.start..warnings[0].span.?.end],
    );

    // A holey line citing one is unfinished too; a block ending on an
    // unfinished line has no final line to reconcile.
    const chain_src =
        \\t
        \\---
        \\l1: $ HOLE $ by auto?
        \\l2: $ HOLE $ by id [l1]
        \\l3: $ R $ by r []
        \\l4: $ R $ by ar [l2]
    ;
    var chain = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        chain_src,
    );
    chain.allow_search_placeholders = true;
    try chain.analyze();
    try std.testing.expectEqual(@as(usize, 0), chain.primaryDiagnostics().len);
    const chain_warnings = chain.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), chain_warnings.len);
    try std.testing.expectEqualStrings("l1", chain_warnings[0].name.?);
    try std.testing.expectEqualStrings("l2", chain_warnings[1].name.?);

    const trailing_src =
        \\t
        \\---
        \\l1: $ HOLE $ by auto?
    ;
    var trailing = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        trailing_src,
    );
    trailing.allow_search_placeholders = true;
    try trailing.analyze();
    try std.testing.expectEqual(@as(usize, 0), trailing.primaryDiagnostics().len);
}

test "compile still rejects an admitted placeholder line" {
    const proof_src =
        \\t
        \\---
        \\l1: $ P $ by auto?
        \\l2: $ Q $ by pq [l1]
        \\l3: $ R $ by qr [l2]
    ;
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        proof_src,
    );
    try std.testing.expectError(error.UnknownRule, compiler.check());
    const diag = compiler.getDiagnostic() orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(.unresolved_search_placeholder, diag.kind);
}

test "analysis reports every failed line and checks past each one" {
    // l1 and l3 fail; l2 and l4 check against what l1 and l2 state.
    const proof_src =
        \\t
        \\---
        \\l1: $ P $ by r []
        \\l2: $ Q $ by pq [l1]
        \\l3: $ R $ by pq [l2]
        \\l4: $ R $ by qr [l2]
    ;
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        proof_src,
    );
    try compiler.analyze();
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqualStrings("l1", diags[0].line_label.?);
    try std.testing.expectEqualStrings("l3", diags[1].line_label.?);
    try std.testing.expect(compiler.diagnostics.last_diagnostic == null);

    // The theorem still fails, so the compile stops at its first line.
    var compile = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        proof_src,
    );
    try std.testing.expectError(error.ConclusionMismatch, compile.check());
    try std.testing.expectEqualStrings("l1", compile.getDiagnostic().?.line_label.?);
}

test "analysis past a line with no statement, a repeated label and the conclusion" {
    // l1 states nothing it can check against: l2 cites it unchecked. The
    // second l2 keeps the first one's statement, so l3 checks; the block
    // ends on Q, not the theorem's R.
    const proof_src =
        \\t
        \\---
        \\l1: $ P P $ by r []
        \\l2: $ Q $ by pq [l1]
        \\l2: $ P $ by r []
        \\l3: $ Q $ by pq [l2]
    ;
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        placeholder_chain_mm0,
        proof_src,
    );
    try compiler.analyze();
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 4), diags.len);
    try std.testing.expectEqualStrings("l1", diags[0].line_label.?);
    try std.testing.expectEqual(error.DuplicateLabel, diags[1].err);
    try std.testing.expectEqualStrings("l3", diags[2].line_label.?);
    try std.testing.expectEqual(.final_line_mismatch, diags[3].kind);
    try std.testing.expectEqualStrings("l3", diags[3].line_label.?);
    // The theorem fails, and l2's warning about citing l1 stays.
    const warnings = compiler.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(.cites_unfinished_line, warnings[0].kind);
    try std.testing.expectEqualStrings("l2", warnings[0].line_label.?);
}

const blocks_mm0 =
    \\provable sort wff;
    \\term top: wff;
    \\axiom ax: $ top $;
    \\theorem a: $ top $;
    \\theorem b: $ top $;
    \\theorem c: $ top $;
;

/// The analysis of `proof_src` against `blocks_mm0`: each primary
/// diagnostic as `<err> <theorem or name>`, joined by newlines.
fn analyzeBlocks(proof_src: []const u8) ![]u8 {
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        blocks_mm0,
        proof_src,
    );
    try compiler.analyze();
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for (compiler.primaryDiagnostics()) |diag| {
        try out.writer.print("{s} {s}\n", .{
            @errorName(diag.err),
            diag.theorem_name orelse diag.block_name orelse "-",
        });
    }
    return out.toOwnedSlice();
}

fn expectBlockDiagnostics(proof_src: []const u8, expected: []const u8) !void {
    const actual = try analyzeBlocks(proof_src);
    defer std.testing.allocator.free(actual);
    try std.testing.expectEqualStrings(expected, actual);
}

test "analysis reports a misnamed proof block once" {
    try expectBlockDiagnostics(
        \\a
        \\---
        \\l1: $ top $ by ax []
        \\
        \\bb
        \\---
        \\l1: $ top $ by ax []
        \\
        \\c
        \\---
        \\l1: $ top $ by missing []
    ,
        \\TheoremNameMismatch b
        \\UnknownRule c
        \\
    );
}

test "analysis reports an extra proof block once and checks the next" {
    try expectBlockDiagnostics(
        \\a
        \\---
        \\l1: $ top $ by ax []
        \\
        \\gone
        \\---
        \\l1: $ top $ by ax []
        \\
        \\b
        \\---
        \\l1: $ top $ by missing []
        \\
        \\c
        \\---
        \\l1: $ top $ by ax []
    ,
        \\ExtraProofBlock gone
        \\UnknownRule b
        \\
    );
}

test "analysis leaves a later theorem's block for that theorem" {
    try expectBlockDiagnostics(
        \\a
        \\---
        \\l1: $ top $ by ax []
        \\
        \\c
        \\---
        \\l1: $ top $ by missing []
    ,
        \\TheoremNameMismatch b
        \\UnknownRule c
        \\
    );
}

test "analysis passes over the block of a theorem whose statement failed" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax: $ top $;
        \\theorem a: $ nope $;
        \\theorem b: $ top $;
    ;
    const proof_src =
        \\a
        \\---
        \\l1: $ top $ by ax []
        \\
        \\b
        \\---
        \\l1: $ top $ by missing []
    ;
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqualStrings("a", diags[0].name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("b", diags[1].theorem_name.?);
}

test "analysis reports a @vars collision once and checks on" {
    const mm0_src =
        \\provable sort wff;
        \\--| @vars x
        \\sort nat;
        \\term x: nat;
        \\term top: wff;
        \\axiom ax: $ top $;
        \\theorem a: $ top $;
        \\theorem b: $ top $;
    ;
    const proof_src =
        \\a
        \\---
        \\l1: $ top $ by ax []
        \\
        \\b
        \\---
        \\l1: $ top $ by missing []
    ;
    var compiler = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    try compiler.analyze();
    const diags = compiler.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), diags.len);
    try std.testing.expectEqual(error.VarsTokenCollision, diags[0].err);
    try std.testing.expectEqualStrings("x", diags[0].name.?);
    try std.testing.expectEqual(error.UnknownRule, diags[1].err);
    try std.testing.expectEqualStrings("b", diags[1].theorem_name.?);
}

test "a failed compile's analysis adds the error only the compile saw" {
    // -Werror: the analysis finds no error, only the unused binder warning.
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom ax: $ top $;
        \\theorem t (p: wff): $ top $;
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ top $ by ax []
    ;
    var compile = Compiler.initWithProof(
        std.testing.allocator,
        mm0_src,
        proof_src,
    );
    compile.diagnostics.warnings_as_errors = true;
    try std.testing.expectError(
        error.UnusedTheoremParameter,
        compile.compileMmb(std.testing.allocator),
    );
    var analysis = compile.failureAnalysis();
    try std.testing.expect(analysis.analyzeCompileFailure(&compile));
    const diags = analysis.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(error.UnusedTheoremParameter, diags[0].err);
    try std.testing.expectEqual(.@"error", diags[0].severity);

    // An error the analysis finds itself is not repeated.
    var broken = Compiler.initWithProof(
        std.testing.allocator,
        blocks_mm0,
        "a\n---\nl1: $ top $ by missing []\n",
    );
    try std.testing.expectError(
        error.UnknownRule,
        broken.compileMmb(std.testing.allocator),
    );
    var broken_analysis = broken.failureAnalysis();
    try std.testing.expect(broken_analysis.analyzeCompileFailure(&broken));
    try std.testing.expectEqual(
        error.UnknownRule,
        broken_analysis.primaryDiagnostics()[0].err,
    );
    for (broken_analysis.primaryDiagnostics()[1..]) |diag| {
        try std.testing.expect(diag.err != error.UnknownRule);
    }
}
