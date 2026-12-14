const helpers = @import("./helpers.zig");
const std = helpers.std;
const mm0 = helpers.mm0;
const Compiler = helpers.Compiler;
const FrontendEnv = helpers.FrontendEnv;
const MM0Parser = helpers.MM0Parser;
const RewriteRegistry = helpers.RewriteRegistry;
const ConversionRole = helpers.ConversionRole;
const tactic = helpers.tactic;
const AutoRules = helpers.AutoRules;
const ConversionRules = helpers.ConversionRules;
const CompilerMetadata = helpers.CompilerMetadata;
const readProofCase = helpers.readProofCase;
const processAnnotatedMetadata = helpers.processAnnotatedMetadata;

test "compiler env retains def dummy metadata" {
    const src = try readProofCase(
        std.testing.allocator,
        "pass_def_dummy",
        "mm0",
    );
    defer std.testing.allocator.free(src);

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var parser = MM0Parser.init(src, arena.allocator());
    var env = FrontendEnv.GlobalEnv.init(arena.allocator());
    while (try parser.next()) |stmt| {
        try env.addStmt(stmt);
    }

    const term_id = env.term_names.get("injective") orelse {
        return error.MissingTerm;
    };
    const term = env.terms.items[term_id];
    try std.testing.expect(term.is_def);
    try std.testing.expectEqual(@as(usize, 2), term.dummy_args.len);
    try std.testing.expectEqualStrings("obj", term.dummy_args[0].sort_name);
    try std.testing.expectEqualStrings("obj", term.dummy_args[1].sort_name);
}

test "compiler ignores plain doc comments on terms" {
    const mm0_src =
        \\sort nat;
        \\--| zero is the base natural number constructor
        \\term zero: nat;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();
}

test "compiler warns on unknown term annotations" {
    const mm0_src =
        \\sort nat;
        \\--| @bogus
        \\term zero: nat;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();

    const warnings = compiler.diagnostics.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    const diag = warnings[0];
    try std.testing.expectEqual(error.UnknownAnnotation, diag.err);
    try std.testing.expectEqual(
        mm0.CompilerDiagnosticSeverity.warning,
        diag.severity,
    );
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("zero", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@bogus", mm0_src[span.start..span.end]);
}

test "compiler accepts @syntax annotations without warning" {
    const mm0_src =
        \\sort nat;
        \\--| @syntax elided
        \\term zero: nat;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();
    try std.testing.expectEqual(
        @as(usize, 0),
        compiler.diagnostics.warningDiagnostics().len,
    );
}

test "compiler warns on unknown sort annotations" {
    const mm0_src =
        \\--| @bogus
        \\sort nat;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();

    const warnings = compiler.diagnostics.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.UnknownAnnotation, warnings[0].err);
    try std.testing.expectEqualStrings("nat", warnings[0].name.?);
    const span = warnings[0].span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@bogus", mm0_src[span.start..span.end]);
}

test "compiler warns on unknown assertion annotations" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @bogus hello
        \\axiom top_i: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();

    const warnings = compiler.diagnostics.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.UnknownAnnotation, warnings[0].err);
    try std.testing.expectEqualStrings("top_i", warnings[0].name.?);
    const span = warnings[0].span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "@bogus hello",
        mm0_src[span.start..span.end],
    );
}

test "compiler warns on annotations dropped before notation declarations" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term top_note (p: wff): wff;
        \\--| @auto forward
        \\prefix top_note: $!!$ prec 40;
        \\axiom top_i: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();

    const warnings = compiler.diagnostics.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), warnings.len);
    try std.testing.expectEqual(error.UnattachedAnnotation, warnings[0].err);
    try std.testing.expect(warnings[0].name == null);
    const span = warnings[0].span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "@auto forward",
        mm0_src[span.start..span.end],
    );
}

test "compiler accepts @syntax before notation declarations without warning" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term top_note (p: wff): wff;
        \\--| @syntax brackets
        \\prefix top_note: $!!$ prec 40;
        \\axiom top_i: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();
    try std.testing.expectEqual(
        @as(usize, 0),
        compiler.diagnostics.warningDiagnostics().len,
    );
}

test "compiler pinpoints invalid fallback annotations" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @fallback
        \\axiom top_i: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.InvalidFallbackAnnotation, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.InvalidFallbackAnnotation, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("top_i", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@fallback", mm0_src[span.start..span.end]);
}

test "compiler pinpoints duplicate fallback annotations" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom top_j: $ top $;
        \\axiom top_k: $ top $;
        \\--| @fallback top_j
        \\--| @fallback top_k
        \\axiom top_i: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.DuplicateFallbackAnnotation, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DuplicateFallbackAnnotation, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("top_i", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings("@fallback top_k", mm0_src[span.start..span.end]);
}

test "compiler pinpoints unknown fallback rules" {
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @fallback missing_rule
        \\axiom top_i: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.UnknownFallbackRule, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse
        return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.UnknownFallbackRule, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("top_i", diag.name.?);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "@fallback missing_rule",
        mm0_src[span.start..span.end],
    );
}

test "compiler stores auto forward annotations" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @auto forward
        \\axiom top_i: $ top $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rule_id = metadata.env.getRuleId("top_i") orelse {
        return error.MissingRule;
    };
    try std.testing.expect(metadata.states.get(AutoRules).?.isForward(rule_id));
    try std.testing.expectEqual(
        @as(usize, 1),
        metadata.states.get(AutoRules).?.forwardCount(),
    );
}

test "compiler stores auto eager annotations (default priority)" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term and (p q: wff): wff;
        \\--| @auto eager
        \\axiom and_i (a b: wff) (h1: $ a $) (h2: $ b $): $ and a b $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rule_id = metadata.env.getRuleId("and_i") orelse {
        return error.MissingRule;
    };
    try std.testing.expectEqual(
        @as(?u8, 1),
        metadata.states.get(AutoRules).?.eagerPriority(rule_id),
    );
    try std.testing.expectEqual(
        @as(usize, 1),
        metadata.states.get(AutoRules).?.eagerCount(),
    );
}

test "compiler stores auto eager annotations with explicit priority" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\term and (p q: wff): wff;
        \\--| @auto eager 3
        \\axiom and_i (a b: wff) (h1: $ a $) (h2: $ b $): $ and a b $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rule_id = metadata.env.getRuleId("and_i") orelse {
        return error.MissingRule;
    };
    try std.testing.expectEqual(
        @as(?u8, 3),
        metadata.states.get(AutoRules).?.eagerPriority(rule_id),
    );
}

test "compiler rejects auto eager priority zero and trailing junk" {
    try mm0.CompilerSupport.Tactics.require("search");
    const zero_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @auto eager 0
        \\axiom top_i: $ top $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.InvalidAutoAnnotation,
        processAnnotatedMetadata(arena.allocator(), zero_src),
    );

    const junk_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @auto eager 2 junk
        \\axiom top_i: $ top $;
    ;
    try std.testing.expectError(
        error.InvalidAutoAnnotation,
        processAnnotatedMetadata(arena.allocator(), junk_src),
    );
}

test "compiler rejects auto eager on a witness-deferring rule" {
    try mm0.CompilerSupport.Tactics.require("search");
    // `mp`'s antecedent `a` appears only in the hypotheses: a backward
    // application must defer it as an existential witness, so a depth-free
    // eager step would be a self-feeding cascade — annotation error.
    const mm0_src =
        \\provable sort wff;
        \\term im (p q: wff): wff;
        \\--| @auto eager
        \\axiom mp (a b: wff) (h1: $ im a b $) (h2: $ a $): $ b $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.EagerRuleDefersWitness,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

test "compiler accepts auto bridge on a rule with a hypothesis" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\term im (p q: wff): wff;
        \\--| @auto bridge
        \\axiom mp (a b: wff) (h1: $ im a b $) (h2: $ a $): $ b $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rule_id = metadata.env.getRuleId("mp") orelse return error.MissingRule;
    try std.testing.expect(metadata.states.get(AutoRules).?.isBridge(rule_id));
}

test "compiler rejects auto bridge on a hypothesis-free rule" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @auto bridge
        \\axiom top_i: $ top $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.BridgeRuleHasNoHypotheses,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

const cases_mm0_prelude =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort ctx;
    \\term or (a b: wff): wff;
    \\term join (g h: ctx): ctx;
    \\term hyp (a: wff): ctx;
    \\--| @auto judgement p
    \\term nd (g: ctx) (p: wff): wff;
    \\term ty (g: ctx) (p: wff): wff;
    \\
;

test "compiler records the premise an auto cases rule splits" {
    try mm0.CompilerSupport.Tactics.require("search");
    const cases = [_]struct { rule: []const u8, major: usize }{
        .{ .major = 0, .rule =
        \\axiom r (g: ctx) (a b c: wff): $ nd g (or a b) $ >
        \\  $ nd (join g (hyp a)) c $ > $ nd (join g (hyp b)) c $ > $ nd g c $;
        },
        .{ .major = 1, .rule =
        \\axiom r (g h: ctx) (a b c: wff): $ nd (join g (hyp a)) c $ >
        \\  $ nd h (or a b) $ > $ nd (join g (hyp b)) c $ > $ nd (join g h) c $;
        },
        // One case, as an existential has.
        .{ .major = 0, .rule =
        \\axiom r (g: ctx) (a c: wff): $ nd g (or a a) $ > $ nd (join g (hyp a)) c $ > $ nd g c $;
        },
        // What the cases are of need not be the theory's judgement.
        .{ .major = 0, .rule =
        \\axiom r (g: ctx) (a c: wff): $ ty g a $ > $ nd (join g (hyp a)) c $ > $ nd g c $;
        },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{ cases_mm0_prelude, "--| @auto cases\n", case.rule });
        var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
        const rule_id = metadata.env.getRuleId("r") orelse return error.MissingRule;
        try std.testing.expectEqual(@as(?usize, case.major), metadata.states.get(AutoRules).?.casesMajor(rule_id));
    }
}

test "compiler rejects auto cases on a rule that splits nothing" {
    try mm0.CompilerSupport.Tactics.require("search");
    const rules = [_][]const u8{
        // No case.
        "axiom r (g: ctx) (a c: wff): $ nd g (or a c) $ > $ nd g c $;",
        // Nothing the cases are of.
        "axiom r (g h: ctx) (c: wff): $ nd g c $ > $ nd h c $ > $ nd (join g h) c $;",
        // The first premise may be anything, so any fact at all fits it.
        "axiom r (g: ctx) (a c: wff): $ nd g a $ > $ nd (join g (hyp a)) c $ > $ nd g c $;",
        // Two premises that state something.
        "axiom r (g: ctx) (a b c: wff): $ nd g (or a b) $ > $ nd g (or b a) $ > $ nd (join g (hyp a)) c $ > $ nd g c $;",
        // A conclusion that states something.
        "axiom r (g: ctx) (a b c: wff): $ nd g (or a b) $ > $ nd (join g (hyp a)) (or c c) $ > $ nd g (or c c) $;",
        // A conclusion that is no judgement.
        "axiom r (a b c: wff): $ or a b $ > $ c $ > $ c $;",
        // One of a term the theory has not marked.
        "axiom r (g: ctx) (a b c: wff): $ nd g (or a b) $ > $ ty (join g (hyp a)) c $ > $ ty g c $;",
    };
    for (rules) |rule| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{ cases_mm0_prelude, "--| @auto cases\n", rule });
        std.testing.expectError(error.InvalidCasesAnnotation, processAnnotatedMetadata(arena.allocator(), mm0_src)) catch |err| {
            std.debug.print("rule: {s}\n", .{rule});
            return err;
        };
    }
}

test "compiler records an auto judgement and its statement arguments" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\sort ctx;
        \\--| @auto judgement p
        \\term nd (g: ctx) (p: wff): wff;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const term_id = metadata.env.term_names.get("nd") orelse return error.MissingTerm;
    try std.testing.expectEqual(
        @as(?u64, 0b10),
        metadata.states.get(AutoRules).?.statementArgs(term_id),
    );
}

test "compiler rejects malformed auto judgement annotations" {
    try mm0.CompilerSupport.Tactics.require("search");
    const Case = struct { src: []const u8, err: anyerror };
    const cases = [_]Case{
        // No statement argument.
        .{ .err = error.InvalidJudgementAnnotation, .src =
        \\provable sort wff;
        \\sort ctx;
        \\--| @auto judgement
        \\term nd (g: ctx) (p: wff): wff;
        },
        // No argument of that name.
        .{ .err = error.InvalidJudgementAnnotation, .src =
        \\provable sort wff;
        \\sort ctx;
        \\--| @auto judgement q
        \\term nd (g: ctx) (p: wff): wff;
        },
        // An argument named twice.
        .{ .err = error.InvalidJudgementAnnotation, .src =
        \\provable sort wff;
        \\sort ctx;
        \\--| @auto judgement p p
        \\term nd (g: ctx) (p: wff): wff;
        },
        // A bound variable states nothing.
        .{ .err = error.InvalidJudgementAnnotation, .src =
        \\provable sort wff;
        \\sort nat;
        \\--| @auto judgement x
        \\term all {x: nat} (p: wff x): wff;
        },
        // A rule is no judgement.
        .{ .err = error.InvalidAutoAnnotation, .src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @auto judgement
        \\axiom top_i: $ top $;
        },
        // A term takes no rule mode.
        .{ .err = error.InvalidAutoAnnotation, .src =
        \\provable sort wff;
        \\--| @auto forward
        \\term top: wff;
        },
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    for (cases) |case| {
        try std.testing.expectError(case.err, processAnnotatedMetadata(arena.allocator(), case.src));
    }
}

test "compiler accepts tab-separated auto forward annotations" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        "provable sort wff;\n" ++
        "term top: wff;\n" ++
        "--| @auto\tforward\n" ++
        "axiom top_i: $ top $;\n";

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rule_id = metadata.env.getRuleId("top_i") orelse {
        return error.MissingRule;
    };
    try std.testing.expect(metadata.states.get(AutoRules).?.isForward(rule_id));
    try std.testing.expectEqual(
        @as(usize, 1),
        metadata.states.get(AutoRules).?.forwardCount(),
    );
}

test "compiler rejects malformed auto annotations" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\--| @auto sideways
        \\axiom top_i: $ top $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.InvalidAutoAnnotation, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse
        return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.InvalidAutoAnnotation, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("top_i", diag.name.?);
    try std.testing.expectEqualStrings(
        "@auto expects one mode: forward, eager [PRIORITY >= 1], bridge, cases, or trigger PATTERN on a rule; judgement on a term",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "@auto sideways",
        mm0_src[span.start..span.end],
    );
}

test "compiler rejects extra tab-separated auto annotation tokens" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        "provable sort wff;\n" ++
        "term top: wff;\n" ++
        "--| @auto\tforward junk\n" ++
        "axiom top_i: $ top $;\n";

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.InvalidAutoAnnotation, compiler.check());

    const diag = compiler.diagnostics.last_diagnostic orelse
        return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.InvalidAutoAnnotation, diag.err);
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "@auto\tforward junk",
        mm0_src[span.start..span.end],
    );
}

// Shared prelude for the `@conversion` annotation tests: a wff relation
// bundle plus a binary connective to convert under.
const conversion_mm0_prelude =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\term top: wff;
    \\term iff (p q: wff): wff;
    \\term an (p q: wff): wff;
    \\--| @relation wff iff iff_refl iff_trans iff_symm mpbi
    \\axiom iff_refl (a: wff): $ iff a a $;
    \\
;

test "compiler stores conversion annotations with direction flags" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion both
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
        \\--| @conversion rtl
        \\axiom an_idem (a: wff): $ iff a (an a a) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rules = metadata.states.get(ConversionRules).?.conversions.items;
    try std.testing.expectEqual(@as(usize, 2), rules.len);

    const comm_id = metadata.env.getRuleId("an_comm") orelse {
        return error.MissingRule;
    };
    try std.testing.expectEqual(comm_id, rules[0].rule_id);
    try std.testing.expect(rules[0].ltr);
    try std.testing.expect(rules[0].rtl);
    try std.testing.expectEqual(@as(usize, 2), rules[0].num_binders);

    const idem_id = metadata.env.getRuleId("an_idem") orelse {
        return error.MissingRule;
    };
    try std.testing.expectEqual(idem_id, rules[1].rule_id);
    try std.testing.expect(!rules[1].ltr);
    try std.testing.expect(rules[1].rtl);
    try std.testing.expectEqual(@as(usize, 1), rules[1].num_binders);
}

test "compiler validates conversion annotation direction tokens" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const cases = [_][]const u8{
        "--| @conversion",
        "--| @conversion sideways",
        "--| @conversion ltr junk",
    };
    for (cases) |annotation_line| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{
            conversion_mm0_prelude,
            annotation_line,
            "\naxiom an_comm (a b: wff): $ iff (an a b) (an b a) $;\n",
        });
        try std.testing.expectError(
            error.InvalidConversionAnnotation,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
}

test "compiler reports invalid compute annotations with spans" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const cases = [_][]const u8{
        "@compute",
        "@compute sideways",
        "@compute ltr junk",
    };
    for (cases) |annotation| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{
            conversion_mm0_prelude,
            "--| ",
            annotation,
            "\naxiom an_comm (a b: wff): $ iff (an a b) (an b a) $;\n",
        });

        var compiler = Compiler.init(std.testing.allocator, mm0_src);
        try std.testing.expectError(
            error.InvalidComputeAnnotation,
            compiler.check(),
        );

        const diag = compiler.diagnostics.last_diagnostic orelse
            return error.ExpectedDiagnostic;
        try std.testing.expectEqual(error.InvalidComputeAnnotation, diag.err);
        try std.testing.expectEqual(
            mm0.CompilerDiagnosticSource.mm0,
            diag.source,
        );
        try std.testing.expectEqualStrings("an_comm", diag.name.?);
        try std.testing.expectEqualStrings(
            "@compute expects one token: ltr or rtl",
            mm0.compilerDiagnosticSummary(diag),
        );
        const span = diag.span orelse return error.ExpectedDiagnosticSpan;
        try std.testing.expectEqualStrings(
            annotation,
            mm0_src[span.start..span.end],
        );
    }
}

test "compiler reports duplicate compute annotations with a span" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @compute ltr
        \\--| @compute rtl
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(
        error.DuplicateComputeAnnotation,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse
        return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.DuplicateComputeAnnotation, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("an_comm", diag.name.?);
    try std.testing.expectEqualStrings(
        "this rule is already enrolled for conversion? " ++
            "(one @compute/@conversion enrollment per rule)",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "@compute rtl",
        mm0_src[span.start..span.end],
    );
}

test "compiler rejects conversion conclusions that are not a relation" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    // Not a binary application at all.
    const shape_src = conversion_mm0_prelude ++
        \\--| @conversion ltr
        \\axiom top_i: $ top $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.ConversionConclusionNotRelation,
        processAnnotatedMetadata(arena.allocator(), shape_src),
    );

    // Binary application, but its head is not the registered @relation term.
    const wrong_rel_src = conversion_mm0_prelude ++
        \\--| @conversion ltr
        \\axiom an_intro (a b: wff): $ an a b $;
    ;
    try std.testing.expectError(
        error.ConversionMissingRelation,
        processAnnotatedMetadata(arena.allocator(), wrong_rel_src),
    );

    // Right shape, but no @relation bundle was registered for the sort.
    const no_relation_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term iff (p q: wff): wff;
        \\term an (p q: wff): wff;
        \\--| @conversion ltr
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
    ;
    try std.testing.expectError(
        error.ConversionMissingRelation,
        processAnnotatedMetadata(arena.allocator(), no_relation_src),
    );
}

test "compiler enrolls conversion rules with hypotheses as premises" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion ltr
        \\axiom an_cond (a b: wff) (h: $ a $): $ iff (an a b) (an b a) $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rules = metadata.states.get(ConversionRules).?.conversions.items;
    try std.testing.expectEqual(@as(usize, 1), rules.len);
    try std.testing.expectEqual(@as(usize, 1), rules[0].premises.len);
    try std.testing.expect(rules[0].premises[0] == .binder);
}

test "compiler rejects a conversion role certificate with hypotheses" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion comm
        \\axiom an_cond (a b: wff) (h: $ a $): $ iff (an a b) (an b a) $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.ConversionRuleHasHypotheses,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

test "compiler rejects a conversion premise binder the match side never binds" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion ltr
        \\axiom an_cond (a b c: wff) (h: $ c $): $ iff (an a b) (an b a) $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.ConversionPremiseBinderNotCovered,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

// Prelude for the `@conversion alpha` enrollment tests: a binder head, a
// substitution term, plus decoy heads for the negative shapes (a term
// with a REGULAR nat position and a term with two bound positions).
const alpha_annotation_prelude =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort nat;
    \\term iff (p q: wff): wff;
    \\term all {x: nat} (p: wff x): wff;
    \\term ex {x: nat} (p: wff x): wff;
    \\term sb {x: nat} (a: nat) (p: wff x): wff;
    \\term at (a: nat) (p: wff): wff;
    \\term pr2 {x y: nat} (p: wff): wff;
    \\--| @relation wff iff iff_refl iff_trans iff_symm mpbi
    \\axiom iff_refl (a: wff): $ iff a a $;
    \\
;

test "compiler stores a valid alpha conversion annotation with its slots" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = alpha_annotation_prelude ++
        \\--| @conversion alpha
        \\axiom all_alpha {x y: nat} (p: wff x): $ iff (all x p) (all y (sb x y p)) $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rules = metadata.states.get(ConversionRules).?.conversions.items;
    try std.testing.expectEqual(@as(usize, 1), rules.len);
    try std.testing.expect(rules[0].role == .alpha);
    try std.testing.expectEqual(@as(u32, 0), rules[0].alpha_old_slot);
    try std.testing.expectEqual(@as(u32, 1), rules[0].alpha_new_slot);
}

test "compiler rejects malformed alpha conversion annotations" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const cases = [_][]const u8{
        // The renamed pair sits at a REGULAR argument position of the
        // head: the egraph stores that position as a class, so the
        // pairing scheduler could never collect an instance — the rule
        // would enroll but stay permanently inert.
        "axiom bad_pos {x y: nat} (p: wff): $ iff (at x p) (at y p) $;",
        // The fresh binder already occurs on the left.
        "axiom bad_left {x y: nat} (p: wff x): " ++
            "$ iff (all x (sb x y p)) (all y (sb x y p)) $;",
        // A bare-binder side (no head application).
        "axiom bad_bare (a: wff): $ iff a a $;",
        // The two sides have different heads.
        "axiom bad_heads {x y: nat} (p: wff x): " ++
            "$ iff (all x p) (ex y (sb x y p)) $;",
        // No renamed position at all.
        "axiom bad_same {x: nat} (p: wff x): $ iff (all x p) (all x p) $;",
        // Two renamed positions.
        "axiom bad_two {x y z w: nat} (p: wff): " ++
            "$ iff (pr2 x y p) (pr2 z w p) $;",
    };
    for (cases) |axiom_line| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{
            alpha_annotation_prelude,
            "--| @conversion alpha\n",
            axiom_line,
            "\n",
        });
        try std.testing.expectError(
            error.ConversionAlphaRuleShape,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
}

test "compiler rejects conversion orientations that cannot match or cover" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    // ltr on `iff a (an a a)`: the match side is a bare binder.
    const bare_src = conversion_mm0_prelude ++
        \\--| @conversion ltr
        \\axiom an_idem (a: wff): $ iff a (an a a) $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.ConversionBareMatchSide,
        processAnnotatedMetadata(arena.allocator(), bare_src),
    );

    // ltr on `iff (an a a) (an a b)`: the match side never binds `b`, so the
    // instantiate side would have to invent it.
    const coverage_src = conversion_mm0_prelude ++
        \\--| @conversion ltr
        \\axiom an_cov (a b: wff): $ iff (an a a) (an a b) $;
    ;
    try std.testing.expectError(
        error.ConversionBinderNotCovered,
        processAnnotatedMetadata(arena.allocator(), coverage_src),
    );
}

test "compiler rejects duplicate conversion annotations" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion ltr
        \\--| @conversion rtl
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.DuplicateConversionAnnotation,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

test "compiler stores conversion role annotations as both-direction rules" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion comm
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
        \\--| @conversion assoc
        \\axiom an_assoc (a b c: wff):
        \\  $ iff (an (an a b) c) (an a (an b c)) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rules = metadata.states.get(ConversionRules).?.conversions.items;
    try std.testing.expectEqual(@as(usize, 2), rules.len);

    const an_id = metadata.env.term_names.get("an") orelse {
        return error.MissingTerm;
    };
    for (rules) |rule| {
        // Role rules permanently enroll with both orientations: fully
        // certified heads are absorbed into bag interning at search time
        // (and skipped there), but a single-certificate head relies on
        // these flags to saturate as an ordinary rule.
        try std.testing.expect(rule.ltr);
        try std.testing.expect(rule.rtl);
        try std.testing.expectEqual(an_id, rule.head_term_id.?);
    }
    try std.testing.expectEqual(ConversionRole.comm, rules[0].role);
    try std.testing.expectEqual(ConversionRole.assoc, rules[1].role);
}

test "compiler accepts assoc certificates in either orientation" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion assoc
        \\axiom an_assoc (a b c: wff):
        \\  $ iff (an a (an b c)) (an (an a b) c) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rules = metadata.states.get(ConversionRules).?.conversions.items;
    try std.testing.expectEqual(@as(usize, 1), rules.len);
    try std.testing.expectEqual(ConversionRole.assoc, rules[0].role);
}

test "compiler accepts one role certificate per law per operator" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    // Distinct operators may each certify the same law — the per-operator
    // scoping is exactly what `@acui`'s one-combiner-per-sort rule forbids.
    const mm0_src = conversion_mm0_prelude ++
        \\term or (p q: wff): wff;
        \\--| @conversion comm
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
        \\--| @conversion comm
        \\axiom or_comm (a b: wff): $ iff (or a b) (or b a) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    try std.testing.expectEqual(
        @as(usize, 2),
        metadata.states.get(ConversionRules).?.conversions.items.len,
    );
}

test "compiler rejects role certificates on a registered relation head" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    // iff is classically assoc+comm, but certifying the relation itself
    // would intern every rel(lhs, rhs) pool fact as a bag, silently
    // disabling local-equation citation.
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion comm
        \\axiom iff_comm (a b: wff): $ iff (iff a b) (iff b a) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.ConversionRoleRelationHead,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

test "compiler rejects duplicate role certificates for one operator" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion comm
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
        \\--| @conversion comm
        \\axiom an_comm2 (a b: wff): $ iff (an a b) (an b a) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.DuplicateConversionRoleForHead,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

test "compiler rejects malformed comm certificates" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const cases = [_][]const u8{
        // Not swapped.
        "axiom bad (a b: wff): $ iff (an a b) (an a b) $;\n",
        // Idempotence, not commutativity.
        "axiom bad (a: wff): $ iff (an a a) (an a a) $;\n",
        // Bare binder side.
        "axiom bad (a b: wff): $ iff a (an b a) $;\n",
        // Extra binder beyond the law's two.
        "axiom bad (a b c: wff): $ iff (an a b) (an b a) $;\n",
    };
    for (cases) |axiom_line| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{
            conversion_mm0_prelude,
            "--| @conversion comm\n",
            axiom_line,
        });
        try std.testing.expectError(
            error.ConversionCommRuleShape,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
}

test "compiler rejects malformed assoc certificates" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const cases = [_][]const u8{
        // Commutativity shape under the assoc token.
        "axiom bad (a b c: wff): $ iff (an a b) (an b a) $;\n",
        // Repeated binder.
        "axiom bad (a b c: wff): $ iff (an (an a b) a) (an a (an b a)) $;\n",
        // Association that also permutes.
        "axiom bad (a b c: wff): $ iff (an (an a b) c) (an b (an a c)) $;\n",
    };
    for (cases) |axiom_line| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{
            conversion_mm0_prelude,
            "--| @conversion assoc\n",
            axiom_line,
        });
        try std.testing.expectError(
            error.ConversionAssocRuleShape,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
}

const def_conversion_prelude =
    \\delimiter $ ( ) $;
    \\sort var;
    \\provable sort wff;
    \\term iff (p q: wff): wff;
    \\term an (p q: wff): wff;
    \\term eqv (a b: var): wff;
    \\term ex {x: var} (p: wff x): wff;
    \\--| @relation wff iff iff_refl iff_trans iff_symm mpbi
    \\axiom iff_refl (a: wff): $ iff a a $;
    \\
;

test "compiler stores def conversion orientations" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = def_conversion_prelude ++
        \\--| @conversion fold
        \\def dup (a: wff): wff = $ an a a $;
        \\--| @conversion both
        \\def dup2 (a b: wff): wff = $ an a (an b b) $;
        \\--| @conversion fold
        \\def someeq {.w: var} (v: var): wff = $ ex w (eqv w v) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rules = metadata.states.get(ConversionRules).?.defs.items;
    try std.testing.expectEqual(@as(usize, 3), rules.len);

    const dup_id = metadata.env.term_names.get("dup") orelse {
        return error.MissingTerm;
    };
    try std.testing.expectEqual(dup_id, rules[0].term_id);
    try std.testing.expect(rules[0].fold);
    try std.testing.expect(!rules[0].unfold);
    try std.testing.expectEqual(@as(usize, 1), rules[0].num_binders);

    try std.testing.expect(rules[1].fold);
    try std.testing.expect(rules[1].unfold);
    try std.testing.expectEqual(@as(usize, 2), rules[1].num_binders);

    // The hidden dummy claims a binder slot after the args.
    try std.testing.expectEqual(@as(usize, 2), rules[2].num_binders);
    try std.testing.expect(rules[2].fold);
    try std.testing.expect(!rules[2].unfold);
}

test "compiler rejects unfold orientations on hidden-dummy defs" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const tokens = [_][]const u8{ "unfold", "both" };
    for (tokens) |token| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{
            def_conversion_prelude,
            "--| @conversion ",
            token,
            "\ndef someeq {.w: var} (v: var): wff = $ ex w (eqv w v) $;\n",
        });
        try std.testing.expectError(
            error.ConversionDefUnfoldHiddenDummies,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
}

test "compiler validates def conversion tokens and shapes" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    // A theorem-only token on a def.
    {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = def_conversion_prelude ++
            \\--| @conversion ltr
            \\def dup (a: wff): wff = $ an a a $;
        ;
        try std.testing.expectError(
            error.InvalidDefConversionAnnotation,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
    // A def-only token on a theorem.
    {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = def_conversion_prelude ++
            \\--| @conversion fold
            \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
        ;
        try std.testing.expectError(
            error.InvalidConversionAnnotation,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
    // A plain term has no definiens to enroll.
    {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = def_conversion_prelude ++
            \\--| @conversion fold
            \\term also (p q: wff): wff;
        ;
        try std.testing.expectError(
            error.ConversionTermNotDef,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
    // Folding a definiens that drops an arg would have to invent it.
    {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = def_conversion_prelude ++
            \\--| @conversion fold
            \\def fst (a b: wff): wff = $ an a a $;
        ;
        try std.testing.expectError(
            error.ConversionBinderNotCovered,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
    // A bare-binder definiens would match every class.
    {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = def_conversion_prelude ++
            \\--| @conversion fold
            \\def same (a: wff): wff = $ a $;
        ;
        try std.testing.expectError(
            error.ConversionBareMatchSide,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
    // No @relation bundle registered for the def's sort.
    {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src =
            \\delimiter $ ( ) $;
            \\provable sort wff;
            \\term an (p q: wff): wff;
            \\--| @conversion fold
            \\def dup (a: wff): wff = $ an a a $;
        ;
        try std.testing.expectError(
            error.ConversionMissingRelation,
            processAnnotatedMetadata(arena.allocator(), mm0_src),
        );
    }
}

test "compiler rejects role certificates with bound binders" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort var;
        \\provable sort wff;
        \\term iff (p q: wff): wff;
        \\term an (p q: wff): wff;
        \\--| @relation wff iff iff_refl iff_trans iff_symm mpbi
        \\axiom iff_refl (a: wff): $ iff a a $;
        \\--| @conversion comm
        \\axiom an_comm {x: var} (a b: wff): $ iff (an a b) (an b a) $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expectError(
        error.ConversionRoleBoundBinder,
        processAnnotatedMetadata(arena.allocator(), mm0_src),
    );
}

test "compiler reports conversion annotation diagnostics with spans" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    const mm0_src = conversion_mm0_prelude ++
        \\--| @conversion sideways
        \\axiom an_comm (a b: wff): $ iff (an a b) (an b a) $;
    ;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(
        error.InvalidConversionAnnotation,
        compiler.check(),
    );

    const diag = compiler.diagnostics.last_diagnostic orelse
        return error.ExpectedDiagnostic;
    try std.testing.expectEqual(error.InvalidConversionAnnotation, diag.err);
    try std.testing.expectEqual(mm0.CompilerDiagnosticSource.mm0, diag.source);
    try std.testing.expectEqualStrings("an_comm", diag.name.?);
    try std.testing.expectEqualStrings(
        "@conversion expects one token: ltr, rtl, both, assoc, or comm",
        mm0.compilerDiagnosticSummary(diag),
    );
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(
        "@conversion sideways",
        mm0_src[span.start..span.end],
    );
}

test "compiler rejects an auto trigger pattern that is not a term over its arguments" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\sort ctx;
        \\term hyp (p: wff): ctx;
        \\term nd (G: ctx) (p: wff): wff;
        \\--| @auto trigger p
        \\axiom ax (G: ctx) (p: wff): $ nd G p $;
    ;
    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(error.InvalidTriggerAnnotation, compiler.check());
}

// Enough of a calculus of contexts that `ax`'s `G` has a unit to take
// when a pattern leaves it unnamed.
const trigger_mm0_prelude =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort ctx;
    \\sort obj;
    \\term im (p q: wff): wff;
    \\term all {x: obj} (p: wff x): wff;
    \\term emp: ctx;
    \\--| @acui ctx_assoc ctx_comm emp
    \\term join (G H: ctx): ctx;
    \\term hyp (p: wff): ctx;
    \\term nd (G: ctx) (p: wff): wff;
    \\
;

test "compiler records auto trigger patterns" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src = trigger_mm0_prelude ++
        \\--| @auto trigger (hyp p)
        \\--| @auto trigger (im p _)
        \\axiom ax (G: ctx) (p: wff): $ nd (join G (hyp p)) p $;
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var metadata = try processAnnotatedMetadata(arena.allocator(), mm0_src);
    const rule_id = metadata.env.getRuleId("ax") orelse return error.MissingRule;
    const rules = metadata.states.get(AutoRules).?;
    try std.testing.expectEqual(@as(usize, 1), rules.triggerCount());
    const patterns = (rules.triggers.get(rule_id) orelse return error.MissingTriggerPatterns).items;
    try std.testing.expectEqual(@as(usize, 2), patterns.len);
    // `(hyp p)`: one argument, the rule's binder 1.
    try std.testing.expectEqual(@as(usize, 1), patterns[0].app.args.len);
    try std.testing.expectEqual(@as(usize, 1), patterns[0].app.args[0].binder);
    // `(im p _)`: the binder, then anything.
    try std.testing.expectEqual(@as(usize, 2), patterns[1].app.args.len);
    try std.testing.expectEqual(@as(usize, 1), patterns[1].app.args[0].binder);
    try std.testing.expect(patterns[1].app.args[1] == .wildcard);
}

test "compiler rejects malformed auto trigger annotations" {
    try mm0.CompilerSupport.Tactics.require("search");
    const ax = "axiom ax (G: ctx) (p: wff): $ nd (join G (hyp p)) p $;";
    const cases = [_]struct { mark: []const u8, rule: []const u8 = ax, err: anyerror }{
        // What the rule states of an instance has to hold outright.
        .{
            .mark = "(hyp q)",
            .rule = "axiom weak (G: ctx) (p q: wff): $ nd G p $ > $ nd (join G (hyp q)) p $;",
            .err = error.TriggerRuleHasHypotheses,
        },
        .{ .mark = "(box p)", .err = error.UnknownTriggerTerm },
        .{ .mark = "(hyp q)", .err = error.UnknownTriggerBinder },
        // `p` is unnamed and its sort has no unit to take.
        .{ .mark = "(hyp _)", .err = error.TriggerBinderNotGround },
        // `join` takes contexts, and `p` is a formula.
        .{ .mark = "(join p _)", .err = error.TriggerSortMismatch },
        .{ .mark = "(im (hyp p) _)", .err = error.TriggerSortMismatch },
        // What `all` binds is a variable, not a value for a binder.
        .{ .mark = "(all p p)", .err = error.TriggerBoundPosition },
        .{ .mark = "(hyp p", .err = error.InvalidTriggerAnnotation },
        .{ .mark = "(hyp p) p", .err = error.InvalidTriggerAnnotation },
        .{ .mark = "(hyp)", .err = error.InvalidTriggerAnnotation },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const mm0_src = try std.fmt.allocPrint(
            arena.allocator(),
            "{s}--| @auto trigger {s}\n{s}\n",
            .{ trigger_mm0_prelude, case.mark, case.rule },
        );
        std.testing.expectError(case.err, processAnnotatedMetadata(arena.allocator(), mm0_src)) catch |err| {
            std.debug.print("pattern: {s}\n", .{case.mark});
            return err;
        };
    }
}

// One entry in every registry collection, keyed so a second call adds a
// distinct entry (or a second list element under the shared head 7).
fn registerEveryFamily(
    registry: *RewriteRegistry,
    key: u32,
    sort_name: []const u8,
) !void {
    try registry.relations.append(registry.allocator, .{
        .sort_name = sort_name,
        .rel_term_name = "iff",
        .refl_name = "refl",
        .trans_name = "trans",
        .symm_name = "symm",
        .transport_name = "mpbi",
    });
    try registry.frames.append(registry.allocator, .empty);
    try registry.framed_congr.append(registry.allocator, .{
        .rule_id = key,
        .head_term_id = key,
        .frame = 1,
        .params = &.{},
        .args = &.{},
    });
    const rewrites = try registry.rewrites_by_head.getOrPut(7);
    if (!rewrites.found_existing) rewrites.value_ptr.* = .empty;
    try rewrites.value_ptr.append(registry.allocator, .{
        .rule_id = key,
        .lhs = .{ .binder = 0 },
        .rhs = .{ .binder = 0 },
        .num_binders = 1,
        .head_term_id = 7,
    });
    const alphas = try registry.alpha_by_head.getOrPut(7);
    if (!alphas.found_existing) alphas.value_ptr.* = .empty;
    try alphas.value_ptr.append(registry.allocator, .{
        .rule_id = key,
        .lhs = .{ .binder = 0 },
        .rhs = .{ .binder = 1 },
        .num_binders = 2,
        .head_term_id = 7,
        .old_idx = 0,
        .new_idx = 1,
    });
    try registry.congr_by_head.put(key, .{
        .rule_id = key,
        .head_term_id = key,
        .num_binders = 0,
    });
    try registry.fallbacks.put(key, key);
    try registry.acui_by_head.put(key, .{
        .unit_term_name = "unit",
        .assoc_name = "assoc",
        .comm_name = null,
        .idem_name = null,
    });
}

// One entry in every collection of the built-in providers' states.
fn recordEveryProviderFamily(states: *const tactic.States, key: u32) !void {
    const allocator = states.allocator;
    const auto = states.get(AutoRules).?;
    try auto.forward.put(allocator, key, {});
    try auto.eager.put(allocator, key, 1);
    try auto.bridge.put(allocator, key, {});
    const rule: mm0.CompilerSupport.Tactics.conversion.rules.ConversionRule = .{
        .rule_id = key,
        .lhs = .{ .binder = 0 },
        .rhs = .{ .binder = 0 },
        .num_binders = 1,
        .ltr = true,
        .rtl = false,
    };
    const conversion = states.get(ConversionRules).?;
    try conversion.conversions.append(allocator, rule);
    try conversion.defs.append(allocator, .{
        .term_id = key,
        .lhs = .{ .binder = 0 },
        .rhs = .{ .binder = 0 },
        .num_binders = 1,
        .fold = true,
        .unfold = false,
    });
    try conversion.computes.append(allocator, rule);
}

fn expectEveryProviderFamilyCount(states: *const tactic.States, expected: usize) !void {
    const expectEqual = std.testing.expectEqual;
    const auto = states.get(AutoRules).?;
    try expectEqual(expected, auto.forwardCount());
    try expectEqual(expected, auto.eagerCount());
    try expectEqual(expected, auto.bridge.count());
    const conversion = states.get(ConversionRules).?;
    try expectEqual(expected, conversion.conversions.items.len);
    try expectEqual(expected, conversion.defs.items.len);
    try expectEqual(expected, conversion.computes.items.len);
}

test "provider states clone is independent for every rule family" {
    try mm0.CompilerSupport.Tactics.require("search");
    try mm0.CompilerSupport.Tactics.require("conversion");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var providers = try tactic.Registry.initBuiltin(allocator);
    const live = try tactic.States.init(allocator, &providers);
    try recordEveryProviderFamily(&live, 1);
    // What a failed declaration restores: later records must not reach it.
    const snapshot = try live.clone(allocator);
    try recordEveryProviderFamily(&live, 2);

    try expectEveryProviderFamilyCount(&live, 2);
    try expectEveryProviderFamilyCount(&snapshot, 1);
    const conversion = snapshot.get(ConversionRules).?;
    try std.testing.expectEqual(@as(u32, 1), conversion.conversions.items[0].rule_id);
    try std.testing.expectEqual(@as(u32, 1), conversion.computes.items[0].rule_id);
    try std.testing.expectEqual(@as(u32, 1), conversion.defs.items[0].term_id);
}

fn expectEveryFamilyCount(
    registry: *const RewriteRegistry,
    expected: usize,
) !void {
    const expectEqual = std.testing.expectEqual;
    try expectEqual(expected, registry.relations.items.len);
    try expectEqual(expected, registry.frames.items.len);
    try expectEqual(expected, registry.framed_congr.items.len);
    try expectEqual(expected, registry.rewrites_by_head.get(7).?.items.len);
    try expectEqual(expected, registry.alpha_by_head.get(7).?.items.len);
    try expectEqual(expected, registry.congr_by_head.count());
    try expectEqual(expected, registry.fallbacks.count());
    try expectEqual(expected, registry.acui_by_head.count());
}

test "rewrite registry clone is independent for every rule family" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var live = RewriteRegistry.init(allocator);
    try registerEveryFamily(&live, 1, "wff");
    const snapshot = try live.clone(allocator);
    // Registrations after the snapshot (a second element under every
    // shared head, a second entry in every map and list) must not leak
    // into it; the snapshot is what a failed declaration restores.
    try registerEveryFamily(&live, 2, "set");

    try expectEveryFamilyCount(&live, 2);
    try expectEveryFamilyCount(&snapshot, 1);
    try std.testing.expectEqual(
        @as(u32, 1),
        snapshot.rewrites_by_head.get(7).?.items[0].rule_id,
    );
}

test "auto forward annotation is unavailable before its rule" {
    try mm0.CompilerSupport.Tactics.require("search");
    const mm0_src =
        \\provable sort wff;
        \\term top: wff;
        \\axiom early: $ top $;
        \\--| @auto forward
        \\axiom late: $ top $;
    ;

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var parser = MM0Parser.init(mm0_src, allocator);
    var env = FrontendEnv.GlobalEnv.init(allocator);
    var registry = RewriteRegistry.init(allocator);
    var providers = try tactic.Registry.initBuiltin(allocator);
    const states = try tactic.States.init(allocator, &providers);
    const auto_rules = states.get(AutoRules).?;
    var fresh_bindings = std.AutoHashMap(
        u32,
        []const CompilerMetadata.FreshDecl,
    ).init(allocator);
    var freshen_bindings = std.AutoHashMap(
        u32,
        []const CompilerMetadata.FreshenDecl,
    ).init(allocator);
    var views = std.AutoHashMap(
        u32,
        CompilerMetadata.ViewDecl,
    ).init(allocator);
    var sort_vars = CompilerMetadata.SortVarRegistry.init(allocator);

    while (try parser.next()) |stmt| {
        try env.addStmt(stmt);
        switch (stmt) {
            .sort => |sort_stmt| {
                try CompilerMetadata.processSortMetadata(
                    null,
                    &parser,
                    sort_stmt,
                    parser.last_annotations,
                    parser.last_annotation_spans,
                    &sort_vars,
                );
            },
            .term => |term_stmt| {
                try CompilerMetadata.processTermMetadata(
                    null,
                    &env,
                    &registry,
                    &states,
                    term_stmt,
                    parser.last_annotations,
                    parser.last_annotation_spans,
                );
            },
            .assertion => |assertion| {
                try CompilerMetadata.processAssertionMetadata(
                    allocator,
                    null,
                    &parser,
                    &env,
                    &registry,
                    &states,
                    &fresh_bindings,
                    &freshen_bindings,
                    &views,
                    assertion,
                    parser.last_annotations,
                    parser.last_annotation_spans,
                    .mm0,
                    null,
                );
                if (std.mem.eql(u8, assertion.name, "early")) {
                    const early = env.getRuleId("early") orelse {
                        return error.MissingRule;
                    };
                    try std.testing.expect(!auto_rules.isForward(early));
                    try std.testing.expect(env.getRuleId("late") == null);
                    try std.testing.expectEqual(
                        @as(usize, 0),
                        auto_rules.forwardCount(),
                    );
                }
            },
        }
    }

    const late = env.getRuleId("late") orelse return error.MissingRule;
    try std.testing.expect(auto_rules.isForward(late));
}

const framed_conversion_prelude =
    \\delimiter $ ( ) $;
    \\sort obj;
    \\sort fml;
    \\sort hyps;
    \\provable sort seq;
    \\term eq (a b: obj): fml;
    \\term mem (a b: obj): fml;
    \\term pick (a b: obj): obj;
    \\term one (p: fml): hyps;
    \\term emp: hyps;
    \\term heq (G H: hyps): seq;
    \\term entails (G: hyps) (p: fml): seq;
    \\--| @relation hyps heq heq_refl heq_trans heq_sym _
    \\axiom heq_refl (G: hyps): $ heq G G $;
    \\axiom heq_trans (G H K: hyps): $ heq G H $ > $ heq H K $ > $ heq G K $;
    \\axiom heq_sym (G H: hyps): $ heq G H $ > $ heq H G $;
    \\--| @acui cat_assoc cat_comm emp cat_idem
    \\term cat (G H: hyps): hyps;
    \\axiom cat_assoc (a b c: hyps): $ heq (cat (cat a b) c) (cat a (cat b c)) $;
    \\axiom cat_comm (a b: hyps): $ heq (cat a b) (cat b a) $;
    \\axiom cat_idem (a: hyps): $ heq (cat a a) a $;
    \\--| @relation obj eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (G: hyps) (a: obj): $ entails G (eq a a) $;
    \\axiom eq_sym (G: hyps) (a b: obj): $ entails G (eq a b) $ > $ entails G (eq b a) $;
    \\axiom eq_trans (G: hyps) (a b c: obj):
    \\  $ entails G (eq a b) $ > $ entails G (eq b c) $ > $ entails G (eq a c) $;
    \\
;

test "compiler rejects framed conversion rules stated off the frame's parameters" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    // The hypothesis stands at another context.
    const other_context_src = framed_conversion_prelude ++
        \\--| @conversion ltr
        \\axiom pick_mem (G H: hyps) (a b: obj):
        \\  $ entails H (mem a b) $ > $ entails G (eq (pick a b) a) $;
    ;
    try std.testing.expectError(
        error.ConversionStatementFrame,
        processAnnotatedMetadata(arena.allocator(), other_context_src),
    );

    // The conclusion's context is not a bare variable.
    const compound_src = framed_conversion_prelude ++
        \\--| @conversion ltr
        \\axiom pick_same (G: hyps) (a: obj): $ entails (cat G G) (eq (pick a a) a) $;
    ;
    try std.testing.expectError(
        error.ConversionStatementFrame,
        processAnnotatedMetadata(arena.allocator(), compound_src),
    );
}

test "compiler rejects fact rules with the wrong number of premises" {
    try mm0.CompilerSupport.Tactics.require("conversion");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const weaken_src = framed_conversion_prelude ++
        \\--| @conversion weaken
        \\axiom any (G H: hyps) (p: fml): $ entails (cat G H) p $;
    ;
    try std.testing.expectError(
        error.ConversionFactShape,
        processAnnotatedMetadata(arena.allocator(), weaken_src),
    );

    const hypothesis_src = framed_conversion_prelude ++
        \\--| @conversion hypothesis
        \\axiom same (G: hyps) (p: fml): $ entails G p $ > $ entails (cat G (one p)) p $;
    ;
    try std.testing.expectError(
        error.ConversionFactShape,
        processAnnotatedMetadata(arena.allocator(), hypothesis_src),
    );
}

test "compiler warns on fact rules with their shape in no frame" {
    try mm0.CompilerSupport.Tactics.require("conversion");

    // `same` adds nothing to the context, and the fact of `any` is not a
    // member of it.
    const mm0_src = framed_conversion_prelude ++
        \\--| @conversion weaken
        \\axiom same (G: hyps) (p: fml): $ entails G p $ > $ entails G p $;
        \\--| @conversion hypothesis
        \\axiom any (G H: hyps) (p: fml): $ entails (cat G H) p $;
    ;
    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try compiler.check();

    const warnings = compiler.diagnostics.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), warnings.len);
    for (warnings, [_][]const u8{ "same", "any" }) |warning, name| {
        try std.testing.expectEqual(error.ConversionFactNoFrame, warning.err);
        try std.testing.expectEqualStrings(name, warning.name.?);
        const span = warning.span orelse return error.ExpectedDiagnosticSpan;
        try std.testing.expectEqualStrings(name, mm0_src[span.start..span.end]);
    }
}

test "compiler accepts fact rules declared before the relation of their frame" {
    try mm0.CompilerSupport.Tactics.require("conversion");

    const mm0_src =
        \\delimiter $ ( ) $;
        \\sort obj;
        \\sort fml;
        \\sort hyps;
        \\provable sort seq;
        \\term eq (a b: obj): fml;
        \\term one (p: fml): hyps;
        \\term emp: hyps;
        \\term heq (G H: hyps): seq;
        \\term entails (G: hyps) (p: fml): seq;
        \\--| @relation hyps heq heq_refl heq_trans heq_sym _
        \\axiom heq_refl (G: hyps): $ heq G G $;
        \\axiom heq_trans (G H K: hyps): $ heq G H $ > $ heq H K $ > $ heq G K $;
        \\axiom heq_sym (G H: hyps): $ heq G H $ > $ heq H G $;
        \\--| @acui cat_assoc cat_comm emp cat_idem
        \\term cat (G H: hyps): hyps;
        \\axiom cat_assoc (a b c: hyps): $ heq (cat (cat a b) c) (cat a (cat b c)) $;
        \\axiom cat_comm (a b: hyps): $ heq (cat a b) (cat b a) $;
        \\axiom cat_idem (a: hyps): $ heq (cat a a) a $;
        \\--| @conversion hypothesis
        \\axiom ax (G: hyps) (p: fml): $ entails (cat G (one p)) p $;
        \\--| @conversion weaken
        \\axiom weaken (G H: hyps) (p: fml): $ entails G p $ > $ entails (cat G H) p $;
    ;
    const relation_src =
        \\--| @relation obj eq eq_refl eq_trans eq_sym _
        \\axiom eq_refl (G: hyps) (a: obj): $ entails G (eq a a) $;
        \\axiom eq_sym (G: hyps) (a b: obj): $ entails G (eq a b) $ > $ entails G (eq b a) $;
        \\axiom eq_trans (G: hyps) (a b c: obj):
        \\  $ entails G (eq a b) $ > $ entails G (eq b c) $ > $ entails G (eq a c) $;
    ;

    var with_relation = Compiler.init(std.testing.allocator, mm0_src ++ "\n" ++ relation_src);
    try with_relation.check();
    try std.testing.expectEqual(
        @as(usize, 0),
        with_relation.diagnostics.warningDiagnostics().len,
    );

    // No relation is ever stated in a frame: both rules are idle.
    var without = Compiler.init(std.testing.allocator, mm0_src);
    try without.check();
    const warnings = without.diagnostics.warningDiagnostics();
    try std.testing.expectEqual(@as(usize, 2), warnings.len);
    try std.testing.expectEqual(error.ConversionFactNoFrame, warnings[0].err);
    try std.testing.expectEqualStrings("ax", warnings[0].name.?);
}

/// Expects `err` at the last place `text` is written in `mm0_src`, from a
/// compile and from the analysis the editor runs.
fn expectAnnotationErrorAt(
    mm0_src: []const u8,
    err: anyerror,
    text: []const u8,
) !void {
    const start = std.mem.lastIndexOf(u8, mm0_src, text) orelse
        return error.ExpectedAnnotationText;

    var compiler = Compiler.init(std.testing.allocator, mm0_src);
    try std.testing.expectError(err, compiler.check());
    const diag = compiler.diagnostics.last_diagnostic orelse return error.ExpectedDiagnostic;
    try std.testing.expectEqual(err, @as(anyerror, diag.err));
    const span = diag.span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqualStrings(text, mm0_src[span.start..span.end]);
    try std.testing.expectEqual(start, span.start);

    var analysis = Compiler.init(std.testing.allocator, mm0_src);
    try analysis.analyzeMm0();
    const diags = analysis.primaryDiagnostics();
    try std.testing.expectEqual(@as(usize, 1), diags.len);
    try std.testing.expectEqual(err, @as(anyerror, diags[0].err));
    const analysis_span = diags[0].span orelse return error.ExpectedDiagnosticSpan;
    try std.testing.expectEqual(start, analysis_span.start);
    try std.testing.expectEqual(start + text.len, analysis_span.end);
}

test "compiler reports an annotation error at the annotation that failed" {
    const relation =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort set;
        \\term iff (a b: wff): wff;
        \\term box (a: wff): wff;
        \\term all {x: set} (p: wff x): wff;
        \\term sb (t: set) {x: set} (p: wff x): wff;
        \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
        \\axiom iff_refl (a: wff): $ iff a a $;
        \\axiom iff_trans (a b c: wff): $ iff a b $ > $ iff b c $ > $ iff a c $;
        \\axiom iff_sym (a b: wff): $ iff a b $ > $ iff b a $;
        \\axiom iff_mp (a b: wff): $ iff a b $ > $ a $ > $ b $;
        \\
    ;

    // A directive after one that is fine.
    try expectAnnotationErrorAt(relation ++
        \\--| Lifts an equivalence through `box`.
        \\--| @congr
        \\--| @rewrite
        \\axiom box_congr (a b: wff): $ iff a b $ > $ iff (box a) (box b) $;
    , error.RewriteRuleHasHypotheses, "@rewrite");

    // A line that needs another: the one that cannot stand.
    try expectAnnotationErrorAt(relation ++
        \\--| @fresh x
        \\--| @recover t p x
        \\axiom ax_inst {x: set} (t: set) (p: wff x): $ iff (all x p) (sb t x p) $;
    , error.RecoverWithoutView, "@recover t p x");
    try expectAnnotationErrorAt(relation ++
        \\--| @view {x: set} (t: set) (p: wff x) (q: wff): $ iff (all x p) q $
        \\--| @recover t q p y
        \\axiom ax_inst {x: set} (t: set) (p: wff x): $ iff (all x p) (sb t x p) $;
    , error.UnknownRecoverBinder, "@recover t q p y");

    // A repeat: the second copy.
    try expectAnnotationErrorAt(relation ++
        \\--| @fresh x
        \\--| @fresh x
        \\axiom ax_inst {x: set} (t: set) (p: wff x): $ iff (all x p) (sb t x p) $;
    , error.DuplicateFreshBinder, "@fresh x");
    try expectAnnotationErrorAt(
        \\--| @vars p q
        \\--| @hole _wff
        \\--| @hole HOLE
        \\provable sort wff;
    , error.DuplicateHoleAnnotation, "@hole HOLE");

    // On a sort and on a term.
    try expectAnnotationErrorAt(
        \\--| @hole _wff
        \\--| @vars
        \\provable sort wff;
    , error.InvalidVarsAnnotation, "@vars");
    try expectAnnotationErrorAt(
        \\sort ctx;
        \\term emp: ctx;
        \\--| @syntax brackets
        \\--| @acui cassoc ccomm emp
        \\term join (g: ctx): ctx;
    , error.AcuiCombinerShape, "@acui cassoc ccomm emp");
}

test "text after a @view statement is rejected, not declared, unless it is a comment" {
    // Before the fix the view parser declared `junk` into tables it shares
    // with the theory's parser, and the theorem after it failed with
    // OutOfMemory; with a sort it does not know, the error changed to
    // UnknownSort. Both spellings report only the annotation, and a
    // comment after the statement is no error.
    const head =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort set;
        \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
        \\term all {x: set} (p: wff x): wff; prefix all: $A.$ prec 41;
        \\term pred (t: set): wff; prefix pred: $P$ prec 50;
        \\term sb (t: set) {x: set} (p: wff x): wff;
        \\
    ;
    const tail =
        \\
        \\--| @recover t q p x
        \\axiom ax_inst {x: set} (t: set) (p: wff x): $ A. x p -> sb t x p $;
        \\theorem inst_use (u: set) {x: set}: $ A. x (P x) -> sb u x (P x) $;
        \\
    ;
    const proof =
        \\inst_use
        \\--------
        \\l1: $ A. x (P x) -> sb u x (P x) $ by ax_inst []
        \\
    ;
    const Case = struct { after: []const u8, errors: usize };
    for ([_]Case{
        .{ .after = "term junk: wff", .errors = 1 },
        .{ .after = "term junk: nosort", .errors = 1 },
        .{ .after = "-- the instance view", .errors = 0 },
    }) |case| {
        const mm0_src = try std.fmt.allocPrint(
            std.testing.allocator,
            "{s}--| @view {{x: set}} (t: set) (p: wff x) (q: wff): $ A. x p -> q $; {s}{s}",
            .{ head, case.after, tail },
        );
        defer std.testing.allocator.free(mm0_src);
        var compiler = Compiler.initWithProof(std.testing.allocator, mm0_src, proof);
        try compiler.analyze();
        const diags = compiler.primaryDiagnostics();
        try std.testing.expectEqual(case.errors, diags.len);
        for (diags) |diag| try std.testing.expectEqual(@as(anyerror, error.InvalidViewAnnotation), @as(anyerror, diag.err));
    }
}
