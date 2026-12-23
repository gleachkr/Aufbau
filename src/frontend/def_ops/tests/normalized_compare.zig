const std = @import("std");
const DefOps = @import("../../def_ops.zig");
const NormalizedCompare = @import("../../normalized_compare.zig");
const CompilerDiag = @import("../../diag.zig");
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const MM0Parser = @import("../../parse_recovery.zig").MM0Parser;
const RewriteRegistry = @import("../../rewrite_registry.zig").RewriteRegistry;

const theory =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort obj;
    \\term eq (a b: obj): wff;
    \\--| @relation obj eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (a: obj): $ eq a a $;
    \\axiom eq_trans (a b c: obj): $ eq a b $ > $ eq b c $ > $ eq a c $;
    \\axiom eq_sym (a b: obj): $ eq a b $ > $ eq b a $;
    \\term bi (a b: wff): wff;
    \\--| @relation wff bi bi_refl bi_trans bi_sym mpbi
    \\axiom bi_refl (a: wff): $ bi a a $;
    \\axiom bi_trans (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
    \\axiom bi_sym (a b: wff): $ bi a b $ > $ bi b a $;
    \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
    \\term g (a: obj): obj;
    \\--| @rewrite
    \\axiom g_id (a: obj): $ eq (g a) a $;
    \\term box (a: obj): wff;
    \\
;
const box_congr =
    \\--| @congr
    \\axiom box_congr (a b: obj): $ eq a b $ > $ bi (box a) (box b) $;
    \\
;
const goal =
    \\axiom open_box (a: obj): $ box (g a) $ > $ box a $;
    \\theorem host (b: obj): $ box b $;
    \\
;

/// Matches the hypothesis of the axiom `rule_name` against the statement of
/// the theorem `host`, reading `src` only up to `host`.
fn matchHypothesis(src: []const u8, rule_name: []const u8) !bool {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var parser = MM0Parser.init(src, allocator);
    var env = GlobalEnv.init(allocator);
    var registry = RewriteRegistry.init(allocator);
    var theorem = TheoremContext.init(allocator);
    defer theorem.deinit();
    const actual = while (try parser.next()) |stmt| {
        try env.addStmt(stmt);
        const name = switch (stmt) {
            .sort => continue,
            .term => |term| term.name,
            .assertion => |assertion| assertion.name,
        };
        try registry.processAnnotations(
            &env,
            name,
            parser.last_annotations,
            parser.last_annotation_spans,
        );
        if (std.mem.eql(u8, name, "host")) {
            try theorem.seedAssertion(stmt.assertion);
            break try theorem.internParsedExpr(stmt.assertion.concl);
        }
    } else return error.MissingHost;

    const rule = &env.rules.items[env.getRuleId(rule_name).?];
    var def_ops = DefOps.Context.initWithRegistry(allocator, &theorem, &env, &registry);
    defer def_ops.deinit();
    const seeds = try allocator.alloc(DefOps.BindingSeed, rule.args.len);
    @memset(seeds, .none);
    var session = try def_ops.beginRuleMatch(rule.args, seeds);
    defer session.deinit();
    var scratch = CompilerDiag.Scratch.init(allocator);
    return try NormalizedCompare.matchTemplate(
        allocator,
        &env,
        &registry,
        &scratch,
        &session,
        rule.hyps[0],
        actual,
    );
}

test "a normalized match needs the congruence rules its proof would cite" {
    // `box (g a)` and `box b` agree once `g a` is rewritten to `a`.
    try std.testing.expect(try matchHypothesis(theory ++ box_congr ++ goal, "open_box"));
    // The normal forms agree here too, but no proof can rewrite under `box`.
    try std.testing.expectError(
        error.MissingCongruenceRule,
        matchHypothesis(theory ++ goal, "open_box"),
    );
}

test "a normalized match notes a missing relation where a dependency stops the rewrite" {
    // `h` takes a `t` that may not mention `x` and is given `x`, so `nn p`
    // stays as it is in `h x (nn p) x`. A proof would fail before that, on
    // the relation of `t`'s sort, whose symmetry law is not declared yet.
    try std.testing.expectError(error.MissingCongruenceRule, matchHypothesis(
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort obj;
        \\term bi (a b: wff): wff;
        \\--| @relation wff bi bi_refl bi_trans bi_sym mpbi
        \\axiom bi_refl (a: wff): $ bi a a $;
        \\axiom bi_trans (a b c: wff): $ bi a b $ > $ bi b c $ > $ bi a c $;
        \\axiom bi_sym (a b: wff): $ bi a b $ > $ bi b a $;
        \\axiom mpbi (a b: wff): $ bi a b $ > $ a $ > $ b $;
        \\term eq (a b: obj): wff;
        \\--| @relation obj eq eq_refl eq_trans eq_sym _
        \\axiom eq_refl (a: obj): $ eq a a $;
        \\axiom eq_trans (a b c: obj): $ eq a b $ > $ eq b c $ > $ eq a c $;
        \\term nn (a: wff): wff;
        \\--| @rewrite
        \\axiom nn_elim (a: wff): $ bi (nn a) a $;
        \\term an (a b: wff): wff;
        \\--| @congr
        \\axiom an_congr (a b c d: wff): $ bi a b $ > $ bi c d $ > $ bi (an a c) (an b d) $;
        \\term h {x: obj} (p: wff x) (t: obj): wff;
        \\--| @congr
        \\axiom h_congr {x: obj} (p q: wff x) (s t: obj):
        \\  $ bi p q $ > $ eq s t $ > $ bi (h x p s) (h x q t) $;
        \\axiom use {x: obj} (p: wff x) (q: wff): $ an (nn q) (h x (nn p) x) $ > $ q $;
        \\theorem host {x: obj} (p: wff x) (q: wff): $ an q (h x (nn p) x) $;
    , "use"));
}
