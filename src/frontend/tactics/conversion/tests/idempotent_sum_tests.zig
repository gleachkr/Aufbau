//! `conversion?` over small idempotent sums (`fixtures/idempotent_sum.mm0`):
//! goals whose conversion is found at once, but whose proof chain needs a
//! rewrite read over a sum that shows its variable in more than one way.

const helpers = @import("../../../tactic/tests/helpers.zig");
const std = helpers.std;
const types = helpers.types;
const conversionSuggestions = helpers.conversionSuggestions;
const expectConversionCompiles = helpers.expectConversionCompiles;

const theory = @embedFile("../fixtures/idempotent_sum.mm0");

/// Carries equations across `↔`, so the checker reads lines modulo the
/// laws of `+`.
const wff_relation =
    \\term bi (a b: wff): wff;
    \\infixl bi: $<->$ prec 10;
    \\--| @relation wff bi bi_refl bi_trans bi_symm mpbi
    \\axiom bi_refl (a: wff): $ a <-> a $;
    \\axiom bi_trans (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
    \\axiom bi_symm (a b: wff): $ a <-> b $ > $ b <-> a $;
    \\axiom mpbi (a b: wff): $ a <-> b $ > $ a $ > $ b $;
    \\--| @congr
    \\axiom eq_congr (a b c d: prog): $ a = b $ > $ c = d $ > $ (a = c) <-> (b = d) $;
    \\
;

fn expectFound(comptime prelude: []const u8, comptime hyps: []const u8, comptime goal: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = prelude ++ "theorem t (a b c d e x y z: prog)" ++ hyps ++ ": $ " ++ goal ++ " $;\n";
    const proof_src = "t\n---\ngoal: $ " ++ goal ++ " $ by conversion?\n";
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion? goes on when a rewrite writes a sum the chain has passed" {
    // The chain leaves `e` against two rules, through `e + e`; the next
    // rewrite shows `e + e` again and has to use its node's own term.
    try expectFound(theory ++ wff_relation, "", "e = ((e + e) * 1 + 0) * 1 + 0");
}

test "conversion? explains an idempotence step whose variable stands for a member and for a sum" {
    // `p + p = p` with one `p` a member and the other a sum equal to it.
    try expectFound(
        theory ++ wff_relation,
        " (h: $ a = d + c + a $)",
        "d + a = d + ((d + (c + 0)) + ((d + c) + a))",
    );
}

test "conversion? reads a unit step's variable as the whole rest of the sum" {
    // `p + 0 = p` over `a + a + a + 0`: read as `a + a`, `p` would leave
    // an `a` over.
    try expectFound(
        theory ++ wff_relation,
        " (h1: $ b = (c + b) + 1 $) (h2: $ e = 1 + f c $)",
        "a = (0 + 0) * (1 * (1 + 1)) + ((a + a) + a)",
    );
}

test "conversion? does not take a sum a bare variable stands for as left over" {
    // Both sides of `p + 0 = p` over `0 + c + c + c + c` seemed to leave
    // `c + c`, a step no line can state.
    try expectFound(theory, "", "c = (0 * 1 + (c + c)) + ((c + c) + 0 * 1)");
}

test "conversion? explains sums of a class that holds sums of itself" {
    // Every sum of `b`'s class can be written as many others.
    try expectFound(
        theory ++ wff_relation,
        " (h1: $ b = b + a + x $) (h2: $ b = a + c $) (h3: $ a = c + a $)",
        "f (y + x + b + c + a) = f y + f b + f x + f (c + a)",
    );
}

test "conversion? reads the copies of an idempotence step over what it left over" {
    // The step matched some of the members and left the others. Reading
    // `p` as the first member that can be `p` leaves the wrong ones.
    try expectFound(theory ++ wff_relation, "", "a = ((a + a) + (a + a)) + (a + a) * 1");
    try expectFound(
        theory ++ wff_relation,
        " (h: $ d = e + a $)",
        "d + 0 = (d + 0) + ((d + 0) + 0)",
    );
}

test "conversion? shares out a sum's members so that every variable gets some" {
    // `c * (q + r)` over a sum of `e = 1 + e`: a reading of `q` that takes
    // two members can leave none that are `r`.
    try expectFound(
        theory ++ wff_relation,
        " (h: $ e = 1 + e $)",
        "c * (e + 0) = c * ((1 + e) + 0) + (0 + 0)",
    );
}
