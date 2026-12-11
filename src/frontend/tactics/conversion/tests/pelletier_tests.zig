//! The equational problems of Pelletier's seventy-five (Journal of
//! Automated Reasoning 2, 1986): 58, 61 and 63–65, the last three in
//! TPTP's statements (GRP011-4, GRP010-4, GRP001-4).
//!
//! Problems 63–65 each need a term the problem does not mention, such as
//! an inverse to multiply by, and `conversion?` never invents one. So a
//! line that mentions it comes first, for `conversion?` to prove too.

const helpers = @import("../../../tactic/tests/helpers.zig");
const std = helpers.std;
const types = helpers.types;
const conversionSuggestions = helpers.conversionSuggestions;
const expectConversionCompiles = helpers.expectConversionCompiles;

const theory = @embedFile("../fixtures/group.mm0");

/// Inverses on the left, as Pelletier states the group axioms.
const left_inverses = theory ++
    \\term inv (a: G): G;
    \\--| @congr
    \\axiom inv_congr (a b: G): $ a = b $ > $ inv a = inv b $;
    \\--| @conversion ltr
    \\axiom left_inv (a: G): $ inv a * a = e $;
    \\
;

const right_inv =
    \\--| @conversion ltr
    \\axiom right_inv (a: G): $ a * inv a = e $;
    \\
;

const right_id =
    \\--| @conversion ltr
    \\axiom right_id (a: G): $ a * e = a $;
    \\
;

/// `conversion?` proves each of `lines`, the last of them the statement of
/// the theorem `thm`, from the hypotheses and the proofs it found for the
/// lines before.
fn expectProves(
    comptime base: []const u8,
    comptime theorem: []const u8,
    comptime lines: []const []const u8,
) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = base ++ theorem;
    comptime var start: []const u8 = "thm\n---\n";
    inline for (lines, 1..) |line, number| {
        start = start ++ std.fmt.comptimePrint("l{d}: $ {s} $ by conversion?\n", .{ number, line });
    }
    var proof_src: []const u8 = start;
    for (1..lines.len + 1) |number| {
        var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{ .status_detail = true });
        defer found.deinit();
        if (found.status != .found) {
            std.debug.print("line {d}: {s}\n{s}\n", .{
                number,
                @tagName(found.status),
                found.status_detail orelse "",
            });
            return error.ConversionMiss;
        }
        const suggestion = found.items[0];
        if (number == lines.len) return expectConversionCompiles(&arena, mm0_src, proof_src, suggestion);
        proof_src = try std.mem.concat(arena.allocator(), u8, &.{
            proof_src[0..suggestion.replace_span.start],
            suggestion.replacement,
            proof_src[suggestion.replace_span.end..],
        });
    }
}

// Pelletier's hypothesis is for all `x` and `y`. It cannot be a rewrite
// rule, as neither side holds the other's variable, so the instance the
// proof needs is given.
test "Pelletier 58: the two sides of an equation under one function" {
    try expectProves(theory ++
        \\term f (a: G): G;
        \\term g (a: G): G;
        \\--| @congr
        \\axiom f_congr (a b: G): $ a = b $ > $ f a = f b $;
        \\
    ,
        \\theorem thm (x y: G) (h: $ f x = g y $): $ f (f x) = f (g y) $;
    , &.{"f (f x) = f (g y)"});
}

test "Pelletier 61: associativity of four" {
    try expectProves(theory,
        \\theorem thm (x y z w: G): $ x * (y * (z * w)) = ((x * y) * z) * w $;
    , &.{"x * (y * (z * w)) = ((x * y) * z) * w"});
}

// Cancelling on the right takes inverses and an identity on the right,
// which follow from those on the left.
test "Pelletier 63: cancellation in a group" {
    try expectProves(left_inverses,
        \\theorem thm (a: G): $ a * inv a = e $;
    , &.{ "inv (inv a) * (inv a * (a * inv a)) = e", "a * inv a = e" });
    try expectProves(left_inverses ++ right_inv,
        \\theorem thm (a: G): $ a * e = a $;
    , &.{ "a * (inv a * a) = a", "a * e = a" });
    try expectProves(left_inverses ++ right_inv ++ right_id,
        \\theorem thm (b c d: G) (h: $ b * c = d * c $): $ b = d $;
    , &.{ "(b * c) * inv c = (d * c) * inv c", "b = d" });
}

test "Pelletier 64: an inverse on one side is one on the other" {
    try expectProves(left_inverses,
        \\theorem thm (b c: G) (h: $ c * b = e $): $ b * c = e $;
    , &.{ "inv c * (c * (b * c)) = e", "b * c = e" });
}

// With a line about each letter, the terms that come to equal one another
// hold each other many times over. A proof that spelled out each equation
// wherever it is used would not end. So with the last two hints for 65.
test "Pelletier 63: each letter's inverse is one on the other side too" {
    try expectProves(left_inverses,
        \\theorem thm (b c d: G) (h: $ b * c = d * c $): $ b * inv b = e $;
    , &.{
        "inv (inv c) * (inv c * (c * inv c)) = e",
        "inv (inv b) * (inv b * (b * inv b)) = e",
        "inv (inv d) * (inv d * (d * inv d)) = e",
        "c * inv c = e",
        "b * inv b = e",
    });
}

test "Pelletier 65: a group whose squares are the identity commutes" {
    const squares = theory ++
        \\--| @conversion ltr
        \\axiom square (a: G): $ a * a = e $;
        \\
    ;
    try expectProves(squares,
        \\theorem thm (a b c: G) (h: $ a * b = c $): $ b * a = c $;
    , &.{ "a * (((a * b) * (a * b)) * b) = b * a", "b * a = c" });
    try expectProves(squares,
        \\theorem thm (a b c: G) (h: $ a * b = c $) (k: $ (b * c) * c = b $): $ b * a = c $;
    , &.{"b * a = c"});
    try expectProves(squares,
        \\theorem thm (a b c: G) (h: $ a * b = c $) (k: $ b * (c * c) = b $): $ b * a = c $;
    , &.{"b * a = c"});
}
