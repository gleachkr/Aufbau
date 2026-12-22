//! Commutative-ring normalization by `conversion?` (task #242): `@acui`
//! on `+` and `*`, `@compute ltr` for the ring identities, and `@congr`
//! plumbing. The theory is `fixtures/commutative_ring.mm0`; each test
//! appends one theorem and drives a single `conversion?` search over it.
//! The cases pin the two egraph fixes the Cardano spike needed: a fold
//! whose target re-interns to the folded node must not consume the redex,
//! and a binder already bound by a structured pattern member must not
//! enumerate every sub-multiset of a long bag.

const helpers = @import("../../../tactic/tests/helpers.zig");
const std = helpers.std;
const types = helpers.types;
const conversionSuggestions = helpers.conversionSuggestions;
const expectConversionCompiles = helpers.expectConversionCompiles;

const theory = @embedFile("../fixtures/commutative_ring.mm0");

/// The ring theory extended with inverses and division (`def div`
/// unfolds, `mul_inv` fires under `a ≠ 0`), for Cardano's formula in
/// radical form. `neg_add` is left out so a test can enroll it its own
/// way: as `@conversion ltr` it costs nothing (6 ms, 150 lines for the
/// theorem below), as a `@compute` fold it distributes every negated
/// sum and builds mutually negated classes the extraction then has to
/// route through (0.55 s, 275 lines).
const radical_theory = @embedFile("../fixtures/radical_ring.mm0");

fn expectFoundAndCompiles(
    comptime statement: []const u8,
    comptime goal: []const u8,
) !void {
    try expectFoundAndCompilesIn(theory, statement, goal);
}

fn expectFoundAndCompilesIn(
    comptime base: []const u8,
    comptime statement: []const u8,
    comptime goal: []const u8,
) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = base ++ statement;
    const proof_src = "thm\n---\ngoal: $ " ++ goal ++ " $ by conversion?\n";
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{
        .status_detail = true,
    });
    defer found.deinit();
    if (found.status != .found) {
        std.debug.print("status: {s}\n{s}\n", .{
            @tagName(found.status),
            found.status_detail orelse "",
        });
        return error.ConversionMiss;
    }
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

// Binomial cube. After `distrib` fires once on `(u + v) * ((u + v) * (u
// + v))`, the product class also holds the expanded sum, and the next
// `distrib` match with `a` bound to a single factor and the rest as
// extension flattens back to the very node it fired on. Before the
// self-loop outcome that no-op counted as the node's one reduction and
// the fold stalled after two rounds.
test "ring conversion?: binomial cube (fold self-loop is not a reduction)" {
    try expectFoundAndCompiles(
        \\theorem thm (u v: R): $ (u + v) * (u + v) * (u + v)
        \\  = u * u * u + u * u * v + u * u * v + u * u * v
        \\  + u * v * v + u * v * v + u * v * v + v * v * v $;
    ,
        \\(u + v) * (u + v) * (u + v)
        \\  = u * u * u + u * u * v + u * u * v + u * u * v
        \\  + u * v * v + u * v * v + u * v * v + v * v * v
    );
}

// `add_neg` (`a + -a = 0`) on a fourteen-member sum: `-a` binds `a` to
// the negated sub-sum's class first, so the bare `a` member must find a
// sub-multiset denoting that class. Before `assignPreboundBinder` the
// matcher materialized every sub-multiset of the remaining members
// (2^13 bags) and hit the node cap; now the candidates are the bound
// class's own bag nodes.
test "ring conversion?: pre-bound binder cancels a sub-sum without enumerating subsets" {
    try expectFoundAndCompiles(
        \\theorem thm (a b c d e f g h i j k l m n: R):
        \\  $ a + b + c + d + e + f + g + h + i + j + k + l + m
        \\    + -(a + b + c + d + e + f + g + h + i + j + k + l) + n
        \\    = m + n $;
    ,
        \\a + b + c + d + e + f + g + h + i + j + k + l + m
        \\    + -(a + b + c + d + e + f + g + h + i + j + k + l) + n
        \\    = m + n
    );
}

// Cardano's substitution in textbook form. The written goal `(u+v)^3 +
// p*(u+v)` is a sum whose first member's class acquires the expanded
// product, so re-adding the written formula after saturation splices
// past the written tree and interns to the flat sum: extraction must
// start from the seed-time term re-paired to the current member order.
test "ring conversion?: Cardano substitution (extraction from the refreshed seed term)" {
    try expectFoundAndCompiles(
        \\theorem thm (u v p q: R)
        \\  (hp: $ p = -(3 * u * v) $)
        \\  (hq: $ u * u * u + v * v * v = -q $):
        \\  $ (u + v) * (u + v) * (u + v) + p * (u + v) = -q $;
    ,
        \\(u + v) * (u + v) * (u + v) + p * (u + v) = -q
    );
}

// Hypotheses spliced into the goal sum, then `add_neg` and `add_zero`
// on the debris. `add_zero` (`a + 0 = a`) puts `{q, q, q, 0}` and its
// residual `{q, q, q}` in one class, and the debris bag is the older
// node. Rendering the binder `a` as a sub-bag used to keep the first
// candidate that claimed fully — the enclosing bag itself — leaving no
// member for the pattern's `0`; the chain then failed to extract.
test "ring conversion?: residual binder skips a sub-bag that starves later pattern members" {
    try expectFoundAndCompiles(
        \\theorem thm (u v w q s: R)
        \\  (hu: $ u * u * u = q + s $)
        \\  (hv: $ v * v * v = q + -s $)
        \\  (hw: $ w * w * w = q $):
        \\  $ u * u * u + v * v * v + w * w * w = 3 * q $;
    ,
        \\u * u * u + v * v * v + w * w * w = 3 * q
    );
}

// Cardano's formula in radical form: the cubes of `u` and `v` are given
// as `-(q/2) ± s`, so their classes hold a product bag AND a sum. A
// product of such factors used to intern straight to its flat member
// list, and a `distrib` target whose summand class already held a sum
// was recorded as a flat sum too; the 2-member pattern then had no node
// to lay over and the conversion was found but never extracted.
// Intern-time splicing now keeps the nested node beside the flat twin.
test "ring conversion?: radical Cardano (nested node kept at intern-time splicing)" {
    try expectFoundAndCompilesIn(radical_theory,
        \\theorem thm (u v p q s: R)
        \\  (hp: $ p = -(3 * u * v) $)
        \\  (hu: $ u * u * u = -(q / 2) + s $)
        \\  (hv: $ v * v * v = -(q / 2) + -s $):
        \\  $ (u + v) * (u + v) * (u + v) + p * (u + v) = -q $;
    ,
        \\(u + v) * (u + v) * (u + v) + p * (u + v) = -q
    );
}

// The same theorem with `neg_add` enrolled as a FOLD. Its firings leave
// the goal class self-containing (`-q = 3uv² + vp + 0 + (-q)` after `add_neg`),
// and an `add_zero` edge whose binder is bound to that very class then
// rendered its bare-binder side over the creating node: the binder took
// the self member and the rest passed as leftovers the other side did
// not state, so the lowering declined the step. Both sides must now
// agree on their extension, and a binder bound to the bag's own class
// tries the sub-bag decompositions before the self member. About half a
// second in ReleaseFast.
test "ring conversion?: radical Cardano with neg_add (self-containing goal class)" {
    try expectFoundAndCompilesIn(radical_theory,
        \\--| @compute ltr
        \\axiom neg_add (a b: R): $ -(a + b) = -a + -b $;
        \\theorem thm (u v p q s: R)
        \\  (hp: $ p = -(3 * u * v) $)
        \\  (hu: $ u * u * u = -(q / 2) + s $)
        \\  (hv: $ v * v * v = -(q / 2) + -s $):
        \\  $ (u + v) * (u + v) * (u + v) + p * (u + v) = -q $;
    ,
        \\(u + v) * (u + v) * (u + v) + p * (u + v) = -q
    );
}

// A hypothesis that rewrites a PROPER sub-sum of the goal into structure a
// rule needs as one member. The goal is seeded flat before the pool union
// lands, so `x + y` is two members of `{x, y, w, v}`; its class holds
// `-w`, but `add_neg`'s `-a` matched members only. The structured member
// now claims the sub-bag covering that class's own sum, and the union
// anchors on the regrouped twin `{(x + y), w, v}`.
test "ring conversion?: sub-bag claim cancels a hypothesis-rewritten sub-sum" {
    try expectFoundAndCompiles(
        \\theorem thm (x y w v: R) (h: $ x + y = -w $): $ x + y + w + v = v $;
    ,
        \\x + y + w + v = v
    );
}

// The zero instance: `add_zero`'s `0` claims the sub-sum whose class holds
// `0`. A tiny graph — the zero-class blow-up (#244) needs a bag with a
// zero-valued MEMBER, which folds create inside larger sums.
test "ring conversion?: sub-bag claim absorbs a sub-sum equal to zero" {
    try expectFoundAndCompiles(
        \\theorem thm (x y v: R) (h: $ x + y = 0 $): $ x + y + v = v $;
    ,
        \\x + y + v = v
    );
}

// A product whose factor class acquired a sum: `distrib`'s `(b + c)`
// claims the `u * u` sub-product and matches the sum its class holds.
test "ring conversion?: sub-bag claim distributes through a hypothesis-rewritten sub-product" {
    try expectFoundAndCompiles(
        \\theorem thm (u q s: R) (h: $ u * u = -q + s $): $ u * u * u = -q * u + s * u $;
    ,
        \\u * u * u = -q * u + s * u
    );
}

// A goal equal to zero (#244). Once the cancellation cascade joins the
// left side with zero's class, each `0 + rest` intermediate is twinned
// through the classes the hypotheses put sums into, and a twin used to
// fire its own copy of the cascade's redex in a different pair order —
// every intermediate spawned a second chain, twinned in turn: thousands
// of nodes, eleven seconds. A node and its twins now share one fold
// ledger entry.
test "ring conversion?: Cardano substitution as a goal equal to zero" {
    try expectFoundAndCompiles(
        \\theorem thm (u v p q: R)
        \\  (hp: $ p = -(3 * u * v) $)
        \\  (hq: $ q = -(u * u * u + v * v * v) $):
        \\  $ (u + v) * (u + v) * (u + v) + p * (u + v) + q = 0 $;
    ,
        \\(u + v) * (u + v) * (u + v) + p * (u + v) + q = 0
    );
}

// The Cardano resolvent: `u³v³ = (-(p/3))³` from `s² = (q/2)² + (p/3)³` and
// the two cubes, with `neg_add` as `@conversion ltr`. Cancelling `(q/2)²`
// against `-(q/2)²` leaves the goal class self-containing (`-(p/3)³ =
// (q/2)² + -(q/2)² + -(p/3)³`), so a proof about one of its members must
// not take that member to equal the class's other terms. The chain also
// crosses a `div` opening into a product bag, which the checker's ACUI
// comparison has to see through (`normalizer/acui/target.zig`).
test "ring conversion?: resolvent (a class that contains itself)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = radical_theory ++
        \\--| @conversion ltr
        \\axiom neg_add (a b: R): $ -(a + b) = -a + -b $;
        \\theorem resolvent (u v p q s: R)
        \\  (hs: $ s * s = (q / 2) * (q / 2) + (p / 3) * (p / 3) * (p / 3) $)
        \\  (hu: $ u * u * u = -(q / 2) + s $)
        \\  (hv: $ v * v * v = -(q / 2) + -s $):
        \\  $ (u * u * u) * (v * v * v) = -(p / 3) * -(p / 3) * -(p / 3) $;
        \\
    ;
    const proof_src =
        \\resolvent
        \\---------
        \\prod: $ (u * u * u) * (v * v * v) = (-(q / 2) + s) * (-(q / 2) + -s) $ by mul_congr [#2, #3]
        \\goal: $ (u * u * u) * (v * v * v) = -(p / 3) * -(p / 3) * -(p / 3) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{
        .status_detail = true,
    });
    defer found.deinit();
    if (found.status != .found) {
        std.debug.print("status: {s}\n{s}\n", .{
            @tagName(found.status),
            found.status_detail orelse "",
        });
        return error.ConversionMiss;
    }
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

// The Cardano proof case keeps, above each proof, the `conversion?` line
// that generated it. Put each line back in place of its proof and every
// search must succeed again, and the filled file must compile and verify.
// `halves` pins how a rule's variable may be read off the chain: the
// variable `a` stands in the step `a / 2 = a * inv 2` while `a = a / 2 +
// a / 2` is being proved, which needs nothing of that equation.
test "ring conversion?: the Cardano proof case's conversion? lines find their proofs again" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const cwd = std.Io.Dir.cwd();
    const mm0_src = try cwd.readFileAlloc(std.testing.io, "tests/proof_cases/cardano.mm0", allocator, .unlimited);
    const auf = try cwd.readFileAlloc(std.testing.io, "tests/proof_cases/cardano.auf", allocator, .unlimited);

    // Each block's pasted proof (its `goal_N` lines and final `goal`
    // line) gives way to the line in the comment above the block.
    var live: std.ArrayList(u8) = .empty;
    var pending: ?[]const u8 = null;
    var markers: usize = 0;
    var lines = std.mem.splitScalar(u8, auf, '\n');
    while (lines.next()) |line| {
        if (std.mem.startsWith(u8, line, "-- goal: ") and
            std.mem.endsWith(u8, line, " by conversion?"))
        {
            pending = line["-- ".len..];
            markers += 1;
            continue;
        }
        if (pending) |marker| {
            if (std.mem.startsWith(u8, line, "goal_") or
                std.mem.startsWith(u8, line, "goal:")) continue;
            if (line.len == 0) {
                try live.print(allocator, "{s}\n", .{marker});
                pending = null;
            }
        }
        try live.print(allocator, "{s}\n", .{line});
    }
    if (pending) |marker| try live.print(allocator, "{s}\n", .{marker});
    try std.testing.expectEqual(@as(usize, 4), markers);
    const proof_src = live.items;

    // Search every line, then splice the proofs in from the last up so
    // the earlier spans stay valid.
    var found: std.ArrayList(types.SourceSuggestion) = .empty;
    var from: usize = 0;
    while (std.mem.indexOfPos(u8, proof_src, from, "by conversion?")) |at| {
        const offset = at + "by ".len;
        from = offset;
        var result = try helpers.source.suggestionsAtSourceOffset(
            allocator,
            mm0_src,
            proof_src,
            offset,
            .{ .status_detail = true },
        );
        if (result.status != .found) {
            std.debug.print("line at {d}: {s}\n{s}\n", .{
                offset,
                @tagName(result.status),
                result.status_detail orelse "",
            });
            result.deinit();
            return error.ConversionMiss;
        }
        try found.append(allocator, result.items[0]);
    }
    try std.testing.expectEqual(markers, found.items.len);
    var spliced: []const u8 = proof_src;
    var idx = found.items.len;
    while (idx > 0) {
        idx -= 1;
        const item = found.items[idx];
        spliced = try std.mem.concat(allocator, u8, &.{
            spliced[0..item.replace_span.start],
            item.replacement,
            spliced[item.replace_span.end..],
        });
    }
    const Compiler = @import("../../../compiler.zig").Compiler;
    var compiler = Compiler.initWithProof(allocator, mm0_src, spliced);
    // Not the arena: the kernel needs the MMB tables 8-byte aligned.
    const mmb = try compiler.compileMmb(std.testing.allocator);
    defer std.testing.allocator.free(mmb);
    try @import("../../../../lib.zig").verifyPair(std.testing.allocator, mm0_src, mmb);
}

// The other side of the same rule: `neg_neg` writes its bare variable, so
// the step's result is the variable's term and the chain goes on from the
// node the firing wrote. The term the chain shows under `-(-□)` here is
// that node only through the union being proved, and taking it for the
// variable leaves the step unable to connect.
test "ring conversion?: a rule's bare-variable side is the node it wrote" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const cardano = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, "tests/proof_cases/cardano.mm0", arena.allocator(), .unlimited);
    // The field theory without Cardano's theorems: everything before the
    // paragraph that introduces the first one.
    const first = std.mem.indexOf(u8, cardano, "\ntheorem ") orelse return error.TheoryShape;
    const cut = std.mem.lastIndexOf(u8, cardano[0..first], "\n\n") orelse return error.TheoryShape;
    const mm0_src = try std.mem.concat(arena.allocator(), u8, &.{
        cardano[0 .. cut + 1],
        \\theorem thm (a b c: R) (h1: $ b = ((a * a) * (c / a)) $):
        \\  $ (- ((- a) * (1 * b))) = (a * (1 * (a * (a * (c * (inv a)))))) $;
        \\
    });
    const proof_src =
        \\thm
        \\---
        \\goal: $ (- ((- a) * (1 * b))) = (a * (1 * (a * (a * (c * (inv a)))))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{
        .status_detail = true,
    });
    defer found.deinit();
    if (found.status != .found) {
        std.debug.print("status: {s}\n{s}\n", .{
            @tagName(found.status),
            found.status_detail orelse "",
        });
        return error.ConversionMiss;
    }
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

/// The ring theory without its congruence for `↔`.
const no_bi_congr_theory = blk: {
    @setEvalBranchQuota(100_000);
    const rule =
        \\--| @congr
        \\axiom bi_congr (a b c d: wff): $ a ↔ b $ > $ c ↔ d $ > $ (a ↔ c) ↔ (b ↔ d) $;
        \\
    ;
    const at = std.mem.indexOf(u8, theory, rule).?;
    break :blk theory[0..at] ++ theory[at + rule.len ..];
};

// A chain from a hypothesis ends in a line stated `A ↔ B`, then the
// transport. The proof cites no congruence for `↔`: the line's two sides
// are written as the checker's normalizer leaves them, and the transport
// reads them off it. Asking the checker to convert the whole `↔`
// statement to that form does need the congruence, and used to keep the
// line from being written.
test "ring conversion?: a chain from a hypothesis needs no congruence for the relation it ends in" {
    // A goal that is no equation has no other route.
    const predicate =
        \\term pos (a: R): wff;
        \\--| @congr
        \\axiom pos_congr (a b: R): $ a = b $ > $ pos a ↔ pos b $;
        \\
    ;
    try expectFoundAndCompilesIn(no_bi_congr_theory, predicate ++
        \\theorem thm (u v p a b c: R) (h: $ pos (c * b * a + u * (v + p)) $):
        \\  $ pos (u * v + u * p + c * b * a) $;
    ,
        \\pos (u * v + u * p + c * b * a)
    );
    try expectFoundAndCompilesIn(no_bi_congr_theory, predicate ++
        \\theorem thm (u v p a b c: R) (h: $ pos (c * b * a * (v + p)) $):
        \\  $ pos ((v + p) * c * b * a + 0 * u) $;
    ,
        \\pos ((v + p) * c * b * a + 0 * u)
    );
    try expectFoundAndCompilesIn(no_bi_congr_theory,
        \\theorem thm (u v p a b c q: R) (h: $ c * b * a + u * (v + p) = q $):
        \\  $ u * v + u * p + c * b * a = q $;
    ,
        \\u * v + u * p + c * b * a = q
    );
    try expectFoundAndCompilesIn(no_bi_congr_theory,
        \\theorem thm (u v p q: R)
        \\  (hp: $ p = -(3 * u * v) $)
        \\  (hq: $ u * u * u + v * v * v = -q $):
        \\  $ (u + v) * (u + v) * (u + v) + p * (u + v) = -q $;
    ,
        \\(u + v) * (u + v) * (u + v) + p * (u + v) = -q
    );
}

// In the next two the chain needs `x * 1 = x` or `x + 0 = x` for an `x`
// that is itself a product. The graph joined the sides, but the step used
// to be one the chain could not write, so the goal was a miss.

test "conversion? writes a bare-variable step whose variable stands for a term of the same head" {
    // With `a = 1 * a * (a + 1)` known, the chain crosses `x * 1 = x` for
    // that product as `x`. The variable takes one member of `x * 1`: its
    // factors were tried on the members one by one first, and the places
    // that try took have to be free again for the `1`.
    try expectFoundAndCompiles(
        "theorem thm (a: R) (h: $ a = 1 * a * (a + 1) $): $ a = a * a + a * 1 * 1 $;",
        "a = a * a + a * 1 * 1",
    );
}

test "conversion? writes a bare-variable step whose variable stands for a term of another head" {
    // With `b = 0` known, the chain crosses `x + 0 = x` for a product `x`:
    // the instance is the whole product, not a sum with factors left over.
    try expectFoundAndCompilesIn(
        radical_theory,
        "theorem thm (a b c: R) (h: $ b = 0 $): $ b * -a * (b * c + -b) = c * b * (0 * -a) + 0 * -a * -b $;",
        "b * -a * (b * c + -b) = c * b * (0 * -a) + 0 * -a * -b",
    );
}
