//! `conversion?` over relations stated in a frame: `G ⇒ A = B` and
//! `G ⇒ p ↔ q`, with one call at the goal's `G`.

const helpers = @import("../../../tactic/tests/helpers.zig");
const std = helpers.std;
const types = helpers.types;
const conversionSuggestions = helpers.conversionSuggestions;
const expectConversionCompiles = helpers.expectConversionCompiles;

/// Without a `weaken` rule: a context cannot be cut down.
const theory_base =
    \\delimiter $ ( ) $;
    \\sort obj;
    \\sort fml;
    \\sort hyps;
    \\provable sort seq;
    \\term eq (a b: obj): fml;
    \\term iff (p q: fml): fml;
    \\term mem (a b: obj): fml;
    \\term and (p q: fml): fml;
    \\term emp: hyps;
    \\term one (p: fml): hyps;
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
    \\--| @relation fml iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (G: hyps) (p: fml): $ entails G (iff p p) $;
    \\axiom iff_sym (G: hyps) (p q: fml): $ entails G (iff p q) $ > $ entails G (iff q p) $;
    \\axiom iff_trans (G: hyps) (p q r: fml):
    \\  $ entails G (iff p q) $ > $ entails G (iff q r) $ > $ entails G (iff p r) $;
    \\axiom iff_mp (G: hyps) (p q: fml):
    \\  $ entails G (iff p q) $ > $ entails G p $ > $ entails G q $;
    \\--| @congr
    \\axiom mem_congr (G: hyps) (a a2 b b2: obj):
    \\  $ entails G (eq a a2) $ > $ entails G (eq b b2) $ >
    \\  $ entails G (iff (mem a b) (mem a2 b2)) $;
    \\--| @congr
    \\axiom and_congr (G: hyps) (p p2 q q2: fml):
    \\  $ entails G (iff p p2) $ > $ entails G (iff q q2) $ >
    \\  $ entails G (iff (and p q) (and p2 q2)) $;
    \\term all {x: obj} (p: fml x): fml;
    \\--| @congr
    \\axiom all_congr (G: hyps) {x: obj} (p q: fml x):
    \\  $ entails G (iff p q) $ > $ entails G (iff (all x p) (all x q)) $;
    \\--| @conversion ltr
    \\axiom and_idem (G: hyps) (p: fml): $ entails G (iff (and p p) p) $;
    \\--| @conversion hypothesis
    \\axiom ax (G: hyps) (p: fml): $ entails (cat G (one p)) p $;
    \\
;

const theory = theory_base ++
    \\--| @conversion weaken
    \\axiom weaken (G H: hyps) (p: fml): $ entails G p $ > $ entails (cat G H) p $;
    \\
;

/// The fact rules come first, as in a theory whose logic is laid down
/// before its equality.
const theory_facts_first =
    \\delimiter $ ( ) $;
    \\sort obj;
    \\sort fml;
    \\--| @hole _hyps
    \\sort hyps;
    \\provable sort seq;
    \\term eq (a b: obj): fml;
    \\term iff (p q: fml): fml;
    \\term mem (a b: obj): fml;
    \\term emp: hyps;
    \\term one (p: fml): hyps;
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
    \\--| @relation obj eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (G: hyps) (a: obj): $ entails G (eq a a) $;
    \\axiom eq_sym (G: hyps) (a b: obj): $ entails G (eq a b) $ > $ entails G (eq b a) $;
    \\axiom eq_trans (G: hyps) (a b c: obj):
    \\  $ entails G (eq a b) $ > $ entails G (eq b c) $ > $ entails G (eq a c) $;
    \\--| @relation fml iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (G: hyps) (p: fml): $ entails G (iff p p) $;
    \\axiom iff_sym (G: hyps) (p q: fml): $ entails G (iff p q) $ > $ entails G (iff q p) $;
    \\axiom iff_trans (G: hyps) (p q r: fml):
    \\  $ entails G (iff p q) $ > $ entails G (iff q r) $ > $ entails G (iff p r) $;
    \\axiom iff_mp (G: hyps) (p q: fml):
    \\  $ entails G (iff p q) $ > $ entails G p $ > $ entails G q $;
    \\--| @congr
    \\axiom mem_congr (G: hyps) (a a2 b b2: obj):
    \\  $ entails G (eq a a2) $ > $ entails G (eq b b2) $ >
    \\  $ entails G (iff (mem a b) (mem a2 b2)) $;
    \\
;

fn contains(haystack: []const u8, needle: []const u8) bool {
    return std.mem.indexOf(u8, haystack, needle) != null;
}

test "conversion in a frame: a hypothesis of the context rewrites a fact" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++
        \\theorem main (G: hyps) (A B a: obj) (p: fml)
        \\  (h: $ entails (cat G (one (eq A B))) (and (mem a A) p) $):
        \\  $ entails (cat G (one (eq A B))) (and (mem a B) p) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (eq A B))) (and (mem a B) p) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    try std.testing.expect(contains(replacement, "by ax"));
    try std.testing.expect(contains(replacement, "by mem_congr"));
    try std.testing.expect(contains(replacement, "by iff_mp"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: an equation goal from a line in a smaller context" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++
        \\theorem main (G: hyps) (A B a: obj) (p: fml)
        \\  (h: $ entails G (eq A B) $):
        \\  $ entails (cat G (one p)) (iff (mem a A) (mem a B)) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one p)) (iff (mem a A) (mem a B)) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    try std.testing.expect(contains(found.items[0].replacement, "by weaken [#1]"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: a line that states a step is cited, not written again" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++
        \\theorem main (G: hyps) (p: fml) (a b c: obj) (h: $ entails G (eq a b) $):
        \\  $ entails (cat G (one p)) (iff (mem a c) (mem b c)) $;
    ;
    const proof_src =
        \\main
        \\----
        \\r: $ entails (cat G (one p)) (eq a b) $ by weaken [#1]
        \\goal: $ entails (cat G (one p)) (iff (mem a c) (mem b c)) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    // The hypothesis is at `G`; `r` already states it at the goal's
    // context, so no `weaken` line is written. `c` stays as it is: its
    // reflexivity is cited in place and takes no line.
    try std.testing.expectEqualStrings("mem_congr [r, eq_refl []]", replacement);
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: two arguments that change share one congruence line" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++
        \\theorem main (G: hyps) (a b c d: obj)
        \\  (h1: $ entails G (eq a b) $) (h2: $ entails G (eq c d) $):
        \\  $ entails G (iff (mem a c) (mem b d)) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails G (iff (mem a c) (mem b d)) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    // Lifting each argument on its own takes two congruence lines and a
    // transitivity line.
    try std.testing.expectEqualStrings(
        "mem_congr [#1, #2]",
        found.items[0].replacement,
    );
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: a line at another context is not a fact" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // `h` assumes more than the goal does, so it proves nothing at `G`.
    const mm0_src = theory ++
        \\theorem main (G: hyps) (A B a: obj) (p: fml)
        \\  (h: $ entails (cat G (one p)) (eq A B) $):
        \\  $ entails G (iff (mem a A) (mem a B)) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails G (iff (mem a A) (mem a B)) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

// Under `all x` the congruence's context may not mention `x`: lines there
// are written at the goal's context less its members about `x`, and the
// result is weakened back.

test "conversion in a frame: a rule rewrites under a binder the context mentions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++
        \\theorem main (G: hyps) {x: obj}:
        \\  $ entails (cat G (one (mem x x)))
        \\      (iff (all x (and (mem x x) (mem x x))) (all x (mem x x))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (mem x x))) (iff (all x (and (mem x x) (mem x x))) (all x (mem x x))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    try std.testing.expect(contains(replacement, "by all_congr"));
    try std.testing.expect(contains(replacement, "by weaken"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: a hypothesis not about the bound variable is used under the binder" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++
        \\theorem main (G: hyps) {x: obj} (A B: obj):
        \\  $ entails (cat (cat G (one (eq A B))) (one (mem x x)))
        \\      (iff (all x (mem x A)) (all x (mem x B))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat (cat G (one (eq A B))) (one (mem x x))) (iff (all x (mem x A)) (all x (mem x B))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    try std.testing.expect(contains(replacement, "by ax"));
    try std.testing.expect(contains(replacement, "by all_congr"));
    try std.testing.expect(contains(replacement, "by weaken"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: a hypothesis about the bound variable is not used under the binder" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // `x = B` is about the outer `x`, and says nothing of the bound one.
    const mm0_src = theory ++
        \\theorem main (G: hyps) {x: obj} (B: obj):
        \\  $ entails (cat G (one (eq x B)))
        \\      (iff (all x (mem x x)) (all x (mem B B))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (eq x B))) (iff (all x (mem x x)) (all x (mem B B))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

test "conversion in a frame: without a weaken rule the binder stays closed" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory_base ++
        \\theorem main (G: hyps) {x: obj}:
        \\  $ entails (cat G (one (mem x x)))
        \\      (iff (all x (and (mem x x) (mem x x))) (all x (mem x x))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (mem x x))) (iff (all x (and (mem x x) (mem x x))) (all x (mem x x))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

/// Rules that bind a variable their context may not mention.
const binder_rules =
    \\--| @conversion ltr
    \\axiom all_and (G: hyps) {x: obj} (p q: fml x):
    \\  $ entails G (iff (all x (and p q)) (and (all x p) (all x q))) $;
    \\term some {x: obj} (p: fml x): fml;
    \\--| @conversion ltr
    \\axiom all_some (G: hyps) {x: obj} (p q: fml x):
    \\  $ entails G (iff p q) $ > $ entails G (iff (all x (and p q)) (some x p)) $;
    \\
;

test "conversion in a frame: a rule binding a variable the context mentions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ binder_rules ++
        \\theorem main (G: hyps) {x: obj} (A: obj):
        \\  $ entails (cat G (one (mem x x)))
        \\      (iff (all x (and (mem x x) (mem x A))) (and (all x (mem x x)) (all x (mem x A)))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (mem x x))) (iff (all x (and (mem x x) (mem x A))) (and (all x (mem x x)) (all x (mem x A)))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    try std.testing.expect(contains(replacement, "by all_and"));
    try std.testing.expect(contains(replacement, "by weaken"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: a premise of a binding rule from a hypothesis not about its variable" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ binder_rules ++
        \\theorem main (G: hyps) {x: obj} (A B: obj):
        \\  $ entails (cat (cat G (one (eq A B))) (one (mem x x)))
        \\      (iff (all x (and (mem x A) (mem x B))) (some x (mem x A))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat (cat G (one (eq A B))) (one (mem x x))) (iff (all x (and (mem x A) (mem x B))) (some x (mem x A))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    try std.testing.expect(contains(replacement, "by all_some"));
    try std.testing.expect(contains(replacement, "by weaken"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: a premise of a binding rule is not proved from a hypothesis about its variable" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ binder_rules ++
        \\theorem main (G: hyps) {x: obj} (B: obj):
        \\  $ entails (cat G (one (eq x B)))
        \\      (iff (all x (and (mem x x) (mem x B))) (some x (mem x x))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (eq x B))) (iff (all x (and (mem x x) (mem x B))) (some x (mem x x))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

test "conversion in a frame: without a weaken rule a binding rule is not used" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory_base ++ binder_rules ++
        \\theorem main (G: hyps) {x: obj} (A: obj):
        \\  $ entails (cat G (one (mem x x)))
        \\      (iff (all x (and (mem x x) (mem x A))) (and (all x (mem x x)) (all x (mem x A)))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (mem x x))) (iff (all x (and (mem x x) (mem x A))) (and (all x (mem x x)) (all x (mem x A)))) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

/// An AC operator, a `@compute` rule and a conditional rule, all stated
/// in the frame.
const more_rules =
    \\term z: obj;
    \\term f (a: obj): obj;
    \\term un (a b: obj): obj;
    \\term pick (a b: obj): obj;
    \\--| @congr
    \\axiom f_congr (G: hyps) (a a2: obj):
    \\  $ entails G (eq a a2) $ > $ entails G (eq (f a) (f a2)) $;
    \\--| @congr
    \\axiom un_congr (G: hyps) (a a2 b b2: obj):
    \\  $ entails G (eq a a2) $ > $ entails G (eq b b2) $ >
    \\  $ entails G (eq (un a b) (un a2 b2)) $;
    \\--| @conversion assoc
    \\axiom un_assoc (G: hyps) (a b c: obj):
    \\  $ entails G (eq (un (un a b) c) (un a (un b c))) $;
    \\--| @conversion comm
    \\axiom un_comm (G: hyps) (a b: obj): $ entails G (eq (un a b) (un b a)) $;
    \\--| @compute ltr
    \\axiom f_z (G: hyps): $ entails G (eq (f z) z) $;
    \\--| @conversion ltr
    \\axiom pick_mem (G: hyps) (a b: obj):
    \\  $ entails G (mem a b) $ > $ entails G (eq (pick a b) a) $;
    \\
;

fn expectFound(
    arena: *std.heap.ArenaAllocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    cited: []const []const u8,
) !void {
    var found = try conversionSuggestions(arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    for (cited) |needle| {
        try std.testing.expect(contains(found.items[0].replacement, needle));
    }
    try expectConversionCompiles(arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: an AC rearrangement" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ more_rules ++
        \\theorem main (G: hyps) (a b c: obj):
        \\  $ entails G (eq (un (un a b) c) (un c (un b a))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails G (eq (un (un a b) c) (un c (un b a))) $ by conversion?
        \\
    ;
    try expectFound(&arena, mm0_src, proof_src, &.{"by un_comm"});
}

test "conversion in a frame: an AC rearrangement under a binder the context mentions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ more_rules ++
        \\theorem main (G: hyps) {x: obj} (a b: obj):
        \\  $ entails (cat G (one (mem x x)))
        \\      (iff (all x (mem x (un a b))) (all x (mem x (un b a)))) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (mem x x))) (iff (all x (mem x (un a b))) (all x (mem x (un b a)))) $ by conversion?
        \\
    ;
    try expectFound(&arena, mm0_src, proof_src, &.{ "by un_comm", "by weaken" });
}

test "conversion in a frame: a @compute rule folds" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ more_rules ++
        \\theorem main (G: hyps): $ entails G (eq (f (f z)) z) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails G (eq (f (f z)) z) $ by conversion?
        \\
    ;
    try expectFound(&arena, mm0_src, proof_src, &.{ "by f_z", "by f_congr" });
}

test "conversion in a frame: a conditional rule's premise from a hypothesis of the context" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ more_rules ++
        \\theorem main (G: hyps) (a b: obj):
        \\  $ entails (cat G (one (mem a b))) (eq (pick a b) a) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails (cat G (one (mem a b))) (eq (pick a b) a) $ by conversion?
        \\
    ;
    try expectFound(&arena, mm0_src, proof_src, &.{ "by ax", "by pick_mem" });
}

test "conversion in a frame: a conditional rule's premise is not met without the hypothesis" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory ++ more_rules ++
        \\theorem main (G: hyps) (a b: obj): $ entails G (eq (pick a b) a) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails G (eq (pick a b) a) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

// A calculus with a context: conversion `entails G (conv a b)` stated in
// a frame, substitution pushed by bare `@rewrite` rules. The checker
// replays those on any line once the bare congruences reach through
// `conv` and `entails`.
const calc_head =
    \\delimiter $ ( ) $;
    \\sort tm;
    \\sort fml;
    \\sort hyps;
    \\provable sort seq;
    \\term teq (a b: tm): seq;
    \\term fiff (p q: fml): seq;
    \\term heq (G H: hyps): seq;
    \\term jeq (s t: seq): seq;
    \\term conv (a b: tm): fml;
    \\term entails (G: hyps) (p: fml): seq;
    \\term c: tm;
    \\term d: tm;
    \\term app (f a: tm): tm;
    \\term lam {x: tm} (b: tm x): tm;
    \\term sb {x: tm} (a: tm) (b: tm x): tm;
    \\--| @relation tm teq teq_refl teq_trans teq_sym _
    \\axiom teq_refl (a: tm): $ teq a a $;
    \\axiom teq_trans (a b c: tm): $ teq a b $ > $ teq b c $ > $ teq a c $;
    \\axiom teq_sym (a b: tm): $ teq a b $ > $ teq b a $;
    \\--| @relation fml fiff fiff_refl fiff_trans fiff_sym _
    \\axiom fiff_refl (p: fml): $ fiff p p $;
    \\axiom fiff_trans (p q r: fml): $ fiff p q $ > $ fiff q r $ > $ fiff p r $;
    \\axiom fiff_sym (p q: fml): $ fiff p q $ > $ fiff q p $;
    \\--| @relation hyps heq heq_refl heq_trans heq_sym _
    \\axiom heq_refl (G: hyps): $ heq G G $;
    \\axiom heq_trans (G H K: hyps): $ heq G H $ > $ heq H K $ > $ heq G K $;
    \\axiom heq_sym (G H: hyps): $ heq G H $ > $ heq H G $;
    \\--| @relation seq jeq jeq_refl jeq_trans jeq_sym jeq_mp
    \\axiom jeq_refl (s: seq): $ jeq s s $;
    \\axiom jeq_trans (s t u: seq): $ jeq s t $ > $ jeq t u $ > $ jeq s u $;
    \\axiom jeq_sym (s t: seq): $ jeq s t $ > $ jeq t s $;
    \\axiom jeq_mp (s t: seq): $ jeq s t $ > $ s $ > $ t $;
    \\--| @congr
    \\axiom app_teq (f f2 a a2: tm): $ teq f f2 $ > $ teq a a2 $ > $ teq (app f a) (app f2 a2) $;
    \\--| @congr
    \\axiom sb_teq {x: tm} (a a2: tm) (b b2: tm x):
    \\  $ teq a a2 $ > $ teq b b2 $ > $ teq (sb x a b) (sb x a2 b2) $;
    \\--| @congr
    \\axiom lam_teq {x: tm} (b b2: tm x): $ teq b b2 $ > $ teq (lam x b) (lam x b2) $;
    \\--| @congr
    \\axiom conv_teq (a a2 b b2: tm): $ teq a a2 $ > $ teq b b2 $ > $ fiff (conv a b) (conv a2 b2) $;
;

const calc_entails =
    \\--| @congr
    \\axiom entails_jeq (G H: hyps) (p q: fml):
    \\  $ heq G H $ > $ fiff p q $ > $ jeq (entails G p) (entails H q) $;
    \\
;

const calc_rules =
    \\--| @rewrite
    \\--| @conversion ltr
    \\axiom sb_app {x: tm} (a: tm) (f g: tm x):
    \\  $ teq (sb x a (app f g)) (app (sb x a f) (sb x a g)) $;
    \\--| @rewrite
    \\--| @conversion ltr
    \\axiom sb_var {x: tm} (a: tm): $ teq (sb x a x) a $;
    \\--| @rewrite
    \\--| @conversion ltr
    \\axiom sb_c {x: tm} (a: tm): $ teq (sb x a c) c $;
    \\--| @rewrite
    \\--| @conversion ltr
    \\axiom sb_d {x: tm} (a: tm): $ teq (sb x a d) d $;
    \\--| @relation tm conv conv_refl conv_trans conv_sym _
    \\axiom conv_refl (G: hyps) (a: tm): $ entails G (conv a a) $;
    \\axiom conv_sym (G: hyps) (a b: tm): $ entails G (conv a b) $ > $ entails G (conv b a) $;
    \\axiom conv_trans (G: hyps) (a b e: tm):
    \\  $ entails G (conv a b) $ > $ entails G (conv b e) $ > $ entails G (conv a e) $;
    \\--| @congr
    \\axiom app_conv (G: hyps) (f f2 a a2: tm):
    \\  $ entails G (conv f f2) $ > $ entails G (conv a a2) $ >
    \\  $ entails G (conv (app f a) (app f2 a2)) $;
    \\--| @conversion ltr
    \\axiom beta (G: hyps) {x: tm} (a: tm) (b: tm x):
    \\  $ entails G (conv (app (lam x b) a) (sb x a b)) $;
    \\
;

const calc = calc_head ++ calc_entails ++ calc_rules;

fn calcCase(comptime theory_src: []const u8, comptime goal: []const u8) [2][]const u8 {
    return .{
        theory_src ++ "theorem main (G: hyps) {x y: tm}:\n  $ " ++ goal ++ " $;\n",
        "main\n----\ngoal: $ " ++ goal ++ " $ by conversion?\n",
    };
}

test "conversion in a frame: a rule line states the result of the rewrites after it" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = calcCase(calc, "entails G (conv (app (lam x (app x x)) c) (app c c))");
    var found = try conversionSuggestions(&arena, case[0], case[1], .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    // The goal line itself is cited by `beta`, stating the normal form;
    // no line cites a rewrite.
    try std.testing.expectEqualStrings("beta", replacement);
    try expectConversionCompiles(&arena, case[0], case[1], found.items[0]);
}

test "conversion in a frame: rewrites alone are one reflexivity line" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = calcCase(calc, "entails G (conv (sb x c (app x d)) (app c d))");
    var found = try conversionSuggestions(&arena, case[0], case[1], .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    try std.testing.expectEqualStrings("conv_refl", replacement);
    try expectConversionCompiles(&arena, case[0], case[1], found.items[0]);
}

test "conversion in a frame: rewrites after a rule line beneath a congruence" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = calcCase(calc, "entails G (conv (app d (app (lam x x) c)) (app d c))");
    try expectFound(&arena, case[0], case[1], &.{
        "$ entails G (conv (app (lam x x) c) c) $ by beta",
        "by app_conv",
    });
}

test "conversion in a frame: a line that states a step before its rewrites is cited" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = calc ++
        \\theorem main (G: hyps) {x y: tm}:
        \\  $ entails G (conv (app d (app (lam x x) c)) (app d c)) $;
    ;
    const proof_src =
        \\main
        \\----
        \\h: $ entails G (conv (app (lam x x) c) (sb x c x)) $ by beta
        \\goal: $ entails G (conv (app d (app (lam x x) c)) (app d c)) $ by conversion?
        \\
    ;
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    // The step would be stated `conv (app (lam x x) c) c`: `h` says so
    // once its substitution is carried out.
    try std.testing.expect(contains(replacement, ", h]"));
    try std.testing.expect(!contains(replacement, "by beta"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: two redexes, each with its rewrites" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = calcCase(
        calc,
        "entails G (conv (app (lam x (app x d)) (app (lam y y) c)) (app c d))",
    );
    var found = try conversionSuggestions(&arena, case[0], case[1], .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    try std.testing.expect(!contains(found.items[0].replacement, "sb_"));
    try expectConversionCompiles(&arena, case[0], case[1], found.items[0]);
}

test "conversion in a frame: no rewrite is replayed without a congruence through the frame" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = calcCase(
        calc_head ++ calc_rules,
        "entails G (conv (app (lam x (app x x)) c) (app c c))",
    );
    var found = try conversionSuggestions(&arena, case[0], case[1], .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

// Arrows-only categories. A retraction `g ∘ f = dom f` gives `x = y` from
// `f ∘ x = f ∘ y`: lines of that proof, once known, make `x` and `y` equal
// in the graph, and a proof of one of them must not lean on that.
const arrows =
    \\delimiter $ ( ) $;
    \\--| @vars x y
    \\sort mor;
    \\sort fml;
    \\sort hyps;
    \\provable sort seq;
    \\term eq (a b: mor): fml;
    \\term comp (f g: mor): mor;
    \\term dom (f: mor): mor;
    \\term cod (f: mor): mor;
    \\term emp: hyps;
    \\term one (p: fml): hyps;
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
    \\--| @relation mor eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (G: hyps) (a: mor): $ entails G (eq a a) $;
    \\axiom eq_sym (G: hyps) (a b: mor): $ entails G (eq a b) $ > $ entails G (eq b a) $;
    \\axiom eq_trans (G: hyps) (a b c: mor):
    \\  $ entails G (eq a b) $ > $ entails G (eq b c) $ > $ entails G (eq a c) $;
    \\--| @congr
    \\axiom comp_eq (G: hyps) (f g h k: mor):
    \\  $ entails G (eq f g) $ > $ entails G (eq h k) $ >
    \\  $ entails G (eq (comp f h) (comp g k)) $;
    \\--| @congr
    \\axiom dom_eq (G: hyps) (f g: mor):
    \\  $ entails G (eq f g) $ > $ entails G (eq (dom f) (dom g)) $;
    \\--| @congr
    \\axiom cod_eq (G: hyps) (f g: mor):
    \\  $ entails G (eq f g) $ > $ entails G (eq (cod f) (cod g)) $;
    \\--| @conversion hypothesis
    \\axiom ax (G: hyps) (p: fml): $ entails (cat G (one p)) p $;
    \\--| @conversion weaken
    \\axiom weaken (G H: hyps) (p: fml): $ entails G p $ > $ entails (cat G H) p $;
    \\--| @conversion both
    \\axiom assoc (G: hyps) (f g h: mor):
    \\  $ entails G (eq (comp (comp f g) h) (comp f (comp g h))) $;
    \\--| @conversion ltr
    \\axiom unit_cod (G: hyps) (f: mor): $ entails G (eq (comp (cod f) f) f) $;
    \\
;

const retract_hyps =
    \\theorem main (G: hyps) (f g x y: mor)
    \\  (h1: $ entails G (eq (cod x) (dom f)) $)
    \\  (h2: $ entails G (eq (cod y) (dom f)) $)
    \\  (h3: $ entails G (eq (comp f x) (comp f y)) $)
    \\  (r: $ entails G (eq (comp g f) (dom f)) $)
    \\  (c: $ entails G (eq (comp g (comp f x)) (comp g (comp f y))) $)
    \\  (cx: $ entails G (eq (comp (comp g f) x) x) $)
    \\
;

test "conversion in a frame: a step of a proof that two terms are equal, with the other step known" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = arrows ++ retract_hyps ++
        \\  : $ entails G (eq (comp (comp g f) y) y) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails G (eq (comp (comp g f) y) y) $ by conversion?
        \\
    ;
    try expectFound(&arena, mm0_src, proof_src, &.{
        "$ entails G (eq (comp (cod y) y) y) $ by unit_cod",
    });
}

test "conversion in a frame: two terms are equal by facts that do not assume it" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = arrows ++ retract_hyps ++
        \\  (cy: $ entails G (eq (comp (comp g f) y) y) $):
        \\  $ entails G (eq x y) $;
    ;
    const proof_src =
        \\main
        \\----
        \\goal: $ entails G (eq x y) $ by conversion?
        \\
    ;
    // `comp g (comp f x)` becomes `comp g (comp f y)` by the hypothesis
    // that states it, not part by part from `x = y`.
    try expectFound(&arena, mm0_src, proof_src, &.{
        ", #5]",
        "$ entails G (eq x y) $ by eq_trans",
    });
}

test "conversion in a frame: an equation between bound variables" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = arrows ++
        \\term all {x: mor} (p: fml x): fml;
        \\term imp (p q: fml): fml;
        \\axiom imp_intro (G: hyps) (p q: fml):
        \\  $ entails (cat G (one p)) q $ > $ entails G (imp p q) $;
        \\axiom all_intro (G: hyps) {x: mor} (p: fml x):
        \\  $ entails G p $ > $ entails G (all x p) $;
        \\def symm {.x .y: mor}: fml = $ all x (all y (imp (eq x y) (eq y x))) $;
        \\theorem main (G: hyps): $ entails G symm $;
    ;
    const proof_src =
        \\main
        \\----
        \\l1: $ entails (cat G (one (eq x y))) (eq y x) $ by conversion?
        \\l2: $ entails G (imp (eq x y) (eq y x)) $ by imp_intro [l1]
        \\l3: $ entails G (all y (imp (eq x y) (eq y x))) $ by all_intro [l2]
        \\goal: $ entails G symm $ by all_intro [l3]
        \\
    ;
    try expectFound(&arena, mm0_src, proof_src, &.{
        "$ entails (cat G (one (eq x y))) (eq x y) $ by ax",
        "by eq_sym [l1_1]",
    });
}

// What lets the checker move a statement between two spellings of one
// context: a relation on statements with transport, and congruences
// through `entails` and `cat`.
const moved =
    \\term fiff (p q: fml): seq;
    \\term jeq (s t: seq): seq;
    \\--| @relation fml fiff fiff_refl fiff_trans fiff_sym _
    \\axiom fiff_refl (p: fml): $ fiff p p $;
    \\axiom fiff_trans (p q r: fml): $ fiff p q $ > $ fiff q r $ > $ fiff p r $;
    \\axiom fiff_sym (p q: fml): $ fiff p q $ > $ fiff q p $;
    \\--| @relation seq jeq jeq_refl jeq_trans jeq_sym jeq_mp
    \\axiom jeq_refl (s: seq): $ jeq s s $;
    \\axiom jeq_trans (s t u: seq): $ jeq s t $ > $ jeq t u $ > $ jeq s u $;
    \\axiom jeq_sym (s t: seq): $ jeq s t $ > $ jeq t s $;
    \\axiom jeq_mp (s t: seq): $ jeq s t $ > $ s $ > $ t $;
    \\--| @congr
    \\axiom entails_jeq (G H: hyps) (p q: fml):
    \\  $ heq G H $ > $ fiff p q $ > $ jeq (entails G p) (entails H q) $;
    \\--| @congr
    \\axiom cat_congr (G G2 H H2: hyps): $ heq G G2 $ > $ heq H H2 $ > $ heq (cat G H) (cat G2 H2) $;
    \\axiom cat_unit (a: hyps): $ heq (cat emp a) a $;
    \\
;

fn contextCase(
    comptime theory_src: []const u8,
    comptime have: []const u8,
    comptime want: []const u8,
) [2][]const u8 {
    const goal = "entails " ++ want ++ " (iff (mem a A) (mem a B))";
    return .{
        theory_src ++ "theorem main (G: hyps) (A B a: obj) (p q: fml)\n" ++
            "  (h: $ entails " ++ have ++ " (eq A B) $):\n  $ " ++ goal ++ " $;\n",
        "main\n----\ngoal: $ " ++ goal ++ " $ by conversion?\n",
    };
}

// `and R R` and `R` are already equal by the two hypotheses when
// `and_idem` fires, and those hypotheses are about `x`: beneath the binder
// only the rule's own step joins them.
fn idempotentUnderBinder(comptime first: []const u8, comptime second: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const goal = "entails (cat (cat G (one (iff " ++ first ++
        " (mem x x)))) (one (iff " ++ second ++
        " (mem x x)))) (iff (all x (and R R)) (all x R))";
    const mm0_src = theory ++ moved ++
        "theorem main (G: hyps) {x: obj} (R: fml):\n  $ " ++ goal ++ " $;\n";
    const proof_src = "main\n----\ngoal: $ " ++ goal ++ " $ by conversion?\n";
    var found = try conversionSuggestions(&arena, mm0_src, proof_src, .{});
    defer found.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, found.status);
    const replacement = found.items[0].replacement;
    try std.testing.expect(contains(replacement, "by and_idem"));
    try std.testing.expect(contains(replacement, "by all_congr"));
    try std.testing.expect(!contains(replacement, "by ax"));
    try expectConversionCompiles(&arena, mm0_src, proof_src, found.items[0]);
}

test "conversion in a frame: a rule that returns its variable, beneath a binder, after hypotheses joined its sides" {
    try idempotentUnderBinder("(and R R)", "R");
    try idempotentUnderBinder("R", "(and R R)");
}

test "conversion in a frame: a line at the same context in another order" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // No weaken rule is needed: nothing is added.
    const case = contextCase(
        theory_base ++ moved,
        "(cat (one p) (one q))",
        "(cat (one q) (one p))",
    );
    try expectFound(&arena, case[0], case[1], &.{"#1]"});
}

test "conversion in a frame: a line at the same context with a member repeated" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = contextCase(
        theory_base ++ moved,
        "(cat (cat G (one p)) (one p))",
        "(cat G (one p))",
    );
    try expectFound(&arena, case[0], case[1], &.{"#1]"});
}

test "conversion in a frame: a line at the same context with the unit" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = contextCase(theory_base ++ moved, "(cat emp G)", "G");
    try expectFound(&arena, case[0], case[1], &.{"#1]"});
}

test "conversion in a frame: a repeated member does not count as two" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // `p, p` holds one member of `p, q`: the line is weakened.
    const case = contextCase(
        theory ++ moved,
        "(cat (one p) (one p))",
        "(cat (one p) (one q))",
    );
    try expectFound(&arena, case[0], case[1], &.{"by weaken [#1]"});
}

test "conversion in a frame: without a weaken rule a smaller context is not used" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = contextCase(
        theory_base ++ moved,
        "(one p)",
        "(cat (one p) (one q))",
    );
    var found = try conversionSuggestions(&arena, case[0], case[1], .{});
    defer found.deinit();
    try std.testing.expect(found.status != types.SearchStatus.found);
}

// Equality of objects is equality of their classes, by definition, and
// `ceq0` is equality of classes at the empty context.
const image_theory =
    \\delimiter $ ( ) $;
    \\sort obj;
    \\sort cls;
    \\sort fml;
    \\sort hyps;
    \\provable sort seq;
    \\term cv (a: obj): cls;
    \\term ceq (A B: cls): fml;
    \\def eq (a b: obj): fml = $ ceq (cv a) (cv b) $;
    \\term iff (p q: fml): fml;
    \\term mem (a: obj) (B: cls): fml;
    \\term emp: hyps;
    \\term one (p: fml): hyps;
    \\term heq (G H: hyps): seq;
    \\term entails (G: hyps) (p: fml): seq;
    \\def ceq0 (A B: cls): seq = $ entails emp (ceq A B) $;
    \\--| @relation hyps heq heq_refl heq_trans heq_sym _
    \\axiom heq_refl (G: hyps): $ heq G G $;
    \\axiom heq_trans (G H K: hyps): $ heq G H $ > $ heq H K $ > $ heq G K $;
    \\axiom heq_sym (G H: hyps): $ heq G H $ > $ heq H G $;
    \\--| @acui cat_assoc cat_comm emp cat_idem
    \\term cat (G H: hyps): hyps;
    \\axiom cat_assoc (a b c: hyps): $ heq (cat (cat a b) c) (cat a (cat b c)) $;
    \\axiom cat_comm (a b: hyps): $ heq (cat a b) (cat b a) $;
    \\axiom cat_idem (a: hyps): $ heq (cat a a) a $;
    \\--| @relation cls ceq0 ceq0_refl ceq0_trans ceq0_sym _
    \\axiom ceq0_refl (A: cls): $ ceq0 A A $;
    \\axiom ceq0_sym (A B: cls): $ ceq0 A B $ > $ ceq0 B A $;
    \\axiom ceq0_trans (A B C: cls): $ ceq0 A B $ > $ ceq0 B C $ > $ ceq0 A C $;
    \\--| @relation cls ceq ceq_refl ceq_trans ceq_sym _
    \\axiom ceq_refl (G: hyps) (A: cls): $ entails G (ceq A A) $;
    \\axiom ceq_sym (G: hyps) (A B: cls): $ entails G (ceq A B) $ > $ entails G (ceq B A) $;
    \\axiom ceq_trans (G: hyps) (A B C: cls):
    \\  $ entails G (ceq A B) $ > $ entails G (ceq B C) $ > $ entails G (ceq A C) $;
    \\--| @relation obj eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (G: hyps) (a: obj): $ entails G (eq a a) $;
    \\axiom eq_sym (G: hyps) (a b: obj): $ entails G (eq a b) $ > $ entails G (eq b a) $;
    \\axiom eq_trans (G: hyps) (a b c: obj):
    \\  $ entails G (eq a b) $ > $ entails G (eq b c) $ > $ entails G (eq a c) $;
    \\--| @relation fml iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (G: hyps) (p: fml): $ entails G (iff p p) $;
    \\axiom iff_sym (G: hyps) (p q: fml): $ entails G (iff p q) $ > $ entails G (iff q p) $;
    \\axiom iff_trans (G: hyps) (p q r: fml):
    \\  $ entails G (iff p q) $ > $ entails G (iff q r) $ > $ entails G (iff p r) $;
    \\axiom iff_mp (G: hyps) (p q: fml):
    \\  $ entails G (iff p q) $ > $ entails G p $ > $ entails G q $;
    \\--| @congr
    \\axiom mem_congr (G: hyps) (a a2: obj) (B B2: cls):
    \\  $ entails G (eq a a2) $ > $ entails G (ceq B B2) $ >
    \\  $ entails G (iff (mem a B) (mem a2 B2)) $;
    \\--| @conversion hypothesis
    \\axiom ax (G: hyps) (p: fml): $ entails (cat G (one p)) p $;
    \\--| @conversion weaken
    \\axiom weaken (G H: hyps) (p: fml): $ entails G p $ > $ entails (cat G H) p $;
    \\
;

fn imageCase(
    comptime statement: []const u8,
    comptime goal: []const u8,
) [2][]const u8 {
    return .{
        image_theory ++ moved ++ "theorem main " ++ statement ++ ":\n  $ " ++ goal ++ " $;\n",
        "main\n----\ngoal: $ " ++ goal ++ " $ by conversion?\n",
    };
}

test "conversion in a frame: a relation defined at the images of its sides, the images equal by two lines" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = imageCase(
        "(G: hyps) (a b: obj) (C D: cls)\n" ++
            "  (h1: $ entails G (ceq (cv a) D) $) (h2: $ entails G (ceq (cv b) D) $)\n" ++
            "  (h3: $ entails G (mem a C) $)",
        "entails G (mem b C)",
    );
    try expectFound(&arena, case[0], case[1], &.{
        "goal_2: $ entails G (ceq (cv a) (cv b)) $ by ceq_trans [#1, goal_1]",
        "by mem_congr [goal_2, ceq_refl []]",
    });
}

test "conversion in a frame: a hypothesis of the context about the images of two terms" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const goal = "entails (cat (one (ceq (cv a) (cv b))) (one (mem a C))) (mem b C)";
    const case = imageCase("(a b: obj) (C: cls)", goal);
    try expectFound(&arena, case[0], case[1], &.{ "by ax", "by mem_congr [goal_1, ceq_refl []]" });
}

test "conversion in a frame: a relation defined as a statement at the empty context is read there" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // h1 is `entails emp (ceq (cv a) (cv b))` by definition: a fact of
    // the frame at the empty context, which is every context's part.
    const case = imageCase(
        "(G: hyps) (a b: obj) (C: cls) (p: fml)\n" ++
            "  (h1: $ ceq0 (cv a) (cv b) $) (h2: $ entails (cat G (one p)) (mem a C) $)",
        "entails (cat G (one p)) (mem b C)",
    );
    try expectFound(&arena, case[0], case[1], &.{
        "goal_1: $ entails (cat G (one p)) (ceq (cv a) (cv b)) $ by weaken [#1]",
        "by mem_congr [goal_1, ceq_refl []]",
    });
}

test "conversion in a frame: a statement at the empty context serves a context that is a variable" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = imageCase(
        "(G: hyps) (a b: obj) (C: cls)\n" ++
            "  (h1: $ ceq0 (cv a) (cv b) $) (h2: $ entails G (mem a C) $)",
        "entails G (mem b C)",
    );
    try expectFound(&arena, case[0], case[1], &.{
        "goal_1: $ entails G (ceq (cv a) (cv b)) $ by weaken [#1]",
    });
}

test "conversion in a frame: fact rules declared before the relation serve its frame" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();

    const member_mm0 = theory_facts_first ++
        \\theorem main (G: hyps) (A B a: obj)
        \\  (h: $ entails (cat G (one (eq A B))) (mem a A) $):
        \\  $ entails (cat G (one (eq A B))) (mem a B) $;
    ;
    const member_proof =
        \\main
        \\----
        \\goal: $ entails (cat G (one (eq A B))) (mem a B) $ by conversion?
        \\
    ;
    var member = try conversionSuggestions(&arena, member_mm0, member_proof, .{});
    defer member.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, member.status);
    try std.testing.expect(contains(member.items[0].replacement, "by ax"));
    try expectConversionCompiles(&arena, member_mm0, member_proof, member.items[0]);

    const smaller_mm0 = theory_facts_first ++
        \\theorem main (G: hyps) (A B a: obj) (p: fml)
        \\  (h: $ entails G (eq A B) $):
        \\  $ entails (cat G (one p)) (iff (mem a A) (mem a B)) $;
    ;
    const smaller_proof =
        \\main
        \\----
        \\goal: $ entails (cat G (one p)) (iff (mem a A) (mem a B)) $ by conversion?
        \\
    ;
    var smaller = try conversionSuggestions(&arena, smaller_mm0, smaller_proof, .{});
    defer smaller.deinit();
    try std.testing.expectEqual(types.SearchStatus.found, smaller.status);
    try std.testing.expect(contains(smaller.items[0].replacement, "by weaken [#1]"));
    try expectConversionCompiles(&arena, smaller_mm0, smaller_proof, smaller.items[0]);
}

test "conversion in a frame: a context hole nothing fixes is reported as one" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = theory_facts_first ++
        \\theorem main (G: hyps) (A B a: obj) (p: fml)
        \\  (h: $ entails G (eq A B) $):
        \\  $ entails (cat G (one p)) (iff (mem a A) (mem a B)) $;
    ;
    // `weaken` takes its premise at any part of the goal's context.
    const proof_src =
        \\main
        \\----
        \\l1: $ entails _hyps (iff (mem a A) (mem a B)) $ by conversion?
        \\goal: $ entails (cat G (one p)) (iff (mem a A) (mem a B)) $ by weaken [l1]
        \\
    ;
    var missed = try conversionSuggestions(&arena, mm0_src, proof_src, .{ .status_detail = true });
    defer missed.deinit();
    try std.testing.expect(missed.status != types.SearchStatus.found);
    const detail = missed.status_detail orelse return error.MissingStatusDetail;
    try std.testing.expect(contains(detail, "a hole that the rest of the proof does not fix"));
}
