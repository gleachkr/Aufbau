const helpers = @import("../../../tactic/tests/helpers.zig");
const search_helpers = @import("./helpers.zig");
const std = helpers.std;
const types = helpers.types;
const MetaStore = helpers.MetaStore;
const ExprId = helpers.ExprId;
const TheoremContext = helpers.TheoremContext;
const Goal = helpers.Goal;
const fixtureFor = helpers.fixtureFor;
const ContextHarness = helpers.ContextHarness;
const tunables = helpers.tunables;
const suggestionsAtNeedle = search_helpers.suggestionsAtNeedle;
const expectOffered = helpers.expectOffered;
const forward = @import("../forward.zig");

// Concrete forward chain: `pq` is fired forward on hyp #1 (`P K`),
// deriving `Q K` with recipe `pq (x := $ K $) [#1]`. The backward
// `qr` premise `Q x` is open (x does not appear in the conclusion
// `R`), so neither the pool nor concrete generation can fill it —
// only the derived ref can.
const fwd_concrete_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort obj;
    \\term P (x: obj): wff;
    \\term Q (x: obj): wff;
    \\term R: wff;
    \\term K: obj;
    \\term pr (a b: obj): obj;
    \\--| @auto forward
    \\axiom pq (x: obj): $ P x $ > $ Q x $;
    \\--| @auto forward
    \\axiom pq2 (x y: obj): $ P x $ > $ Q (pr x y) $;
    \\axiom qr (x: obj): $ Q x $ > $ R $;
    \\theorem t: $ P K $ > $ R $;
;

test "forward saturation derives a concrete ref usable by auto" {
    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_concrete_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "qr [pq [#1]]",
    });
    // `pq` fired on `P K` concretely. `pq2`'s unbound conclusion binder `y`
    // is deferred as a universal meta, deriving the family fact
    // `Q (pr K ?y)` — nothing solves `?y` here (the goal `R` never shows a
    // witness), so the family fact fails cleanly and adds no suggestion.
    try std.testing.expectEqual(@as(usize, 2), counters.derived_ref_count);
    try std.testing.expect(counters.forward_rule_attempts > 0);
    try std.testing.expectEqual(@as(usize, 1), counters.universal_metas_created);
}

// Family-fact derivation from an unbound conclusion binder (the bot_elim
// shape): `seq g bot > seq g a` fires forward on a `⊥`-style fact as
// `seq G ?a`, and a later goal solves the hole positionally — the same
// use-time discipline as a `@recover`-deferred witness. The `anything`
// rule's conclusion is a bare binder, so its surface would be a bare meta
// (an absorber, not a fact): it must derive nothing.
const fwd_family_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort jdg;
    \\sort wff;
    \\sort ctx;
    \\term seq (g: ctx) (a: wff): jdg;
    \\term bot: wff;
    \\term G: ctx;
    \\term q: wff;
    \\--| @auto forward
    \\axiom bot_elim (g: ctx) (a: wff): $ seq g bot $ > $ seq g a $;
    \\--| @auto forward
    \\axiom anything (j: jdg) (g: ctx): $ seq g bot $ > $ j $;
    \\theorem t: $ seq G bot $ > $ seq G q $;
;

test "forward family fact from unbound conclusion binder solves at the goal" {
    const proof_src =
        \\t
        \\----
        \\l1: $ seq G q $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_family_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "bot_elim [#1]",
    });
    // `bot_elim` derived the family fact; `anything`'s bare-meta surface
    // was rejected by the absorber guard.
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
}

// Forward JOIN grounding a nested source's universal meta. `genimp` fires on
// `Trigger`, deferring its unbound conclusion binder `x` to derive the universal
// FAMILY fact `imp (P ?x) (Q ?x)`. `mp` (forward) then joins that family's
// major premise with the concrete `P c`: matching the already-bound `a := P ?x`
// against `P c` grounds `?x := c` in the join overlay, so the consequent
// dereferences to the concrete fact `Q c` (`?x := c` baked as a pin on `Q c`'s
// recipe). The backward `qr` premise `Q x` (x absent from its conclusion) can
// only be filled by that derived `Q c` — so finding the proof at all proves the
// join produced a concrete consequent (without the join, no `Q` fact exists).
const fwd_join_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort obj;
    \\term imp (a b: wff): wff;
    \\term P (x: obj): wff;
    \\term Q (x: obj): wff;
    \\term Trigger: wff;
    \\term Goal: wff;
    \\term c: obj;
    \\--| @auto forward
    \\axiom genimp (x: obj): $ Trigger $ > $ imp (P x) (Q x) $;
    \\--| @auto forward
    \\axiom mp (a b: wff): $ imp a b $ > $ a $ > $ b $;
    \\axiom qr (x: obj): $ Q x $ > $ Goal $;
    \\theorem t: $ Trigger $ > $ P c $ > $ Goal $;
;

test "forward join grounds a nested family meta into a concrete fact" {
    const proof_src =
        \\t
        \\----
        \\l1: $ Goal $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_join_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // The witness `c` must ride the join into the nested family instance. The
    // checker reads it back from `#2` through `mp`'s hint, so the recipe
    // prints no pin: `qr [mp [genimp [#1], #2]]`.
    var found = false;
    for (suggestions.items) |item| {
        if (std.mem.indexOf(u8, item.replacement, "genimp [#1]") != null and
            std.mem.indexOf(u8, item.replacement, "mp ") != null)
        {
            found = true;
        }
    }
    try std.testing.expect(found);
    // Two derived facts: the `imp (P ?x) (Q ?x)` family and the join's `Q c`.
    try std.testing.expectEqual(@as(usize, 2), counters.derived_ref_count);
}

// A family fills a backward rule premise whose binders the goal pins. `mp`
// (not forward) on the goal `pf (Q c)` pins `b := Q c` and leaves `a` open,
// so its major `pf (imp a (Q c))` takes the family `pf (imp (P ?x) (Q ?x))`
// only by unifying the pinned `Q c` with `Q ?x`,
// which gives `a := P c`. No fact states the minor `pf (box (P c))`: backward
// search proves it from `R c`, so no forward join reaches the goal.
const fwd_pinned_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort jdg;
    \\sort wff;
    \\sort obj;
    \\term pf (a: wff): jdg;
    \\term imp (a b: wff): wff;
    \\term box (a: wff): wff;
    \\term P (x: obj): wff;
    \\term Q (x: obj): wff;
    \\term R (x: obj): wff;
    \\term Trigger: wff;
    \\term c: obj;
    \\--| @auto forward
    \\axiom genimp (x: obj): $ pf Trigger $ > $ pf (imp (P x) (Q x)) $;
    \\axiom mp (a b: wff): $ pf (imp a b) $ > $ pf (box a) $ > $ pf b $;
    \\axiom rp (x: obj): $ pf (R x) $ > $ pf (box (P x)) $;
    \\theorem t: $ pf Trigger $ > $ pf (R c) $ > $ pf (Q c) $;
;

test "forward family fills a backward premise by unifying its pinned binders" {
    const proof_src =
        \\t
        \\----
        \\l1: $ pf (Q c) $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_pinned_mm0,
        proof_src,
        "auto?",
        .{ .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "mp [genimp [#1], rp [#2]]",
    });
}

// Negative: the forward join must not FABRICATE a witness. Same chain as the
// join test but with NO base fact — only the implication families `imp (P ?x)
// (Q ?x)` and `imp (Q ?y) (S ?y)` are derivable from `Trigger`, and nothing
// seeds a concrete `P`/`Q`/`S`. So `Goal` (which needs some `S x`) is genuinely
// underivable (countermodel: one element, P=Q=S false). The engine must return
// no proof — search may only PROPOSE; `tryCandidate` validates, so a returned
// suggestion would have to be a real proof, which cannot exist here.
const fwd_no_anchor_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort obj;
    \\term imp (a b: wff): wff;
    \\term P (x: obj): wff;
    \\term Q (x: obj): wff;
    \\term S (x: obj): wff;
    \\term Trigger: wff;
    \\term Goal: wff;
    \\--| @auto forward
    \\axiom genPQ (x: obj): $ Trigger $ > $ imp (P x) (Q x) $;
    \\--| @auto forward
    \\axiom genQS (x: obj): $ Trigger $ > $ imp (Q x) (S x) $;
    \\--| @auto forward
    \\axiom mp (a b: wff): $ imp a b $ > $ a $ > $ b $;
    \\axiom sr (x: obj): $ S x $ > $ Goal $;
    \\theorem t: $ Trigger $ > $ Goal $;
;

test "forward join does not fabricate a witness without a base fact" {
    const proof_src =
        \\t
        \\----
        \\l1: $ Goal $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_no_anchor_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // No proof exists: the engine must offer none (and not loop/crash trying to
    // invent the impossible witness). The two implication families derive; the
    // join finds no concrete antecedent to fire on.
    try std.testing.expectEqual(@as(usize, 0), suggestions.items.len);
}

test "forward premise matching unfolds nested concrete defs on demand" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort obj;
        \\term P (x: obj): wff;
        \\term Q (x: obj): wff;
        \\term box (p: wff): wff;
        \\term R: wff;
        \\term K: obj;
        \\def folded (x: obj): wff = $ P x $;
        \\--| @auto forward
        \\axiom pq_box (x: obj): $ box (P x) $ > $ Q x $;
        \\axiom qr (x: obj): $ Q x $ > $ R $;
        \\theorem t: $ box (folded K) $ > $ R $;
    ;
    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0_src,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "qr [pq_box (x := $ K $) [#1]]",
    });
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
    try std.testing.expect(counters.forward_match_tuples > 0);
}

test "exact does not run forward saturation or use derived refs" {
    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by exact?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_concrete_mm0,
        proof_src,
        "exact?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();
    try std.testing.expectEqual(@as(usize, 0), suggestions.items.len);
    try std.testing.expectEqual(@as(usize, 0), counters.derived_ref_count);
    try std.testing.expectEqual(@as(usize, 0), counters.forward_rule_attempts);
}

// Universal-meta theory: a self-contained copy of the bench `all_elim`
// theory (no `mono` def), so the forward premise match is DIRECT (no
// unfold) and the derived shape carries the witness meta at two
// positions: `pair f ?t = pair ?t f`.
const fwd_universal_mm0 =
    \\delimiter $ ( ) [ / ] $;
    \\provable sort wff;
    \\sort obj;
    \\term imp (a b: wff): wff;
    \\infixr imp: $→$ prec 25;
    \\term iff (a b: wff): wff;
    \\infixr iff: $↔$ prec 20;
    \\term all {x: obj} (p: wff x): wff;
    \\prefix all: $∀$ prec 41;
    \\term eq (a b: obj): wff;
    \\infixl eq: $=$ prec 35;
    \\term pair (a b: obj): obj;
    \\term sb_t {x: obj} (t: obj x) (a: obj x): obj;
    \\notation sb_t {x: obj} (t: obj x) (a: obj x): obj =
    \\  ($subst$:41) x ($/$:0) t a;
    \\term sb_f {x: obj} (t: obj x) (p: wff x): wff;
    \\notation sb_f {x: obj} (t: obj x) (p: wff x): wff =
    \\  ($[$:41) x ($/$:0) t ($]$:0) p;
    \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (a: wff): $ a ↔ a $;
    \\axiom iff_trans (a b c: wff): $ a ↔ b $ > $ b ↔ c $ > $ a ↔ c $;
    \\axiom iff_sym (a b: wff): $ a ↔ b $ > $ b ↔ a $;
    \\axiom iff_mp (a b: wff): $ a ↔ b $ > $ a $ > $ b $;
    \\--| @relation obj eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (a: obj): $ a = a $;
    \\axiom eq_trans (a b c: obj): $ a = b $ > $ b = c $ > $ a = c $;
    \\axiom eq_sym (a b: obj): $ a = b $ > $ b = a $;
    \\--| @congr
    \\axiom pair_congr (a b c d: obj):
    \\  $ a = b $ > $ c = d $ > $ pair a c = pair b d $;
    \\--| @congr
    \\axiom eq_congr (a b c d: obj):
    \\  $ a = b $ > $ c = d $ > $ (a = c) ↔ (b = d) $;
    \\--| @rewrite
    \\axiom sb_t_var {x: obj} (t: obj x): $ subst x / t x = t $;
    \\--| @rewrite
    \\axiom sb_t_pair {x: obj} (t: obj x) (a b: obj x):
    \\  $ subst x / t (pair a b) = pair (subst x / t a) (subst x / t b) $;
    \\--| @rewrite
    \\axiom sb_t_irrel {x: obj} (t: obj x) (a: obj): $ subst x / t a = a $;
    \\--| @rewrite
    \\axiom sb_f_eq {x: obj} (t: obj x) (a b: obj x):
    \\  $ [x/t] (a = b) ↔ (subst x / t a = subst x / t b) $;
    \\--| @view {x: obj} (t: obj x) (p: wff x) (q: wff): $ ∀ x p $ > $ q $
    \\--| @recover t q p x
    \\--| @auto forward
    \\axiom all_elim {x: obj} (t: obj x) (p: wff x):
    \\  $ ∀ x p $ > $ [x/t] p $;
    \\theorem fwd_match {x u: obj} (f: obj):
    \\  $ ∀ x (pair f x = pair x f) $ > $ pair f u = pair u f $;
    \\theorem fwd_mismatch {x u v: obj} (f: obj):
    \\  $ ∀ x (pair f x = pair x f) $ > $ pair f u = pair v f $;
;

test "auto instantiates a universal hypothesis at a concrete goal" {
    const proof_src =
        \\fwd_match
        \\---------
        \\l1: $ pair f u = pair u f $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_universal_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // The derived use and the plain backward route both print as
    // `all_elim [#1]`: the checker reads the solved universal meta
    // (`t := u`) and the premise binders off the goal.
    try expectOffered(suggestions.items, &.{"all_elim [#1]"});
    // Forward saturation derived the one universal-meta ref.
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
    try std.testing.expectEqual(@as(usize, 1), counters.universal_metas_created);
}

test "inconsistent repeated universal meta occurrence rejects the use" {
    const proof_src =
        \\fwd_mismatch
        \\------------
        \\l1: $ pair f u = pair v f $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_universal_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();
    // The derived shape demands the same witness at both positions; the goal
    // shows u and v, so no derived use (and no other proof) exists. The
    // forward layer still ran and derived the ref — bounded clean no-result.
    try std.testing.expectEqual(@as(usize, 0), suggestions.items.len);
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
}

test "auto solves the nested forward-instantiation flagship (Stage 7)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const mm0_src = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, "tests/search_bench_cases/all_elim_forward.mm0", allocator, .unlimited);
    const proof_src =
        \\all_elim_forward_inst
        \\---------------------
        \\l1: $ (pair f u = pair f v) → (u = v) $ by auto?
    ;
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0_src,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // The forward layer unfolds `mono f` (transparent binder def), defers the
    // witness as a universal meta, and the derived ref fills the backward
    // `all_elim` premise slot; the `@recover` correspondence solves `?t := u`
    // from the goal. The hidden unfold dummies are named from the theorem's
    // unused bound vars (a, b).
    try expectOffered(suggestions.items, &.{
        "all_elim [all_elim (t := $ u $, " ++
            "p := $ ∀ a (pair f b = pair f a → b = a) $) [#1]]",
    });
    try std.testing.expect(counters.derived_ref_count > 0);
    try std.testing.expect(counters.universal_metas_created > 0);
    try std.testing.expect(counters.forward_rule_attempts > 0);
}

// Full flagship theory (bench copy) plus a conjunction, so one assembly
// must select the SAME derived ref twice at two different witnesses.
const fwd_twice_mm0 =
    \\delimiter $ ( ) [ / ] $;
    \\provable sort wff;
    \\sort obj;
    \\term imp (a b: wff): wff;
    \\infixr imp: $→$ prec 25;
    \\term iff (a b: wff): wff;
    \\infixr iff: $↔$ prec 20;
    \\term and (a b: wff): wff;
    \\infixl and: $∧$ prec 21;
    \\term all {x: obj} (p: wff x): wff;
    \\prefix all: $∀$ prec 41;
    \\term eq (a b: obj): wff;
    \\infixl eq: $=$ prec 35;
    \\term pair (a b: obj): obj;
    \\term sb_t {x: obj} (t: obj x) (a: obj x): obj;
    \\notation sb_t {x: obj} (t: obj x) (a: obj x): obj =
    \\  ($subst$:41) x ($/$:0) t a;
    \\term sb_f {x: obj} (t: obj x) (p: wff x): wff;
    \\notation sb_f {x: obj} (t: obj x) (p: wff x): wff =
    \\  ($[$:41) x ($/$:0) t ($]$:0) p;
    \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (a: wff): $ a ↔ a $;
    \\axiom iff_trans (a b c: wff): $ a ↔ b $ > $ b ↔ c $ > $ a ↔ c $;
    \\axiom iff_sym (a b: wff): $ a ↔ b $ > $ b ↔ a $;
    \\axiom iff_mp (a b: wff): $ a ↔ b $ > $ a $ > $ b $;
    \\--| @relation obj eq eq_refl eq_trans eq_sym _
    \\axiom eq_refl (a: obj): $ a = a $;
    \\axiom eq_trans (a b c: obj): $ a = b $ > $ b = c $ > $ a = c $;
    \\axiom eq_sym (a b: obj): $ a = b $ > $ b = a $;
    \\axiom and_intro (p q: wff): $ p $ > $ q $ > $ p ∧ q $;
    \\--| @congr
    \\axiom pair_congr (a b c d: obj):
    \\  $ a = b $ > $ c = d $ > $ pair a c = pair b d $;
    \\--| @congr
    \\axiom eq_congr (a b c d: obj):
    \\  $ a = b $ > $ c = d $ > $ (a = c) ↔ (b = d) $;
    \\--| @congr
    \\axiom imp_congr (a b c d: wff):
    \\  $ a ↔ b $ > $ c ↔ d $ > $ (a → c) ↔ (b → d) $;
    \\--| @congr
    \\axiom all_congr {x: obj} (p q: wff x):
    \\  $ p ↔ q $ > $ ∀ x p ↔ ∀ x q $;
    \\--| @rewrite
    \\axiom sb_t_var {x: obj} (t: obj x): $ subst x / t x = t $;
    \\--| @rewrite
    \\axiom sb_t_pair {x: obj} (t: obj x) (a b: obj x):
    \\  $ subst x / t (pair a b) = pair (subst x / t a) (subst x / t b) $;
    \\--| @rewrite
    \\axiom sb_t_other {x y: obj} (t: obj x): $ subst x / t y = y $;
    \\--| @rewrite
    \\axiom sb_t_irrel {x: obj} (t: obj x) (a: obj): $ subst x / t a = a $;
    \\--| @rewrite
    \\axiom sb_f_eq {x: obj} (t: obj x) (a b: obj x):
    \\  $ [x/t] (a = b) ↔ (subst x / t a = subst x / t b) $;
    \\--| @rewrite
    \\axiom sb_f_imp {x: obj} (t: obj x) (p q: wff x):
    \\  $ [x/t] (p → q) ↔ ([x/t] p → [x/t] q) $;
    \\--| @rewrite
    \\axiom sb_f_all {x y: obj} (t: obj x) (p: wff x y):
    \\  $ [x/t] (∀ y p) ↔ ∀ y ([x/t] p) $;
    \\--| @view {x: obj} (t: obj x) (p: wff x) (q: wff): $ ∀ x p $ > $ q $
    \\--| @recover t q p x
    \\--| @auto forward
    \\axiom all_elim {x: obj} (t: obj x) (p: wff x):
    \\  $ ∀ x p $ > $ [x/t] p $;
    \\def mono {.a .b: obj} (f: obj): wff =
    \\  $ ∀ a ∀ b ((pair f a = pair f b) → (a = b)) $;
    \\theorem fwd_twice {u v a b : obj} (f: obj):
    \\  $ mono f $ >
    \\  $ ((pair f u = pair f v) → (u = v)) ∧ ((pair f a = pair f b) → (a = b)) $;
    \\theorem fwd_nested {u v a b: obj} (f: obj):
    \\  $ ∀ a ∀ b ((pair f a = pair f b) → (a = b)) $ >
    \\  $ (pair f u = pair f v) → (u = v) $;
;

test "same derived ref is selected twice at two different witnesses" {
    const proof_src =
        \\fwd_twice
        \\---------
        \\l1: $ ((pair f u = pair f v) → (u = v)) ∧ ((pair f a = pair f b) → (a = b)) $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_twice_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // The single-layer derived ref (all_elim fired once on `mono f`) is used
    // twice in the same assembly with independent transient instantiations:
    // `?t := u` in the left conjunct and `?t := a` in the right.
    var found = false;
    for (suggestions.items) |item| {
        const r = item.replacement;
        if (std.mem.startsWith(u8, r, "and_intro [") and
            std.mem.indexOf(u8, r, "t := $ u $") != null and
            std.mem.indexOf(u8, r, "t := $ a $") != null)
        {
            found = true;
        }
    }
    try std.testing.expect(found);
    // Multi-layer saturation also fires `all_elim` on the layer-1
    // shape `∀ b (…?t…)`, deriving the fully instantiated two-hole surface
    // as a second fact.
    try std.testing.expectEqual(@as(usize, 2), counters.derived_ref_count);
}

// ============================================================
// Multi-premise and multi-layer forward saturation.
// Layered semi-naive firing over pool + derived
// sources, configurable bounds, recipe/shape dedupe, nested
// recipe materialization.
// ============================================================

// The flagship theory with an `@vars` pool for `obj`, and a theorem whose
// `obj` variables are all regular: no bound theorem variable can stand in
// for `mono`'s hidden `.a .b`, so only the pool can name them.
const fwd_pool_mm0 = blk: {
    @setEvalBranchQuota(100_000);
    const sort_decl = "sort obj;\n";
    const at = std.mem.indexOf(u8, fwd_twice_mm0, sort_decl).?;
    break :blk fwd_twice_mm0[0..at] ++ "--| @vars a b c\n" ++ fwd_twice_mm0[at..] ++
        "theorem fwd_pool (f u v: obj):\n" ++
        "  $ mono f $ > $ (pair f u = pair f v) → (u = v) $;\n";
};

test "auto names a binder def's hidden variables from the @vars pool" {
    const proof_src =
        \\fwd_pool
        \\--------
        \\l1: $ (pair f u = pair f v) → (u = v) $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_pool_mm0,
        proof_src,
        "auto?",
        .{ .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // Unused pool tokens name the unfolded dummies. The outer layer's
    // binding is trimmed: the checker reads it off the inner layer's
    // conclusion at its rewrite normal form.
    try expectOffered(suggestions.items, &.{
        "all_elim [all_elim (t := $ u $, p := $ ∀ a (pair f b = pair f a → b = a) $) [#1]]",
    });
}

// Each hypothesis `m _` hides a variable, which the forward rule `all_ex`
// keeps in what it derives, and there are more of them than a theorem has
// dependency slots (55). `N ?x` then needs a slot of its own to take its
// variable from the pool.
const fwd_slots_mm0 = blk: {
    @setEvalBranchQuota(100_000);
    var hyps: []const u8 = "";
    var arg: []const u8 = "K";
    for (0..60) |_| {
        hyps = hyps ++ " $ m " ++ arg ++ " $ >";
        arg = "(f " ++ arg ++ ")";
    }
    break :blk
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\--| @vars x
    \\sort obj;
    \\term all {x: obj} (p: wff x): wff;
    \\term ex {x: obj} (p: wff x): wff;
    \\term R (a b: obj): wff;
    \\term N (a: obj): wff;
    \\term G: wff;
    \\term K: obj;
    \\term f (a: obj): obj;
    \\def m (a: obj) (.x: obj): wff = $ all x (R a x) $;
    \\--| @auto forward
    \\axiom all_ex {x: obj} (p: wff x): $ all x p $ > $ ex x p $;
    \\axiom n (a: obj): $ N a $;
    \\axiom fresh {x: obj}: $ N x $ > $ G $;
    \\
    ++ "theorem t:" ++ hyps ++ " $ G $;\n";
};

test "forward rules leave the search its dependency slots" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_slots_mm0,
        "t\n----\nl1: $ G $ by auto?",
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();
    try expectOffered(suggestions.items, &.{"fresh [n (a := $ x $) []]"});
    try std.testing.expectEqual(@as(usize, 60), counters.derived_ref_count);
}

// Two-step chain: layer 1 fires `pq` on `P K` (deriving `Q K`), layer 2
// fires `qr` on the derived `Q K` (deriving `R K` whose recipe nests the
// layer-1 recipe). The backward `rs` premise `R x` is open (x not in the
// conclusion `S`), so only the two-layer derived ref can fill it.
const fwd_chain_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort obj;
    \\term P (x: obj): wff;
    \\term Q (x: obj): wff;
    \\term R (x: obj): wff;
    \\term S: wff;
    \\term K: obj;
    \\--| @auto forward
    \\axiom pq (x: obj): $ P x $ > $ Q x $;
    \\--| @auto forward
    \\axiom qr (x: obj): $ Q x $ > $ R x $;
    \\axiom rs (x: obj): $ R x $ > $ S $;
    \\theorem t: $ P K $ > $ S $;
;

test "two-step forward chain renders a nested recipe" {
    const proof_src =
        \\t
        \\----
        \\l1: $ S $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_chain_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "rs [qr [pq [#1]]]",
    });
    // Layer 1: `Q K`; layer 2: `R K`; layer 3 derives nothing (fixpoint —
    // a clean stop, not budget exhaustion).
    try std.testing.expectEqual(@as(usize, 2), counters.derived_ref_count);
    try std.testing.expect(counters.forward_layers_run >= 2);
    try std.testing.expect(!counters.forward_saturation_exhausted);
}

test "multi-premise forward rule fires on a source tuple" {
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort obj;
        \\term P (x: obj): wff;
        \\term Q (x: obj): wff;
        \\term R (x: obj): wff;
        \\term S: wff;
        \\term K: obj;
        \\--| @auto forward
        \\axiom pqr (x: obj): $ P x $ > $ Q x $ > $ R x $;
        \\axiom rs (x: obj): $ R x $ > $ S $;
        \\theorem t: $ P K $ > $ Q K $ > $ S $;
    ;
    const proof_src =
        \\t
        \\----
        \\l1: $ S $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0_src,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "rs [pqr [#1, #2]]",
    });
    // One tuple (#1, #2) matches both premises consistently (x := K at both
    // positions); the cross pairings reject on the shared binder.
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
}

test "duplicate derivations collapse to one derived ref" {
    // Two pool refs state the same fact `P K`; the recipe key is the source
    // EXPRESSION, so `pq` fires once, not twice.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort obj;
        \\term P (x: obj): wff;
        \\term Q (x: obj): wff;
        \\term R: wff;
        \\term K: obj;
        \\--| @auto forward
        \\axiom pq (x: obj): $ P x $ > $ Q x $;
        \\axiom qr (x: obj): $ Q x $ > $ R $;
        \\theorem t: $ P K $ > $ P K $ > $ R $;
    ;
    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0_src,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "qr [pq [#1]]",
    });
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
}

// Self-feeding loop theory: `step` derives `P (f K)`, then `P (f (f K))`,
// ... — one new fact per layer, forever. Only the bounds stop it.
const fwd_loop_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort obj;
    \\term P (x: obj): wff;
    \\term f (x: obj): obj;
    \\term K: obj;
    \\term R: wff;
    \\--| @auto forward
    \\axiom step (x: obj): $ P x $ > $ P (f x) $;
    \\theorem t: $ P K $ > $ R $;
;

test "a self-feeding forward loop stops at the count of new statements in a row" {
    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_loop_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // No proof exists. `P (f K)`, `P (f (f K))`, … state nothing that was
    // written, each built on the one before: saturation keeps as many in a
    // row as it allows and reaches a fixpoint, with no budget spent out.
    try std.testing.expectEqual(@as(usize, 0), suggestions.items.len);
    const allowed = (types.ForwardOptions{}).max_new_in_row;
    try std.testing.expectEqual(allowed, counters.derived_ref_count);
    try std.testing.expectEqual(allowed + 1, counters.forward_layers_run);
    try std.testing.expect(!counters.forward_saturation_exhausted);
}

test "the count of new statements in a row is what bounds a forward loop" {
    const proof_src =
        \\t
        \\----
        \\l1: $ R $ by auto? (new: 1)
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_loop_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    // The count is the `new:` parameter of the invocation.
    try std.testing.expectEqual(@as(usize, 0), suggestions.items.len);
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
    try std.testing.expect(!counters.forward_saturation_exhausted);
}

// Eight modus ponens steps from `A0`. Every fact on the way is the
// consequent of a hypothesis, so nothing new is ever stated.
const fwd_long_chain_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\term imp (a b: wff): wff;
    \\infixr imp: $→$ prec 25;
    \\term A0: wff;
    \\term A1: wff;
    \\term A2: wff;
    \\term A3: wff;
    \\term A4: wff;
    \\term A5: wff;
    \\term A6: wff;
    \\term A7: wff;
    \\term A8: wff;
    \\--| @auto forward
    \\axiom mp (p q: wff): $ p → q $ > $ p $ > $ q $;
    \\theorem t: $ A0 $ > $ A0 → A1 $ > $ A1 → A2 $ > $ A2 → A3 $ > $ A3 → A4 $ >
    \\  $ A4 → A5 $ > $ A5 → A6 $ > $ A6 → A7 $ > $ A7 → A8 $ > $ A8 $;
;

test "a chain through statements that occur runs to its end" {
    const proof_src =
        \\t
        \\----
        \\l1: $ A8 $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_long_chain_mm0,
        proof_src,
        "auto?",
        .{
            .counters = &counters,
            // No new statement is needed, so none is allowed.
            .generate = .{ .enabled = true, .forward = .{ .max_new_in_row = 0 } },
        },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "mp [#9, mp [#8, mp [#7, mp [#6, mp [#5, mp [#4, mp [#3, mp [#2, #1]]]]]]]]",
    });
    try std.testing.expectEqual(@as(usize, 8), counters.derived_ref_count);
    try std.testing.expectEqual(@as(usize, 9), counters.forward_layers_run);
    try std.testing.expect(!counters.forward_saturation_exhausted);
}

// The same chain under a context. What a fact `G ⊢ A1` states is `A1`,
// which was written; the fact as a whole was not. The theory's
// `@auto judgement` is what says so.
fn judgementChainFacts(comptime mark: []const u8) !usize {
    const mm0 =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\sort ctx;
        \\term imp (a b: wff): wff;
        \\infixr imp: $→$ prec 25;
        \\
    ++ mark ++
        \\term nd (g: ctx) (a: wff): wff;
        \\infixl nd: $⊢$ prec 0;
        \\term G: ctx;
        \\term A0: wff;
        \\term A1: wff;
        \\term A2: wff;
        \\term A3: wff;
        \\term A4: wff;
        \\--| @auto forward
        \\axiom mp (g: ctx) (p q: wff): $ g ⊢ p → q $ > $ g ⊢ p $ > $ g ⊢ q $;
        \\theorem t: $ G ⊢ A0 $ > $ G ⊢ A0 → A1 $ > $ G ⊢ A1 → A2 $ > $ G ⊢ A2 → A3 $ >
        \\  $ G ⊢ A3 → A4 $ > $ G ⊢ A4 $;
    ;
    const proof_src =
        \\t
        \\----
        \\l1: $ G ⊢ A4 $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0,
        proof_src,
        "auto?",
        .{
            .counters = &counters,
            .generate = .{ .enabled = true, .forward = .{ .max_new_in_row = 0 } },
        },
    );
    defer suggestions.deinit();
    try std.testing.expect(!counters.forward_saturation_exhausted);
    return counters.derived_ref_count;
}

test "under a declared judgement a fact states the judgement's statement arguments" {
    try std.testing.expectEqual(@as(usize, 4), try judgementChainFacts("--| @auto judgement a\n"));
    // Unmarked, each fact is a formula of its own, written nowhere.
    try std.testing.expectEqual(@as(usize, 0), try judgementChainFacts(""));
}

test "a judgement's statement sort is a sort of formulas, whatever sort is provable" {
    // The judgement has a sort of its own, so `wff` is not provable. `=`
    // relates terms: `A = C` is nothing new. `∧` joins formulas: no
    // conjunction of the hypotheses is kept.
    const mm0 =
        \\delimiter $ ( ) $;
        \\sort wff;
        \\sort tm;
        \\sort ctx;
        \\provable sort seq;
        \\term eq (a b: tm): wff;
        \\infixl eq: $=$ prec 50;
        \\term and (a b: wff): wff;
        \\infixr and: $∧$ prec 30;
        \\--| @auto judgement a
        \\term nd (g: ctx) (a: wff): seq;
        \\infixl nd: $⊢$ prec 0;
        \\term G: ctx;
        \\term A: tm;
        \\term B: tm;
        \\term C: tm;
        \\term R: wff;
        \\--| @auto forward
        \\axiom eq_trans (g: ctx) (a b c: tm): $ g ⊢ a = b $ > $ g ⊢ b = c $ > $ g ⊢ a = c $;
        \\--| @auto forward
        \\axiom and_intro (g: ctx) (a b: wff): $ g ⊢ a $ > $ g ⊢ b $ > $ g ⊢ a ∧ b $;
        \\theorem t: $ G ⊢ A = B $ > $ G ⊢ B = C $ > $ G ⊢ R $;
    ;
    const proof_src =
        \\t
        \\----
        \\l1: $ G ⊢ R $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0,
        proof_src,
        "auto?",
        .{
            .counters = &counters,
            .generate = .{ .enabled = true, .forward = .{ .max_new_in_row = 0 } },
        },
    );
    defer suggestions.deinit();
    try std.testing.expectEqual(@as(usize, 0), suggestions.items.len);
    try std.testing.expectEqual(@as(usize, 1), counters.derived_ref_count);
    try std.testing.expect(!counters.forward_saturation_exhausted);
}

// A step that feeds itself: from `P x` (here `pair f x = pair x f`) to `P`
// of a larger term.
const fwd_step_mm0 = fwd_twice_mm0 ++
    \\--| @auto forward
    \\axiom mp (p q: wff): $ p → q $ > $ p $ > $ q $;
    \\theorem step {x: obj} (f c: obj):
    \\  $ ∀ x ((pair f x = pair x f) → (pair f (pair f x) = pair (pair f x) f)) $ >
    \\  $ pair f c = pair c f $ > $ pair c c = c $;
;

fn stepFactCount(max_new_in_row: usize) !usize {
    const proof_src =
        \\step
        \\----
        \\l1: $ pair c c = c $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_step_mm0,
        proof_src,
        "auto?",
        .{
            .counters = &counters,
            .generate = .{ .enabled = true, .forward = .{ .max_new_in_row = max_new_in_row } },
        },
    );
    defer suggestions.deinit();
    try std.testing.expectEqual(@as(usize, 0), suggestions.items.len);
    try std.testing.expect(!counters.forward_saturation_exhausted);
    return counters.derived_ref_count;
}

test "a pattern's bound variable stands for what was written, one level" {
    // What occurs: the step with a meta for `x`, and its consequent at `c`
    // and at `pair f c`, the two terms the hypotheses write. The consequent
    // at `pair f (pair f c)` is a new statement, and so is each one after.
    try std.testing.expectEqual(@as(usize, 3), try stepFactCount(0));
    try std.testing.expectEqual(@as(usize, 4), try stepFactCount(1));
    try std.testing.expectEqual(@as(usize, 6), try stepFactCount(3));
}

test "two-layer derived ref solves a shared hole in both recipe layers" {
    // The nested universal sits directly in the hypothesis (no def unfold).
    // Layer 1 derives `∀ b ((pair f ?t = pair f b) → (?t = b))`; layer 2
    // fires on that shape, deriving `(pair f ?t = pair f ?t2) → (?t = ?t2)`
    // with the layer-1 hole ?t shared. The goal-direct use solves ?t := u,
    // ?t2 := v in ONE walk. The search validates the rendered two-layer
    // recipe; the printed line keeps only the inner witness `t := u`.
    const proof_src =
        \\fwd_nested
        \\----------
        \\l1: $ (pair f u = pair f v) → (u = v) $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_twice_mm0,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try expectOffered(suggestions.items, &.{
        "all_elim [all_elim (t := $ u $) [#1]]",
    });
    try std.testing.expectEqual(@as(usize, 2), counters.derived_ref_count);
    try std.testing.expectEqual(@as(usize, 2), counters.universal_metas_created);
}

// Each rule binds `x` beside a `c`, joined with any hypothesis. `plain` and
// `renames` take a `c` that does not depend on `x`, so `x` may not occur in
// it; `dependent` takes one that may hold it.
const fwd_bound_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\--| @vars y
    \\sort obj;
    \\term P (x: obj): wff;
    \\term R: wff;
    \\term R2: wff;
    \\term R3 (x: obj): wff;
    \\term bind {x: obj}: wff;
    \\term iff (p q: wff): wff;
    \\term all {x: obj} (p: wff x): wff;
    \\term sb {x: obj} (y: obj) (p: wff x): wff;
    \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
    \\axiom iff_refl (p: wff): $ iff p p $;
    \\axiom iff_trans (p q r: wff): $ iff p q $ > $ iff q r $ > $ iff p r $;
    \\axiom iff_sym (p q: wff): $ iff p q $ > $ iff q p $;
    \\axiom iff_mp (p q: wff): $ iff p q $ > $ p $ > $ q $;
    \\--| @alpha x y
    \\axiom all_alpha {x y: obj} (p: wff x): $ iff (all x p) (all y (sb x y p)) $;
    \\--| @congr
    \\axiom all_congr {x: obj} (p q: wff x): $ iff p q $ > $ iff (all x p) (all x q) $;
    \\--| @rewrite
    \\axiom sb_P {x: obj} (y: obj): $ iff (sb x y (P x)) (P y) $;
    \\--| @auto forward
    \\axiom plain {x: obj} (c: wff): $ bind x $ > $ c $ > $ R $;
    \\--| @auto forward
    \\--| @freshen c x
    \\axiom renames {x: obj} (c: wff): $ bind x $ > $ c $ > $ R2 $;
    \\--| @auto forward
    \\axiom dependent {x: obj} (c: wff x): $ bind x $ > $ c $ > $ R3 x $;
    \\theorem plain_free {x: obj}: $ bind x $ > $ P x $ > $ R $;
    \\theorem plain_other {x z: obj}: $ bind x $ > $ P z $ > $ R $;
    \\theorem renames_free {x: obj}: $ bind x $ > $ P x $ > $ R2 $;
    \\theorem renames_bound {x: obj}: $ bind x $ > $ all x (P x) $ > $ R2 $;
    \\theorem held {x: obj}: $ bind x $ > $ P x $ > $ R3 x $;
;

fn expectFound(comptime theorem: []const u8, comptime goal: []const u8, expected: bool) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_bound_mm0,
        theorem ++ "\n----\nl1: $ " ++ goal ++ " $ by auto?",
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();
    try std.testing.expectEqual(expected, suggestions.items.len != 0);
    try std.testing.expectEqual(@as(usize, 0), counters.core_rejects);
}

test "forward drops a step whose bound variable an independent argument holds" {
    try expectFound("plain_free", "R", false);
    try expectFound("renames_free", "R2", false);
}

test "forward keeps a step whose bound variable nothing stuck holds" {
    try expectFound("plain_other", "R", true);
    try expectFound("held", "R3 x", true);
    // `@freshen` renames the `x` that `all` binds through `@alpha`.
    try expectFound("renames_bound", "R2", true);
}

// The guarded bench theory tests/search_bench_cases/nd_minimal.*: an
// elimination whose major premise holds a binder the goal does not fix.
test "auto closes an elimination major from an empty pool" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const mm0_src = try std.Io.Dir.cwd().readFileAlloc(
        std.testing.io,
        "tests/search_bench_cases/nd_minimal.mm0",
        allocator,
        .unlimited,
    );

    // `p → q , p ⊢ q` from an EMPTY ref pool: imp_elim's `p` is
    // premise-only, so no reference pins it; `ax` closes both premises.
    const proof_src =
        "nd_mp_inner\n" ++
        "-----------\n" ++
        "l1: $ p → q , p ⊢ q $ by auto?\n";
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0_src,
        proof_src,
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try std.testing.expect(suggestions.items.len > 0);
    var found_imp_elim = false;
    for (suggestions.items) |item| {
        if (std.mem.indexOf(u8, item.replacement, "imp_elim") != null) {
            found_imp_elim = true;
        }
    }
    try std.testing.expect(found_imp_elim);
}

// An ACUI sequent calculus with two chained forward rules. A context written
// `p , q , r` parses left-nested, `(p , q) , r`, which is not the
// ACUI-canonical form `forward.saturate` gives derived facts.
const fwd_acui_join_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort ctx;
    \\term ctx_eq (g h: ctx): wff;
    \\term emp: ctx;
    \\notation emp: ctx = ($∅$:max);
    \\--| @acui ctx_assoc ctx_comm emp ctx_idem
    \\term join (g h: ctx): ctx;
    \\infixl join: $,$ prec 5;
    \\term hyp (a: wff): ctx;
    \\coercion hyp: wff > ctx;
    \\term nd (g: ctx) (a: wff): wff;
    \\infixl nd: $⊢$ prec 1;
    \\term bi (a b: wff): wff;
    \\infixl bi: $↔$ prec 20;
    \\--| @relation wff bi biid bitr bisym mpbi
    \\axiom biid (a: wff): $ a ↔ a $;
    \\axiom bitr (a b c: wff): $ a ↔ b $ > $ b ↔ c $ > $ a ↔ c $;
    \\axiom bisym (a b: wff): $ a ↔ b $ > $ b ↔ a $;
    \\axiom mpbi (a b: wff): $ a ↔ b $ > $ a $ > $ b $;
    \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
    \\axiom ctx_refl (g: ctx): $ ctx_eq g g $;
    \\axiom ctx_trans (g h i: ctx):
    \\  $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
    \\axiom ctx_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
    \\axiom ctx_assoc (g h i: ctx): $ ctx_eq ((g , h) , i) (g , (h , i)) $;
    \\axiom ctx_comm (g h: ctx): $ ctx_eq (g , h) (h , g) $;
    \\axiom ctx_idem (g: ctx): $ ctx_eq (g , g) g $;
    \\axiom ctx_unit (g: ctx): $ ctx_eq (emp , g) g $;
    \\--| @congr
    \\axiom join_congr (g1 g2 h1 h2: ctx):
    \\  $ ctx_eq g1 g2 $ > $ ctx_eq h1 h2 $ > $ ctx_eq (g1 , h1) (g2 , h2) $;
    \\--| @congr
    \\axiom hyp_congr (a b: wff): $ a ↔ b $ > $ ctx_eq (hyp a) (hyp b) $;
    \\--| @congr
    \\axiom nd_congr (e f: ctx) (a b: wff):
    \\  $ ctx_eq e f $ > $ a ↔ b $ > $ (e ⊢ a) ↔ (f ⊢ b) $;
    \\term P: wff;
    \\term Q: wff;
    \\term S: wff;
    \\term R: wff;
    \\--| @auto forward
    \\axiom pq (g: ctx): $ g ⊢ P $ > $ g ⊢ Q $;
    \\--| @auto forward
    \\axiom qsr (g: ctx): $ g ⊢ Q $ > $ g ⊢ S $ > $ g ⊢ R $;
    \\
;

test "forward join matches a pool context equal modulo ACUI to a derived fact's" {
    // `pq` derives `Q` over hypothesis #1's context, canonicalized; `qsr` must
    // join it with hypothesis #2, whose context differs from that canonical
    // form only modulo ACUI, so the two are one binder value and `R` is
    // derived. The offered proof is validated, so the checker bridges the
    // difference in the rendered recipe.
    const cases = [_]struct { ctx1: []const u8, ctx2: []const u8 }{
        // `p , q , r` parses left-nested, `(p , q) , r`.
        .{ .ctx1 = "p , q , r", .ctx2 = "p , q , r" },
        // Differ by a duplicate member only (idempotence).
        .{ .ctx1 = "p , q", .ctx2 = "p , q , q" },
        // Differ by member order only (commutativity).
        .{ .ctx1 = "p , q", .ctx2 = "q , p" },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const allocator = arena.allocator();
        const mm0_src = try std.fmt.allocPrint(
            allocator,
            "{s}theorem t (p q r: wff): $ {s} ⊢ P $ > $ {s} ⊢ S $ >\n" ++
                "  $ {s} ⊢ R $;\n",
            .{ fwd_acui_join_mm0, case.ctx1, case.ctx2, case.ctx1 },
        );
        const proof_src = try std.fmt.allocPrint(
            allocator,
            "t\n----\nl1: $ {s} ⊢ R $ by auto?\n",
            .{case.ctx1},
        );
        var counters = types.SearchCounters{};
        var suggestions = try suggestionsAtNeedle(
            &arena,
            mm0_src,
            proof_src,
            "auto?",
            .{ .counters = &counters, .generate = .{ .enabled = true } },
        );
        defer suggestions.deinit();

        try expectOffered(suggestions.items, &.{"qsr [pq [#1], #2]"});
        try std.testing.expectEqual(@as(usize, 2), counters.derived_ref_count);
    }
}

// Natural deduction over ACUI contexts. What a goal's context assumes is in
// no pool: `ax` states it. Under `@auto trigger (hyp a)` the forward rules
// start, at each goal, from `ax` at every assumption of the goal.
const fwd_seed_head_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort ctx;
    \\term ctx_eq (g h: ctx): wff;
    \\term emp: ctx;
    \\notation emp: ctx = ($∅$:max);
    \\--| @acui ctx_assoc ctx_comm emp ctx_idem
    \\term join (g h: ctx): ctx;
    \\infixl join: $,$ prec 5;
    \\term hyp (a: wff): ctx;
    \\coercion hyp: wff > ctx;
    \\--| @auto judgement a
    \\term nd (g: ctx) (a: wff): wff;
    \\infixl nd: $⊢$ prec 1;
    \\term imp (a b: wff): wff;
    \\infixr imp: $→$ prec 25;
    \\term bi (a b: wff): wff;
    \\infixl bi: $↔$ prec 20;
    \\--| @relation wff bi biid bitr bisym mpbi
    \\axiom biid (a: wff): $ a ↔ a $;
    \\axiom bitr (a b c: wff): $ a ↔ b $ > $ b ↔ c $ > $ a ↔ c $;
    \\axiom bisym (a b: wff): $ a ↔ b $ > $ b ↔ a $;
    \\axiom mpbi (a b: wff): $ a ↔ b $ > $ a $ > $ b $;
    \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
    \\axiom ctx_refl (g: ctx): $ ctx_eq g g $;
    \\axiom ctx_trans (g h i: ctx):
    \\  $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
    \\axiom ctx_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
    \\axiom ctx_assoc (g h i: ctx): $ ctx_eq ((g , h) , i) (g , (h , i)) $;
    \\axiom ctx_comm (g h: ctx): $ ctx_eq (g , h) (h , g) $;
    \\axiom ctx_idem (g: ctx): $ ctx_eq (g , g) g $;
    \\axiom ctx_unit (g: ctx): $ ctx_eq (emp , g) g $;
    \\--| @congr
    \\axiom join_congr (g1 g2 h1 h2: ctx):
    \\  $ ctx_eq g1 g2 $ > $ ctx_eq h1 h2 $ > $ ctx_eq (g1 , h1) (g2 , h2) $;
    \\--| @congr
    \\axiom hyp_congr (a b: wff): $ a ↔ b $ > $ ctx_eq (hyp a) (hyp b) $;
    \\--| @congr
    \\axiom imp_congr (a b c d: wff): $ a ↔ b $ > $ c ↔ d $ > $ (a → c) ↔ (b → d) $;
    \\--| @congr
    \\axiom nd_congr (e f: ctx) (a b: wff):
    \\  $ ctx_eq e f $ > $ a ↔ b $ > $ (e ⊢ a) ↔ (f ⊢ b) $;
    \\term A0: wff;
    \\term A1: wff;
    \\term A2: wff;
    \\term A3: wff;
    \\term A4: wff;
    \\term W: wff;
    \\term K (a: wff): wff;
    \\
;
const fwd_seed_tail_mm0 =
    \\axiom ax (g: ctx) (a: wff): $ g , a ⊢ a $;
    \\--| @auto forward
    \\axiom mp (g h: ctx) (p q: wff): $ g ⊢ p → q $ > $ h ⊢ p $ > $ g , h ⊢ q $;
    \\axiom imp_intro (g: ctx) (p q: wff): $ g , p ⊢ q $ > $ g ⊢ p → q $;
    \\axiom fin (g: ctx) (p: wff): $ g ⊢ K p $ > $ g ⊢ W $;
    \\--| @auto forward
    \\axiom kin (g: ctx) (p: wff): $ g ⊢ p $ > $ g ⊢ K (K p) $;
    \\axiom cut (g: ctx): $ g , K (K A0) → W ⊢ W $ > $ g ⊢ A1 $;
    \\
;
const fwd_seed_mm0 = fwd_seed_head_mm0 ++ "--| @auto trigger (hyp a)\n" ++ fwd_seed_tail_mm0;
const fwd_unseeded_mm0 = fwd_seed_head_mm0 ++ fwd_seed_tail_mm0;

const SeedRun = struct {
    /// The first proof offered, or null.
    offered: ?[]const u8,
    /// How many sets of assumptions the forward rules ran from.
    seeded: usize,
};

/// Search for `goal`, as a theorem of its own, to `max_depth`.
fn seedSearch(
    arena: *std.heap.ArenaAllocator,
    comptime mm0: []const u8,
    comptime goal: []const u8,
    max_depth: usize,
    forward_options: types.ForwardOptions,
) !SeedRun {
    var counters = types.SearchCounters{};
    const suggestions = try suggestionsAtNeedle(
        arena,
        mm0 ++ "theorem t: $ " ++ goal ++ " $;\n",
        "t\n----\nl1: $ " ++ goal ++ " $ by auto?",
        "auto?",
        .{
            .counters = &counters,
            .generate = .{ .enabled = true, .max_depth = max_depth, .forward = forward_options },
        },
    );
    try std.testing.expectEqual(@as(usize, 0), counters.core_rejects);
    return .{
        .offered = if (suggestions.items.len == 0) null else suggestions.items[0].replacement,
        .seeded = counters.seeded_contexts,
    };
}

test "a chain through a goal's assumptions is a fact at the goal under auto trigger" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const goal = "A0 , A0 → A1 , A1 → A2 , A2 → A3 , A3 → A4 ⊢ A4";
    const seeded = try seedSearch(&arena, fwd_seed_mm0, goal, 1, .{});
    try std.testing.expect(seeded.offered != null);
    try std.testing.expectEqual(@as(usize, 1), seeded.seeded);
    // Unmarked, each link is a step of the search.
    const unseeded = try seedSearch(&arena, fwd_unseeded_mm0, goal, 1, .{});
    try std.testing.expect(unseeded.offered == null);
    try std.testing.expectEqual(@as(usize, 0), unseeded.seeded);
    try std.testing.expect((try seedSearch(&arena, fwd_unseeded_mm0, goal, 4, .{})).offered != null);
}

test "a goal with an unknown keeps the facts of the goal above it" {
    // `fin` leaves `A0 , A0 → K A1 ⊢ K ?p`, which the fact `K A1` derived
    // at the goal above closes.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const goal = "A0 , A0 → K A1 ⊢ W";
    const seeded = try seedSearch(&arena, fwd_seed_mm0, goal, 1, .{});
    try std.testing.expectEqualStrings(
        "fin [mp [ax (g := $ ∅ $, a := $ A0 → K A1 $) [], ax (g := $ ∅ $, a := $ A0 $) []]]",
        seeded.offered orelse return error.MissingSuggestion,
    );
    try std.testing.expectEqual(@as(usize, 1), seeded.seeded);
    try std.testing.expect((try seedSearch(&arena, fwd_unseeded_mm0, goal, 1, .{})).offered == null);
}

test "assumptions met one at a time give the facts they give at once" {
    // Each `imp_intro` adds one assumption, and the forward rules go on
    // from the facts of the goal above.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const at_once = try seedSearch(&arena, fwd_seed_mm0, "A0 , A0 → A1 , A1 → A2 ⊢ A2", 1, .{});
    const stepwise = try seedSearch(&arena, fwd_seed_mm0, "∅ ⊢ A0 → (A0 → A1) → (A1 → A2) → A2", 3, .{});
    const expected = try std.fmt.allocPrint(
        arena.allocator(),
        "imp_intro [imp_intro [imp_intro [{s}]]]",
        .{at_once.offered orelse return error.MissingSuggestion},
    );
    try std.testing.expectEqualStrings(expected, stepwise.offered orelse return error.MissingSuggestion);
    try std.testing.expect(stepwise.seeded >= 3);
    // The two links are not within two steps of the last goal.
    try std.testing.expect((try seedSearch(&arena, fwd_unseeded_mm0, "∅ ⊢ A0 → (A0 → A1) → (A1 → A2) → A2", 3, .{})).offered == null);
}

test "a fact refused as new is derived once an assumption states it" {
    // With no new statement allowed, `kin` is refused at `A0 ⊢ A1`:
    // `K (K A0)` is written nowhere. `cut` assumes `K (K A0) → W`, and the
    // forward rules going on from the goal above take the step up again.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const none_new: types.ForwardOptions = .{ .max_new_in_row = 0 };
    const seeded = try seedSearch(&arena, fwd_seed_mm0, "A0 ⊢ A1", 1, none_new);
    try std.testing.expectEqualStrings(
        "cut [mp [ax (g := $ ∅ $, a := $ K (K A0) → W $) [], kin [ax (g := $ ∅ $, a := $ A0 $) []]]]",
        seeded.offered orelse return error.MissingSuggestion,
    );
    try std.testing.expectEqual(@as(usize, 2), seeded.seeded);
}

// `gen` applies to `D v` by unfolding it, which hides a variable. Any
// variable but `v` will do for it.
const fwd_seed_hidden_mm0 = fwd_seed_head_mm0 ++
    \\sort obj;
    \\term all {x: obj} (p: wff x): wff;
    \\term R (a b: obj): wff;
    \\def D (a: obj) (.x: obj): wff = $ all x (R a x) $;
    \\--| @auto trigger (hyp a)
    \\
++ fwd_seed_tail_mm0 ++
    \\--| @auto forward
    \\axiom gen {x: obj} (g: ctx x) (p: wff x): $ g ⊢ all x p $ > $ g ⊢ A1 $;
    \\theorem t {v w: obj}: $ D v , A1 → A2 ⊢ A2 $;
    \\
;

test "a fact derived from a goal's assumptions names what a definition hides" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counters = types.SearchCounters{};
    var suggestions = try suggestionsAtNeedle(
        &arena,
        fwd_seed_hidden_mm0,
        "t\n----\nl1: $ D v , A1 → A2 ⊢ A2 $ by auto?",
        "auto?",
        .{ .counters = &counters, .generate = .{ .enabled = true, .max_depth = 1 } },
    );
    defer suggestions.deinit();
    try expectOffered(suggestions.items, &.{
        "mp [ax (g := $ ∅ $, a := $ A1 → A2 $) [], gen (p := $ R v w $) [ax (g := $ ∅ $, a := $ D v $) []]]",
    });
    try std.testing.expectEqual(@as(usize, 0), counters.core_rejects);
}

test "auto co-solves a complementary two-meta ax leaf through the rule template" {
    // Regenerating `⊢ (∃ x ¬ R x y) , (∃ w R z w)` from the bare goal takes
    // two nested `rex` slots whose witnesses only the `ax` leaf forces: the
    // leaf goal members `¬ R ?x y` / `R z ?w` BOTH carry metas (no rigid
    // anchor), so closure requires co-solving `?x := z`, `?w := y` through
    // ax's repeated-binder template pair — the complementary coupled pass.
    // Without it this is a clean miss (the tait ex_all_to_all_ex gap).
    const proof_src =
        \\ex_all_to_all_ex
        \\----------------
        \\l1: $ ⊢ (∃ x (¬ R x y)) , (∃ w R z w) $ by auto?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const mm0 = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, "tests/search_bench_cases/tait.mm0", allocator, .unlimited);
    var suggestions = try suggestionsAtNeedle(
        &arena,
        mm0,
        proof_src,
        "auto?",
        .{ .generate = .{ .enabled = true } },
    );
    defer suggestions.deinit();

    try std.testing.expect(suggestions.items.len > 0);
    // The regenerated chain goes through rex and closes at the ax leaf.
    var found = false;
    for (suggestions.items) |item| {
        if (std.mem.indexOf(u8, item.replacement, "rex") != null and
            std.mem.indexOf(u8, item.replacement, "ax") != null)
        {
            found = true;
        }
    }
    try std.testing.expect(found);
}

// ---------------------------------------------------------------------------
// Per-call tunables + failure detail (tactics/search/params.zig, buildStatusDetail)
