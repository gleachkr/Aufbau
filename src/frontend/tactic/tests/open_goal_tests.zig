//! The code actions on an open goal `?`.

const helpers = @import("./helpers.zig");
const std = helpers.std;
const types = helpers.types;
const Compiler = @import("../../compiler.zig").Compiler;

const rules =
    \\provable sort wff;
    \\term imp (a b: wff): wff; infixr imp: $->$ prec 25;
    \\term and (a b: wff): wff; infixr and: $/\$ prec 30;
    \\axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
    \\axiom andi (a b: wff): $ a $ > $ b $ > $ a /\ b $;
    \\
;

/// The rules, with `_wff` holes, and the theorem `t`.
fn theory(comptime theorem: []const u8) []const u8 {
    return "--| @hole _wff\n" ++ rules ++ theorem;
}

const both = theory("theorem t (p q: wff): $ p $ > $ q $ > $ p /\\ q $;");
const left = theory("theorem t (p q: wff): $ p $ > $ p /\\ q $;");
const detach = theory("theorem t (p q: wff): $ p -> q $ > $ p $ > $ q $;");
const nested = theory("theorem t (p q: wff): $ q -> p $ > $ q $ > $ p /\\ q $;");

/// The actions at the first `needle` in `proof_src`.
fn actionsAt(
    arena: *std.heap.ArenaAllocator,
    mm0: []const u8,
    proof_src: []const u8,
    needle: []const u8,
) !types.SourceSuggestions {
    const offset = std.mem.indexOf(u8, proof_src, needle) orelse return error.MissingNeedle;
    const suggestions = try helpers.source.suggestionsAtSourceOffset(
        arena.allocator(),
        mm0,
        proof_src,
        offset,
        .{},
    );
    try std.testing.expectEqual(.open_goal, suggestions.target_kind);
    return suggestions;
}

/// `proof_src` with `action` applied.
fn applied(
    allocator: std.mem.Allocator,
    proof_src: []const u8,
    action: types.SourceSuggestion,
) ![]const u8 {
    return try std.mem.concat(allocator, u8, &.{
        proof_src[0..action.replace_span.start],
        action.replacement,
        proof_src[action.replace_span.end..],
    });
}

fn expectTitles(items: []const types.SourceSuggestion, titles: []const []const u8) !void {
    errdefer for (items) |item| std.debug.print("  offered: {s}\n", .{item.title});
    try std.testing.expectEqual(titles.len, items.len);
    for (items, titles) |item, title| try std.testing.expectEqualStrings(title, item.title);
}

/// The editor's analysis of `proof_src` reports no error.
fn expectAnalyzes(mm0: []const u8, proof_src: []const u8) !void {
    var compiler = Compiler.initWithProof(std.testing.allocator, mm0, proof_src);
    compiler.allow_search_placeholders = true;
    try compiler.analyze();
    errdefer for (compiler.primaryDiagnostics()) |diag| std.debug.print("  error: {s}\n", .{@errorName(diag.err)});
    try std.testing.expectEqual(@as(usize, 0), compiler.primaryDiagnostics().len);
}

/// The actions at the first `needle` in `proof_src`, inline, are `titles`,
/// and each leaves only open goals behind.
fn expectInline(
    arena: *std.heap.ArenaAllocator,
    mm0: []const u8,
    proof_src: []const u8,
    needle: []const u8,
    titles: []const []const u8,
) !void {
    const suggestions = try actionsAt(arena, mm0, proof_src, needle);
    try expectTitles(suggestions.items, titles);
    for (suggestions.items) |action| {
        const edited = try applied(arena.allocator(), proof_src, action);
        try expectAnalyzes(mm0, edited);
    }
}

test "a line the checker rejects does not take the actions from an open goal below it" {
    // `l1` fails (`p` is no implication), but stands as written, as in the
    // editor's analysis, so the `?` below it can cite it. A search there
    // is still not run (`source_tests`).
    const proof_src =
        \\t
        \\---
        \\l1: $ q $ by mp [#1, #1]
        \\l2: $ p /\ q $ by ?
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, left, proof_src, "by ?");
    try std.testing.expect(suggestions.blocked_by == null);
    try expectTitles(suggestions.items, &.{
        "Apply andi [#1, l1]",
        "Apply mp [l2_1, l2_2]",
        "Admit with sorry!",
    });
}

test "an open goal line offers the rules its goal matches, those the facts close first" {
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ q $ by ?
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, both, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{
        "Apply andi [#1, #2]",
        "Apply mp [l1_1, l1_2]",
        "Admit with sorry!",
    });
    try std.testing.expectEqualStrings(
        "l1: $ p /\\ q $ by andi [#1, #2]\n",
        suggestions.items[0].replacement,
    );
    // Nothing fixes `mp`'s antecedent: both premises stay open, with a hole.
    try std.testing.expectEqualStrings(
        \\l1_1: $ _wff -> p /\ q $ by ?
        \\l1_2: $ _wff $ by ?
        \\l1: $ p /\ q $ by mp [l1_1, l1_2]
        \\
    , suggestions.items[1].replacement);
    // The editor goes on to the first `?` an action adds; one that cites
    // every premise adds none.
    try std.testing.expectEqual(@as(?usize, null), suggestions.items[0].cursor);
    try std.testing.expectEqual(
        @as(?usize, "l1_1: $ _wff -> p /\\ q $ by ".len),
        suggestions.items[1].cursor,
    );
    for (suggestions.items) |action| {
        try expectAnalyzes(both, try applied(arena.allocator(), proof_src, action));
    }
}

test "an open goal lists every rule its goal matches" {
    const mm0 = comptime theory(
        \\axiom k1 (a: wff): $ a $ > $ a /\ a $;
        \\axiom k2 (a: wff): $ a $ > $ a /\ a $;
        \\axiom k3 (a: wff): $ a $ > $ a /\ a $;
        \\axiom k4 (a: wff): $ a $ > $ a /\ a $;
        \\axiom k5 (a: wff): $ a $ > $ a /\ a $;
        \\theorem t (p: wff): $ p $ > $ p /\ p $;
    );
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ p $ by ?
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{
        "Apply andi [#1, #1]",
        "Apply k1 [#1]",
        "Apply k2 [#1]",
        "Apply k3 [#1]",
        "Apply k4 [#1]",
        "Apply k5 [#1]",
        "Apply mp [l1_1, l1_2]",
        "Admit with sorry!",
    });
}

test "a premise no fact states becomes an open goal line above" {
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, left, proof_src, "by ?");
    try std.testing.expectEqualStrings("Apply andi [#1, l1_1]", suggestions.items[0].title);
    try std.testing.expectEqualStrings(
        \\l1_1: $ q $ by ?
        \\l1: $ p /\ q $ by andi [#1, l1_1]
    , suggestions.items[0].replacement);
    try expectAnalyzes(left, try applied(arena.allocator(), proof_src, suggestions.items[0]));
}

test "a partly unknown premise is not closed by a fact that happens to match" {
    // `#1` is the only fact matching `_ -> q`, but nothing says the proof
    // goes through it.
    const proof_src =
        \\t
        \\---
        \\l1: $ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, detach, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{ "Apply mp [l1_1, l1_2]", "Admit with sorry!" });
}

test "references written on an open goal are the rule's first premises" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    {
        // `#1` fixes `mp`'s antecedent, and then `#2` states the second
        // premise.
        const proof_src =
            \\t
            \\---
            \\l1: $ q $ by ? [#1, ?]
        ;
        const suggestions = try actionsAt(&arena, detach, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{ "Apply mp [#1, #2]", "Admit with sorry!" });
        try std.testing.expectEqualStrings(
            "l1: $ q $ by mp [#1, #2]",
            suggestions.items[0].replacement,
        );
        try expectAnalyzes(detach, try applied(arena.allocator(), proof_src, suggestions.items[0]));
    }
    {
        // A shorter list leaves the premises past it open, as `?` would.
        const proof_src =
            \\t
            \\---
            \\l1: $ q $ by ? [#1]
        ;
        const suggestions = try actionsAt(&arena, detach, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{ "Apply mp [#1, #2]", "Admit with sorry!" });
        try expectAnalyzes(detach, try applied(arena.allocator(), proof_src, suggestions.items[0]));
    }
    {
        // A longer list than the rule has premises offers nothing.
        const proof_src =
            \\t
            \\---
            \\l1: $ q $ by ? [#1, #2, #2]
        ;
        const suggestions = try actionsAt(&arena, detach, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{"Admit with sorry!"});
    }
    {
        // `p` is no implication: `mp` does not take it first.
        const proof_src =
            \\t
            \\---
            \\l1: $ q $ by ? [#2, ?]
        ;
        const suggestions = try actionsAt(&arena, detach, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{"Admit with sorry!"});
        const sorry = suggestions.items[0];
        try std.testing.expectEqualStrings("sorry!", sorry.replacement);
        try std.testing.expectEqualStrings(
            "? [#2, ?]",
            proof_src[sorry.replace_span.start..sorry.replace_span.end],
        );
    }
}

test "an inline open goal is replaced in place" {
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ q $ by andi [? [#1, ?], #2]
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, nested, proof_src, "? [#1");
    // No `sorry!` inline: it justifies a line.
    try expectTitles(suggestions.items, &.{"Apply mp [#1, #2]"});
    const edited = try applied(arena.allocator(), proof_src, suggestions.items[0]);
    try std.testing.expectEqualStrings(
        \\t
        \\---
        \\l1: $ p /\ q $ by andi [mp [#1, #2], #2]
    , edited);
    try expectAnalyzes(nested, edited);

    // Without references nothing fixes `mp`'s antecedent: both premises
    // stay open.
    const bare =
        \\t
        \\---
        \\l1: $ p /\ q $ by andi [?, #2]
    ;
    const open_premises = try actionsAt(&arena, nested, bare, "?,");
    try expectTitles(open_premises.items, &.{"Apply mp [?, ?]"});
    try std.testing.expectEqual(@as(?usize, "mp [".len), open_premises.items[0].cursor);
}

test "an inline open goal known in part offers the rules its line takes" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // `andr` leaves its `a` to the premise, whose goal is `_wff /\ q`. With
    // `any`, which proves everything, nothing would say what `a` is.
    try expectInline(&arena, theory(
        \\axiom andr (a b: wff): $ a /\ b $ > $ b $;
        \\axiom any (a: wff): $ a $;
        \\theorem t (p q: wff): $ p /\ q $ > $ q $;
    ),
        \\t
        \\---
        \\l1: $ q $ by andr [?]
    , "?]", &.{ "Apply mp [?, ?]", "Apply andi [?, ?]", "Apply andr [?]" });
}

test "an inline open goal offers rules whatever share of the context its line gives it" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // `pair` may give the members of `p , q` to either premise or both.
    const mm0 = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\axiom ax (G: ctx) (p: wff): $ G , p |- p $;
        \\axiom pair (G H: ctx) (p q: wff): $ G |- p $ > $ H |- q $ > $ G , H |- p \/ q $;
        \\axiom left (G: ctx) (p q: wff): $ G |- p \/ q $ > $ G |- p $;
        \\theorem t (p q: wff): $ p , q |- p \/ q $;
        \\
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ p , q |- p \/ q $ by pair [?, ?]
    ;
    for ([_][]const u8{ "?, ", "?]" }) |needle| {
        try expectInline(&arena, mm0, proof_src, needle, &.{ "Apply ax []", "Apply left [?]" });
    }
}

test "a premise needing a hole in a sort without one is not offered" {
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const no_holes = rules ++ "theorem t (p q: wff): $ p $ > $ q $ > $ p /\\ q $;";
    const suggestions = try actionsAt(&arena, no_holes, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{ "Apply andi [#1, #2]", "Admit with sorry!" });
}

test "a holey open goal line offers no sorry!" {
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ _wff $ by ?
        \\l2: $ p /\ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, left, proof_src, "by ?");
    for (suggestions.items) |item| {
        try std.testing.expect(!std.mem.eql(u8, item.replacement, "sorry!"));
    }
    // `mp` too: its conclusion variable is the whole goal, hole and all.
    try expectTitles(suggestions.items, &.{ "Apply mp [l1_1, l1_2]", "Apply andi [#1, l1_1]" });
    try std.testing.expectEqualStrings(
        \\l1_1: $ _wff -> p /\ _wff $ by ?
        \\l1_2: $ _wff $ by ?
        \\l1: $ p /\ _wff $ by mp [l1_1, l1_2]
        \\
    , suggestions.items[0].replacement);
    try std.testing.expectEqualStrings(
        \\l1_1: $ _wff $ by ?
        \\l1: $ p /\ _wff $ by andi [#1, l1_1]
        \\
    , suggestions.items[1].replacement);
}

/// Sequents over contexts that are sets (`,` is ACUI with unit `_`), with
/// no holes: `or_elim` splits its conclusion's context three ways.
const sequents = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
    \\axiom or_elim (G H K: ctx) (p q r: wff):
    \\  $ G |- p \/ q $ > $ H , p |- r $ > $ K , q |- r $ > $ G , H , K |- r $;
    \\theorem t (p q r: wff):
    \\  $ p \/ q |- p \/ q $ > $ p |- r $ > $ q |- r $ > $ _ , p \/ q |- r $;
    \\
;

/// The sequent calculus's sorts, terms and laws, without its rules.
const sequent_rules =
    \\strict provable sort wff;
    \\sort ctx;
    \\term or (p q: wff): wff; infixr or: $\/$ prec 28;
    \\term bi (p q: wff): wff; infixr bi: $<->$ prec 20;
    \\term ctx_eq (G H: ctx): wff;
    \\term emp: ctx; notation emp: ctx = ($_$:max);
    \\--| @acui ctx_assoc ctx_comm emp ctx_idem
    \\term join (G H: ctx): ctx; infixl join: $,$ prec 5;
    \\term hyp (p: wff): ctx; coercion hyp: wff > ctx;
    \\term nd (G: ctx) (p: wff): wff; infixl nd: $|-$ prec 0;
    \\--| @relation wff bi biid bitr bisym mpbi
    \\axiom biid (p: wff): $ p <-> p $;
    \\axiom bitr (p q r: wff): $ p <-> q $ > $ q <-> r $ > $ p <-> r $;
    \\axiom bisym (p q: wff): $ p <-> q $ > $ q <-> p $;
    \\axiom mpbi (p q: wff): $ p <-> q $ > $ p $ > $ q $;
    \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
    \\axiom ctx_refl (G: ctx): $ ctx_eq G G $;
    \\axiom ctx_trans (G H K: ctx): $ ctx_eq G H $ > $ ctx_eq H K $ > $ ctx_eq G K $;
    \\axiom ctx_sym (G H: ctx): $ ctx_eq G H $ > $ ctx_eq H G $;
    \\axiom ctx_assoc (G H K: ctx): $ ctx_eq ((G , H) , K) (G , (H , K)) $;
    \\axiom ctx_comm (G H: ctx): $ ctx_eq (G , H) (H , G) $;
    \\axiom ctx_idem (G: ctx): $ ctx_eq (G , G) G $;
    \\axiom ctx_unit (G: ctx): $ ctx_eq (emp , G) G $;
    \\--| @congr
    \\axiom join_congr (G1 G2 H1 H2: ctx):
    \\  $ ctx_eq G1 G2 $ > $ ctx_eq H1 H2 $ > $ ctx_eq (G1 , H1) (G2 , H2) $;
    \\--| @congr
    \\axiom hyp_congr (p q: wff): $ p <-> q $ > $ ctx_eq (hyp p) (hyp q) $;
    \\--| @congr
    \\axiom nd_congr (G H: ctx) (p q: wff):
    \\  $ ctx_eq G H $ > $ p <-> q $ > $ (G |- p) <-> (H |- q) $;
    \\
;

test "the facts written on an open goal fix a rule's context split" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    {
        // Only the cited facts say how `p \/ q` splits into `G , H , K`.
        const proof_src =
            \\t
            \\---
            \\l1: $ _ , p \/ q |- r $ by ? [#1, #2, #3]
        ;
        const suggestions = try actionsAt(&arena, sequents, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{ "Apply or_elim [#1, #2, #3]", "Admit with sorry!" });
        try expectAnalyzes(sequents, try applied(arena.allocator(), proof_src, suggestions.items[0]));
    }
    {
        // Without them the split is a choice the goal does not make.
        const proof_src =
            \\t
            \\---
            \\l1: $ _ , p \/ q |- r $ by ?
        ;
        const suggestions = try actionsAt(&arena, sequents, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{"Admit with sorry!"});
    }
}

test "a context share the cited facts leave free is a named unknown" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\axiom or_elim (G H K: ctx) (p q r: wff):
        \\  $ G |- p \/ q $ > $ H , p |- r $ > $ K , q |- r $ > $ G , H , K |- r $;
        \\axiom keep (G H: ctx) (p: wff): $ G |- p $ > $ H |- p $ > $ G , H |- (H |- p) $;
        \\theorem t (p q r: wff): $ p \/ q |- p \/ q $ > $ _ |- p \/ q $ > $ _ , p \/ q |- r $;
        \\
    , "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    {
        // `#1` fixes `G`, but `H` and `K` may each take `p \/ q` or not:
        // the goal leaves them open, whatever the probe bound them to.
        const proof_src =
            \\t
            \\---
            \\l1: $ _ , p \/ q |- r $ by ? [#1]
        ;
        const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{ "Apply or_elim [#1, l1_1, l1_2]", "Admit with sorry!" });
        try std.testing.expectEqualStrings(
            \\l1_1: $ ?ΓH , p |- r $ by ?
            \\l1_2: $ ?ΓK , q |- r $ by ?
            \\l1: $ _ , p \/ q |- r $ by or_elim [#1, l1_1, l1_2]
        , suggestions.items[0].replacement);
        try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, suggestions.items[0]));
    }
    {
        // With nothing beside them, `_ , H , K = _` forces both to `_`.
        const proof_src =
            \\t
            \\---
            \\l1: $ _ |- r $ by ? [#2]
        ;
        const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{ "Apply or_elim [#2, l1_1, l1_2]", "Admit with sorry!" });
        try std.testing.expectEqualStrings(
            \\l1_1: $ _ , p |- r $ by ?
            \\l1_2: $ _ , q |- r $ by ?
            \\l1: $ _ |- r $ by or_elim [#2, l1_1, l1_2]
        , suggestions.items[0].replacement);
    }
    {
        // `H` stands outside the bag too, where the goal fixes it as `r`;
        // `G` may be `q` or `q , r`.
        const proof_src =
            \\t
            \\---
            \\l1: $ q , r |- (r |- q) $ by ?
        ;
        const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
        const action = for (suggestions.items) |item| {
            if (std.mem.startsWith(u8, item.title, "Apply keep")) break item;
        } else return error.MissingKeep;
        try std.testing.expectEqualStrings(
            \\l1_1: $ ?ΓG |- q $ by ?
            \\l1_2: $ r |- q $ by ?
            \\l1: $ q , r |- (r |- q) $ by keep [l1_1, l1_2]
        , action.replacement);
    }
}

test "a premise with a context share the goal leaves open cites no fact" {
    // `_ , H , K` is `?ΓA`, which nothing fixes. The probe binds `H` to some
    // value, `_` here, which makes the case premise read `_ , p |- r`, what
    // `#2` states. But `H` may take members of `?ΓA` too: which fact the
    // premise cites is a choice. So may `K`, whatever the probe bound it to.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\axiom or_elim (G H K: ctx) (p q r: wff):
        \\  $ G |- p \/ q $ > $ H , p |- r $ > $ K , q |- r $ > $ G , H , K |- r $;
        \\axiom weaken (G H: ctx) (p: wff): $ G |- p $ > $ G , H |- p $;
        \\theorem t (p q r: wff): $ _ |- p \/ q $ > $ _ , p |- r $ > $ _ , p \/ q |- r $;
        \\
    , "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const proof_src =
        \\t
        \\---
        \\l1: $ ?ΓA |- r $ by ? [#1]
        \\l2: $ _ , p \/ q |- r $ by weaken [l1]
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{"Apply or_elim [#1, l1_1, l1_2]"});
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?ΓH , p |- r $ by ?
        \\l1_2: $ ?ΓK , q |- r $ by ?
        \\l1: $ ?ΓA |- r $ by or_elim [#1, l1_1, l1_2]
        \\
    , suggestions.items[0].replacement);
}

test "two context shares the goal leaves free are both open, whatever the probe bound them to" {
    // `#1` fixes `G`, so `H , K` holds `p \/ q`. With `H` bound to `_`, `K`
    // would have to hold it all, and its premise would cite `#3`; but `H`
    // may hold `p \/ q` instead, which leaves `K` free.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\axiom or_elim (G H K: ctx) (p q r: wff):
        \\  $ G |- p \/ q $ > $ H , p |- r $ > $ K , q |- r $ > $ G , H , K |- r $;
        \\theorem t (p q r: wff):
        \\  $ _ |- p \/ q $ > $ _ , p |- r $ > $ p \/ q , q |- r $ > $ _ , p \/ q |- r $;
        \\
    , "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const proof_src =
        \\t
        \\---
        \\l1: $ _ , p \/ q |- r $ by ? [#1]
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{ "Apply or_elim [#1, l1_1, l1_2]", "Admit with sorry!" });
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?ΓH , p |- r $ by ?
        \\l1_2: $ ?ΓK , q |- r $ by ?
        \\l1: $ _ , p \/ q |- r $ by or_elim [#1, l1_1, l1_2]
    , suggestions.items[0].replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, suggestions.items[0]));
}

test "a rule with a cut variable and a context split is offered" {
    // `trans` chains through `q`, which no goal fixes, and joins its
    // premises' contexts. `_ = G , H` forces both shares to `_`.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\axiom trans (G H: ctx) (p q r: wff):
        \\  $ G |- p <-> q $ > $ H |- q <-> r $ > $ G , H |- p <-> r $;
        \\theorem t (p r: wff): $ _ |- p <-> r $;
        \\
    , "strict provable sort wff;", "--| @unknown ?\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ _ |- p <-> r $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply trans")) break item;
    } else {
        for (suggestions.items) |item| std.debug.print("  offered: {s}\n", .{item.title});
        return error.MissingTrans;
    };
    try std.testing.expectEqualStrings(
        \\l1_1: $ _ |- p <-> ?q $ by ?
        \\l1_2: $ _ |- ?q <-> r $ by ?
        \\l1: $ _ |- p <-> r $ by trans [l1_1, l1_2]
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a rule with a cut variable and a context split the goal leaves open is offered" {
    // `not_elim` joins its premises' contexts and has a variable, `p`, only
    // its premises mention. No reading of `~ q , q` fixes `p`, and the
    // goal leaves the split open: both shares are named, as is `p`.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const rules_src = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\term not (p: wff): wff; prefix not: $~$ prec 41;
        \\term bot: wff;
        \\axiom not_elim (G H: ctx) (p: wff): $ G |- ~ p $ > $ H |- p $ > $ G , H |- bot $;
        \\theorem t (q: wff): $ ~ q , q |- bot $;
        \\
    ;
    const with_ctx = try std.mem.replaceOwned(u8, arena.allocator(), rules_src, "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), with_ctx, "strict provable sort wff;", "--| @unknown ?\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ ~ q , q |- bot $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{ "Apply not_elim [l1_1, l1_2]", "Admit with sorry!" });
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?ΓG |- ~ ?p $ by ?
        \\l1_2: $ ?ΓH |- ?p $ by ?
        \\l1: $ ~ q , q |- bot $ by not_elim [l1_1, l1_2]
    , suggestions.items[0].replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, suggestions.items[0]));
}

test "a bound variable only the premises mention is a named unknown" {
    // `ex_elim`'s `x` and `p` appear in its premises only, so the goal
    // fixes neither: the major premise is `∃ ?x ?φp`, and a later line
    // that cites an assumption solves them.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const rules_src = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\--| @unknown ?
        \\sort obj;
        \\term ex {x: obj} (p: wff x): wff; prefix ex: $E.$ prec 41;
        \\term P (a: obj): wff;
        \\term q: wff;
        \\axiom ax (G: ctx) (p: wff): $ G , p |- p $;
        \\--| @freshen c x
        \\axiom ex_elim {x: obj} (G H: ctx x) (p: wff x) (c: wff):
        \\  $ G |- E. x p $ > $ H , p |- c $ > $ G , H |- c $;
        \\theorem t {x: obj}: $ E. x (P x) , q |- q $;
        \\
    ;
    const with_ctx = try std.mem.replaceOwned(u8, arena.allocator(), rules_src, "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), with_ctx, "strict provable sort wff;", "--| @unknown ?φ\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ E. x (P x) , q |- q $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply ex_elim")) break item;
    } else {
        for (suggestions.items) |item| std.debug.print("  offered: {s}\n", .{item.title});
        return error.MissingExElim;
    };
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?ΓG |- E. ?x ?φp $ by ?
        \\l1_2: $ ?ΓH , ?φp |- q $ by ?
        \\l1: $ E. x (P x) , q |- q $ by ex_elim [l1_1, l1_2]
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a bound variable the probe names from the @vars pool is a named unknown" {
    // `x` is the hole of the `@recover` that reads `u`. The `@vars` pool
    // names a hole only when something fixes the pattern (`p`), which no
    // fact on the bare `?` does, so the premise names `x` instead of
    // guessing `k`.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const rules_src = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\--| @vars k
        \\--| @unknown ?
        \\sort obj;
        \\term ex {x: obj} (p: wff x): wff; prefix ex: $E.$ prec 41;
        \\term sb {x: obj} (t: obj x) (p: wff x): wff;
        \\term P (a: obj): wff;
        \\term q: wff;
        \\--| @view {x u: obj} (G: ctx x u) (H: ctx x) (p: wff x) (r c: wff): $ G |- E. x p $ > $ H , r |- c $ > $ G , H |- c $
        \\--| @recover u r p x
        \\axiom ex_elim_sub {x u: obj} (G: ctx x u) (H: ctx x) (p: wff x) (c: wff):
        \\  $ G |- E. x p $ > $ H , sb x u p |- c $ > $ G , H |- c $;
        \\theorem t {x: obj}: $ E. x (P x) , q |- q $;
        \\
    ;
    const with_ctx = try std.mem.replaceOwned(u8, arena.allocator(), rules_src, "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), with_ctx, "strict provable sort wff;", "--| @unknown ?φ\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ E. x (P x) , q |- q $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply ex_elim_sub")) break item;
    } else {
        for (suggestions.items) |item| std.debug.print("  offered: {s}\n", .{item.title});
        return error.MissingExElimSub;
    };
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?ΓG |- E. ?x ?φp $ by ?
        \\l1_2: $ ?ΓH , sb ?x ?u ?φp |- q $ by ?
        \\l1: $ E. x (P x) , q |- q $ by ex_elim_sub [l1_1, l1_2]
    , action.replacement);
}

test "a view that splits the context meets a goal with one assumption" {
    // `ex_elim`'s view concludes `G , H |- c`. With no fact cited, the goal
    // fixes no split of its context between `G` and `H`, so both stay open
    // and are named, whether the context is a set or a multiset.
    try expectExElimSplitOffer("emp ctx_idem");
    try expectExElimSplitOffer("emp _");
}

fn expectExElimSplitOffer(unit_and_idem: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const set_rules = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\--| @unknown ?
        \\sort obj;
        \\term ex {x: obj} (p: wff x): wff; prefix ex: $E.$ prec 41;
        \\term P (a: obj): wff;
        \\term q: wff;
        \\--| @view {x: obj} (G H: ctx x) (p: wff x) (c: wff): $ G |- E. x p $ > $ H , p |- c $ > $ G , H |- c $
        \\--| @freshen c x
        \\axiom ex_elim {x: obj} (G H: ctx x) (p: wff x) (c: wff):
        \\  $ G |- E. x p $ > $ H , p |- c $ > $ G , H |- c $;
        \\theorem t {x: obj}: $ E. x (P x) |- q $;
        \\
    ;
    const rules_src = try std.mem.replaceOwned(u8, arena.allocator(), set_rules, "emp ctx_idem", unit_and_idem);
    const with_ctx = try std.mem.replaceOwned(u8, arena.allocator(), rules_src, "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), with_ctx, "strict provable sort wff;", "--| @unknown ?φ\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ E. x (P x) |- q $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply ex_elim")) break item;
    } else {
        for (suggestions.items) |item| std.debug.print("  offered: {s}\n", .{item.title});
        return error.MissingExElim;
    };
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?ΓG |- E. ?x ?φp $ by ?
        \\l1_2: $ ?ΓH , ?φp |- q $ by ?
        \\l1: $ E. x (P x) |- q $ by ex_elim [l1_1, l1_2]
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a rule whose conclusion only its premise fixes is offered" {
    // `all_elim` concludes `[x := t] p`, read through its view: `@recover`
    // reads `t` off the goal once the premise fixes `x` and `p`. On a bare
    // `?` nothing does yet, so they are named, and `ax` later solves them.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const rules_src = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\--| @unknown ?
        \\sort obj;
        \\term all {x: obj} (p: wff x): wff; prefix all: $A.$ prec 41;
        \\term sb {x: obj} (t: obj x) (p: wff x): wff;
        \\term P (a: obj): wff;
        \\term q: wff;
        \\--| @rewrite
        \\axiom sb_P {x: obj} (t: obj x): $ sb x t (P x) <-> P t $;
        \\axiom ax (G: ctx) (p: wff): $ G , p |- p $;
        \\--| @view {x: obj} (G: ctx x) (t: obj x) (p: wff x) (r: wff): $ G |- A. x p $ > $ G |- r $
        \\--| @recover t r p x
        \\axiom all_elim {x: obj} (G: ctx x) (t: obj x) (p: wff x):
        \\  $ G |- A. x p $ > $ G |- sb x t p $;
        \\theorem t {x: obj} (a: obj): $ A. x (P x) , q |- P a $;
        \\
    ;
    const with_ctx = try std.mem.replaceOwned(u8, arena.allocator(), rules_src, "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), with_ctx, "strict provable sort wff;", "--| @unknown ?φ\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ A. x (P x) , q |- P a $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply all_elim")) break item;
    } else {
        for (suggestions.items) |item| std.debug.print("  offered: {s}\n", .{item.title});
        return error.MissingAllElim;
    };
    try std.testing.expectEqualStrings(
        \\l1_1: $ A. x P x , q |- A. ?x ?φp $ by ?
        \\l1: $ A. x (P x) , q |- P a $ by all_elim [l1_1]
    , action.replacement);
    const applied_src = try applied(arena.allocator(), proof_src, action);
    try expectAnalyzes(mm0, applied_src);
    try expectAnalyzes(mm0, try std.mem.replaceOwned(u8, arena.allocator(), applied_src, "?φp $ by ?", "?φp $ by ax"));
}

test "a view does not offer a rule whose conclusion the goal contradicts" {
    // `bad`'s view meets the goal, but the rule itself concludes in the
    // context `G , q`, which the goal's `G` does not have. The parts of the
    // conclusion the view leaves open (`[x := t] p`) match anything; the
    // fixed context is still compared.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const rules_src = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\--| @unknown ?
        \\sort obj;
        \\term all {x: obj} (p: wff x): wff; prefix all: $A.$ prec 41;
        \\term sb {x: obj} (t: obj x) (p: wff x): wff;
        \\term P (a: obj): wff;
        \\term q: wff;
        \\--| @rewrite
        \\axiom sb_P {x: obj} (t: obj x): $ sb x t (P x) <-> P t $;
        \\--| @view {x: obj} (G: ctx x) (t: obj x) (p: wff x) (r: wff): $ G |- A. x p $ > $ G |- r $
        \\--| @recover t r p x
        \\axiom bad {x: obj} (G: ctx x) (t: obj x) (p: wff x):
        \\  $ G |- A. x p $ > $ G , q |- sb x t p $;
        \\theorem t {x: obj} (a: obj): $ A. x (P x) |- P a $;
        \\
    ;
    const with_ctx = try std.mem.replaceOwned(u8, arena.allocator(), rules_src, "sort ctx;", "--| @unknown ?Γ\nsort ctx;");
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), with_ctx, "strict provable sort wff;", "--| @unknown ?φ\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ A. x (P x) |- P a $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    for (suggestions.items) |item| {
        try std.testing.expect(!std.mem.startsWith(u8, item.title, "Apply bad"));
    }
}

test "a premise writes the open parts of a context's forced shape as one hole" {
    // `l2` forces `?ΓA = G , H , K`: `G` is `#1`'s context and `H`, `K`
    // are open. Written out, each open part would be a hole of its own,
    // and the premise could not be checked; one hole says as much.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const rules_src = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\term bot: wff;
        \\axiom or_elim (G H K: ctx) (p q r: wff):
        \\  $ G |- p \/ q $ > $ H , p |- r $ > $ K , q |- r $ > $ G , H , K |- r $;
        \\axiom bot_elim (G: ctx) (p: wff): $ G |- bot $ > $ G |- p $;
        \\axiom weak (G H: ctx) (p: wff): $ G |- p $ > $ G , H |- p $;
        \\
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ ?ΓA , q |- p $ by ?
        \\l2: $ ?ΓA |- p $ by or_elim [#1, #2, l1]
        \\l3: $ r |- p $ by weak [l2]
    ;
    for ([_][2][]const u8{
        // `G` is `_`: the shape says no more than the name.
        .{ "theorem t (p q r: wff): $ _ |- p \\/ q $ > $ p |- p $ > $ r |- p $;", "?ΓA , q |- bot" },
        .{ "theorem t (p q r: wff): $ r |- p \\/ q $ > $ p |- p $ > $ r |- p $;", "r , _ctx , q |- bot" },
    }) |case| {
        const mm0 = try std.mem.replaceOwned(
            u8,
            arena.allocator(),
            rules_src,
            "sort ctx;",
            "--| @hole _ctx\n--| @unknown ?Γ\nsort ctx;",
        );
        const full = try std.mem.concat(arena.allocator(), u8, &.{ mm0, case[0], "\n" });
        const suggestions = try actionsAt(&arena, full, proof_src, "by ?");
        const action = for (suggestions.items) |item| {
            if (std.mem.startsWith(u8, item.title, "Apply bot_elim")) break item;
        } else return error.MissingBotElim;
        const premise = try std.fmt.allocPrint(arena.allocator(), "l1_1: $ {s} $ by ?\n", .{case[1]});
        errdefer std.debug.print("  replacement: {s}\n", .{action.replacement});
        try std.testing.expect(std.mem.startsWith(u8, action.replacement, premise));
        try expectAnalyzes(full, try applied(arena.allocator(), proof_src, action));
    }
}

test "a rule that fills the goal's context offers itself when an unknown sits inside a part" {
    // `ax` and `mp` must fill `?ΓA`, and their `p`/`q` face `p \/ ?a`: the
    // variable is that part, `?a` and all, as on `?ΓA |- ?a`.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const rules_src = "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\axiom ax (G: ctx) (p: wff): $ G , p |- p $;
        \\axiom mp (G H: ctx) (p q: wff): $ G |- p <-> q $ > $ H |- p $ > $ G , H |- q $;
        \\theorem t (p q: wff): $ q |- p \/ q $;
        \\
    ;
    const with_ctx = try std.mem.replaceOwned(u8, arena.allocator(), rules_src, "sort ctx;", "--| @hole _ctx\n--| @unknown ?Γ\nsort ctx;");
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), with_ctx, "strict provable sort wff;", "--| @unknown ?\nstrict provable sort wff;");
    const proof_src =
        \\t
        \\---
        \\l1: $ ?ΓA |- p \/ ?a $ by ?
        \\l2: $ q |- p \/ q $ by ?
    ;
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    errdefer for (suggestions.items) |item| std.debug.print("  offered: {s}\n", .{item.title});
    for (suggestions.items) |item| {
        if (std.mem.eql(u8, item.title, "Apply ax")) break;
    } else return error.MissingAx;
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply mp")) break item;
    } else return error.MissingMp;
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?ΓG |- ?p <-> p \/ ?a $ by ?
        \\l1_2: $ ?ΓH |- ?p $ by ?
        \\l1: $ ?ΓA |- p \/ ?a $ by mp [l1_1, l1_2]
        \\
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a context with an unknown in a member offers a rule in either member order" {
    // `ax`'s `p` is `q` from the right of `|-`, so `G` holds `p \/ ?a`
    // whichever side of `,` it is written on: no rule variable takes a
    // member of the context by its position.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0 = try std.mem.replaceOwned(u8, arena.allocator(), "delimiter $ ( ) , $;\n" ++ sequent_rules ++
        \\axiom ax (G: ctx) (p: wff): $ G , p |- p $;
        \\theorem t (p q: wff): $ q |- q $;
        \\
    , "strict provable sort wff;", "--| @unknown ?\nstrict provable sort wff;");
    for ([_][]const u8{
        \\t
        \\---
        \\l1: $ p \/ ?a , q |- q $ by ?
        ,
        \\t
        \\---
        \\l1: $ q , p \/ ?a |- q $ by ?
    }) |proof_src| {
        const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
        for (suggestions.items) |item| {
            if (std.mem.eql(u8, item.title, "Apply ax")) break;
        } else return error.MissingAx;
    }
}

test "a premise with a fresh variable is written with its name" {
    // `x` is not in the goal: `@fresh` picks it from the `@vars` pool. The
    // line citing `all x p` names it, or the checker would pick another.
    const fresh =
        \\provable sort wff;
        \\--| @vars x
        \\sort obj;
        \\term all {x: obj} (p: wff x): wff;
        \\--| @fresh x
        \\axiom ui {x: obj} (p: wff): $ all x p $ > $ p $;
        \\theorem t (p: wff): $ p $;
        \\
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ p $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, fresh, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{ "Apply ui (x := $ x $) [l1_1]", "Admit with sorry!" });
    try std.testing.expectEqualStrings(
        \\l1_1: $ all x p $ by ?
        \\l1: $ p $ by ui (x := $ x $) [l1_1]
    , suggestions.items[0].replacement);
    try expectAnalyzes(fresh, try applied(arena.allocator(), proof_src, suggestions.items[0]));
}

/// `theory`, with named unknowns: `?a` is an unknown in `wff`.
fn named(comptime theorem: []const u8) []const u8 {
    return "--| @unknown ?\n--| @hole _wff\n" ++ rules ++ theorem;
}

test "a rule variable the goal leaves open is a named unknown in the premises" {
    const mm0 = named("theorem t (p q: wff): $ p -> q $ > $ p $ > $ q $;");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    {
        const proof_src =
            \\t
            \\---
            \\l1: $ q $ by ?
        ;
        const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
        try expectTitles(suggestions.items, &.{ "Apply mp [l1_1, l1_2]", "Admit with sorry!" });
        // Both premises name `mp`'s antecedent `?a`, so filling one fills
        // the other.
        try std.testing.expectEqualStrings(
            \\l1_1: $ ?a -> q $ by ?
            \\l1_2: $ ?a $ by ?
            \\l1: $ q $ by mp [l1_1, l1_2]
        , suggestions.items[0].replacement);
        try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, suggestions.items[0]));
    }
    {
        // A name the block uses already is not reused.
        const proof_src =
            \\t
            \\---
            \\l0: $ ?a $ by ?
            \\l1: $ q $ by ?
        ;
        const suggestions = try actionsAt(&arena, mm0, proof_src, "q $ by ?");
        try std.testing.expectEqualStrings(
            \\l1_1: $ ?a1 -> q $ by ?
            \\l1_2: $ ?a1 $ by ?
            \\l1: $ q $ by mp [l1_1, l1_2]
        , suggestions.items[0].replacement);
    }
    {
        // A variable where the goal has an anonymous hole gets a name too.
        const proof_src =
            \\t
            \\---
            \\l1: $ _wff $ by ?
            \\l2: $ q $ by ?
        ;
        const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
        try std.testing.expectEqualStrings(
            \\l1_1: $ ?a -> ?b $ by ?
            \\l1_2: $ ?a $ by ?
            \\l1: $ _wff $ by mp [l1_1, l1_2]
            \\
        , suggestions.items[0].replacement);
    }
}

test "the premises keep the names the goal gives a rule variable" {
    const mm0 = named("theorem t (p q: wff): $ p $ > $ p /\\ q $;");
    // Not the last line, which the theorem's conclusion would fix.
    const proof_src =
        \\t
        \\---
        \\l1: $ ?c /\ q $ by ?
        \\l2: $ p /\ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply andi")) break item;
    } else return error.MissingAndi;
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?c $ by ?
        \\l1_2: $ q $ by ?
        \\l1: $ ?c /\ q $ by andi [l1_1, l1_2]
        \\
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a named unknown in a context premise keeps the context's other members" {
    // `or_elim` with one context: the goal fixes `G`, and `p`, `q` become
    // named unknowns, the context members its case premises add.
    const mm0 = "delimiter $ ( ) , $;\n--| @unknown ?\n" ++ sequent_rules ++
        \\axiom or_elim (G: ctx) (p q r: wff):
        \\  $ G |- p \/ q $ > $ G , p |- r $ > $ G , q |- r $ > $ G |- r $;
        \\theorem t (p q: wff): $ p \/ q |- q \/ p $;
        \\
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ p \/ q |- q \/ p $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply or_elim")) break item;
    } else return error.MissingOrElim;
    try std.testing.expectEqualStrings(
        \\l1_1: $ p \/ q |- ?p \/ ?q $ by ?
        \\l1_2: $ p \/ q , ?p |- q \/ p $ by ?
        \\l1_3: $ p \/ q , ?q |- q \/ p $ by ?
        \\l1: $ p \/ q |- q \/ p $ by or_elim [l1_1, l1_2, l1_3]
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a goal with a hole inside a part offers the rules whose variables stand for that part" {
    // `and_elim_l`'s `a` is the whole `p /\ ?q`. The line checker leaves a
    // variable over a part with a hole open; the probe binds it. The theory
    // declares no delimiters, so the parentheses are written spaced.
    const mm0 = comptime named("axiom and_elim_l (a b: wff): $ a /\\ b $ > $ a $;\n" ++
        "theorem t (p q: wff): $ p $ > $ p /\\ q $;");
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ ?q $ by ?
        \\l2: $ p /\ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply and_elim_l")) break item;
    } else return error.MissingAndElim;
    try std.testing.expectEqualStrings(
        \\l1_1: $ ( p /\ ?q ) /\ ?b $ by ?
        \\l1: $ p /\ ?q $ by and_elim_l [l1_1]
        \\
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a rule whose conclusion fills the goal's unknowns is offered" {
    // `id` proves `?x -> p` only with `?x` as `p`, which the line, once it
    // cites `id`, is checked for.
    const mm0 = comptime named("axiom id (a: wff): $ a -> a $;\n" ++
        "theorem t (p: wff): $ p -> p $;");
    const proof_src =
        \\t
        \\---
        \\l1: $ ?x -> p $ by ?
        \\l2: $ p -> p $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.eql(u8, item.title, "Apply id")) break item;
    } else return error.MissingId;
    try std.testing.expectEqualStrings(
        \\l1: $ ?x -> p $ by id
        \\
    , action.replacement);
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, action));
}

test "a new name skips the names the proof writes, and only those" {
    // `(` splits only after it and `)` only before it, so `(?a` and `?b)`
    // hold the names `?a` and `?b`; a name in a comment is no name.
    const mm0 = comptime "delimiter $ ( $ $ ) $;\n" ++
        named("theorem t (p q: wff): $ p -> q $ > $ p $ > $ q $;");
    const proof_src =
        \\t
        \\---
        \\-- ?c is not used
        \\l0: $ (?a -> ?b) $ by ?
        \\l1: $ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "q $ by ?");
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?a1 -> q $ by ?
        \\l1_2: $ ?a1 $ by ?
        \\l1: $ q $ by mp [l1_1, l1_2]
    , suggestions.items[0].replacement);
}

test "a variable named where the goal has an anonymous hole has its name in every premise" {
    // `b` stands for the goal's `_wff`; the first premise is settled by the
    // goal alone, the second also has the open `c`.
    const mm0 = comptime named("axiom k (a b c: wff): $ b $ > $ c -> b $ > $ a /\\ b $;\n" ++
        "theorem t (p q: wff): $ p $ > $ p /\\ q $;");
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ _wff $ by ?
        \\l2: $ p /\ q $ by ?
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    const action = for (suggestions.items) |item| {
        if (std.mem.startsWith(u8, item.title, "Apply k")) break item;
    } else return error.MissingK;
    try std.testing.expectEqualStrings(
        \\l1_1: $ ?b $ by ?
        \\l1_2: $ ?c -> ?b $ by ?
        \\l1: $ p /\ _wff $ by k [l1_1, l1_2]
        \\
    , action.replacement);
}

test "a rule whose open premise needs a hole for a bound variable is not offered" {
    // Nothing fixes `exe`'s bound `x`, and `E. _obj _wff` would not parse.
    const mm0 = comptime theory(
        \\--| @hole _obj
        \\sort obj;
        \\term ex {x: obj} (p: wff x): wff; prefix ex: $E.$ prec 41;
        \\axiom exe {x: obj} (p: wff x) (c: wff): $ E. x p $ > $ c $ > $ c $;
        \\axiom idr (a: wff): $ a $ > $ a $;
        \\theorem t (q: wff): $ q $ > $ q $;
    );
    const proof_src =
        \\t
        \\---
        \\l1: $ q $ by ?
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{
        "Apply idr [#1]",
        "Apply mp [l1_1, l1_2]",
        "Admit with sorry!",
    });
}

test "a rule whose dependency violation @freshen repairs is offered" {
    // `gen` may not mention `x` in `a`, even bound; the check renames the
    // bound `a` in `A. a P a` away, so the offer must not decline it.
    const mm0 = comptime theory(
        \\delimiter $ ( ) $;
        \\--| @vars z w
        \\sort obj;
        \\term iff (a b: wff): wff; infixr iff: $<->$ prec 20;
        \\term all {x: obj} (p: wff x): wff; prefix all: $A.$ prec 41;
        \\term P (t: obj): wff; prefix P: $P$ prec 50;
        \\term sb (t: obj) {x: obj} (p: wff x): wff;
        \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
        \\axiom iff_refl (a: wff): $ a <-> a $;
        \\axiom iff_trans (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
        \\axiom iff_sym (a b: wff): $ a <-> b $ > $ b <-> a $;
        \\axiom iff_mp (a b: wff): $ a <-> b $ > $ a $ > $ b $;
        \\--| @congr
        \\axiom imp_congr (a b c d: wff): $ a <-> b $ > $ c <-> d $ > $ (a -> c) <-> (b -> d) $;
        \\--| @congr
        \\axiom all_congr {x: obj} (p q: wff x): $ p <-> q $ > $ A. x p <-> A. x q $;
        \\--| @rewrite
        \\axiom sb_P (t: obj) {x: obj}: $ sb t x (P x) <-> P t $;
        \\--| @rewrite
        \\axiom sb_P_free {x: obj} (t: obj x) (a: obj): $ sb t x (P a) <-> P a $;
        \\--| @alpha x y
        \\axiom all_alpha {x y: obj} (p: wff x): $ A. x p <-> A. y (sb y x p) $;
        \\--| @freshen a x
        \\axiom gen (a: wff) {x: obj} (p: wff x): $ a -> p $ > $ a -> A. x p $;
        \\theorem t {a b: obj}: $ A. a P a -> P b $ > $ A. a P a -> A. a P b $;
    );
    const proof_src =
        \\t
        \\---
        \\l1: $ A. a P a -> A. a P b $ by ? [#1]
        \\
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const suggestions = try actionsAt(&arena, mm0, proof_src, "by ?");
    try expectTitles(suggestions.items, &.{ "Apply gen [#1]", "Admit with sorry!" });
    try expectAnalyzes(mm0, try applied(arena.allocator(), proof_src, suggestions.items[0]));
    const bare = try actionsAt(&arena, mm0, "t\n---\nl1: $ A. a P a -> A. a P b $ by ?\n", "by ?");
    try expectTitles(bare.items, &.{ "Apply gen [#1]", "Apply mp [l1_1, l1_2]", "Admit with sorry!" });
}

test "a rule whose conclusion the goal's relation cannot carry over is passed over" {
    // `ax` concludes `?h1` with an empty context, which would have to be
    // rewritten away, but the theory cannot rewrite inside a sequent. The
    // attempt fails with a line for `ax` already written.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const mm0_src = try helpers.readProofCase(arena.allocator(), "fail_missing_transport", "mm0");
    const proof_src = "ipm\n---\nl1: $ ?h1 ⊢ ?h1 $ by ?\n";
    const suggestions = try actionsAt(&arena, mm0_src, proof_src, "by ?");
    for (suggestions.items) |item| {
        try std.testing.expect(std.mem.indexOf(u8, item.title, "Apply ax") == null);
    }
}
