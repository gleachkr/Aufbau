const std = @import("std");
const mm0 = @import("mm0");

const SearchDriver = mm0.CompilerSupport.SearchDriver;

const test_mm0 =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\--| @hole _A
    \\sort ty;
    \\term o: ty;
    \\term isty (A: ty): wff;
    \\term P: wff;
    \\term Q: wff;
    \\term R: wff;
    \\axiom p: $ P $;
    \\axiom use: $ P $ > $ Q $;
    \\axiom both: $ P $ > $ Q $ > $ R $;
    \\axiom o_ty: $ isty o $;
    \\theorem t1: $ R $;
    \\theorem t2: $ R $;
    \\theorem t3: $ isty o $;
;

fn run(proof_src: []const u8) !SearchDriver.Result {
    return runWith(proof_src, .{});
}

fn runWith(proof_src: []const u8, options: SearchDriver.Options) !SearchDriver.Result {
    return SearchDriver.run(std.testing.allocator, test_mm0, proof_src, options);
}

/// `proof_src` with every marker's edits made, as `--fill` makes them.
fn applyEdits(
    proof_src: []const u8,
    markers: []const SearchDriver.Marker,
) ![]u8 {
    var edits = std.ArrayListUnmanaged(SearchDriver.Edit).empty;
    defer edits.deinit(std.testing.allocator);
    for (markers) |marker| {
        if (marker.filled_assertion) |edit| {
            try edits.append(std.testing.allocator, edit);
        }
        if (marker.edit) |edit| try edits.append(std.testing.allocator, edit);
    }
    var text = std.Io.Writer.Allocating.init(std.testing.allocator);
    errdefer text.deinit();
    try SearchDriver.writeEdits(&text.writer, proof_src, edits.items);
    return text.toOwnedSlice();
}

test "search driver edits are refused when they overlap" {
    var edits = [_]SearchDriver.Edit{
        .{ .span = .{ .start = 4, .end = 8 }, .text = "y" },
        .{ .span = .{ .start = 0, .end = 5 }, .text = "x" },
    };
    var text = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer text.deinit();
    try std.testing.expectError(
        error.OverlappingEdits,
        SearchDriver.writeEdits(&text.writer, "abcdefgh", &edits),
    );
}

test "search driver keeps a proof's scripts when finds before it change the text's length" {
    const Tactics = mm0.CompilerSupport.Tactics;
    try Tactics.require("search");
    try Tactics.require("lua");
    const proof_src =
        \\t1
        \\---
        \\l1: $ P $ by exact?
        \\l2: $ R $ by both [l1, use [l1]]
        \\
        \\t2
        \\---
        \\l1: $ P $ by u?
        \\l2: $ R $ by both [l1, use [l1]]
        \\
        \\t3
        \\---
        \\l1: $ isty o $ by o_ty
    ;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // As if `t2` were the first proof of a file that imports `t1`'s.
    const loaded = try Tactics.ofTheory(arena.allocator(), &.{.{
        .label = "u.lua",
        .text = "tactic(\"u\", function() return rule.p {} end)",
        .from = std.mem.indexOf(u8, proof_src, "t2").?,
    }});
    var result = try runWith(proof_src, .{ .tactics = &loaded.registry });
    defer result.deinit();
    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    for (result.markers) |marker| try std.testing.expectEqual(.found, marker.outcome);
    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(filled, result.text);
}

test "search driver puts each find in place for the markers after it" {
    try mm0.CompilerSupport.Tactics.require("search");
    const proof_src =
        \\t1
        \\---
        \\l1: $ P $ by exact?
        \\l2: $ Q $ by use [exact?]
        \\l3: $ R $ by auto?
        \\
        \\t2
        \\---
        \\l1: $ R $ by both [p [], use [p []]]
        \\
        \\t3
        \\---
        \\l1: $ isty o $ by o_ty
    ;
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 3), result.markers.len);
    for (result.markers) |marker| {
        try std.testing.expectEqual(.found, marker.outcome);
    }
    try std.testing.expectEqualStrings("p", result.markers[0].suggestions[0]);
    try std.testing.expectEqualStrings("l1", result.markers[1].suggestions[0]);
    try std.testing.expectEqualStrings("both [l1, l2]", result.markers[2].suggestions[0]);
    try std.testing.expectEqualStrings("t1", result.markers[2].theorem);
    try std.testing.expectEqualStrings("l3", result.markers[2].label);
    try std.testing.expect(std.mem.startsWith(
        u8,
        result.text,
        \\t1
        \\---
        \\l1: $ P $ by p
        \\l2: $ Q $ by use [l1]
        \\l3: $ R $ by both [l1, l2]
        ,
    ));
    // Spans index the text the run was given, not the working text.
    for (result.markers) |marker| {
        try std.testing.expect(std.mem.startsWith(
            u8,
            proof_src[marker.span.start..],
            marker.tactic,
        ));
    }
    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(result.text, filled);
}

test "search driver leaves a missed marker as written and continues" {
    try mm0.CompilerSupport.Tactics.require("search");
    const proof_src =
        \\t1
        \\---
        \\l1: $ R $ by exact?
        \\
        \\t2
        \\---
        \\l1: $ R $ by both [exact?, use [p []]]
        \\
        \\t3
        \\---
        \\l1: $ isty o $ by o_ty
    ;
    // `R` is two steps above the axiom `p`: no proof of one step.
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    try std.testing.expectEqual(.missed, result.markers[0].outcome);
    // `exact?` tried every proof of one step, and no limit stopped it.
    try std.testing.expect(result.markers[0].end.exhaustive);
    try std.testing.expectEqual(null, result.markers[0].end.stop);
    try std.testing.expectEqual(@as(usize, 0), result.markers[0].suggestions.len);
    try std.testing.expectEqual(.found, result.markers[1].outcome);
    try std.testing.expectEqualStrings("t2", result.markers[1].theorem);
    try std.testing.expect(std.mem.indexOf(
        u8,
        result.text,
        "l1: $ R $ by exact?",
    ) != null);
}

test "search driver does not search after a line that does not check" {
    try mm0.CompilerSupport.Tactics.require("search");
    const proof_src =
        \\t1
        \\---
        \\l1: $ Q $ by p []
        \\l2: $ R $ by exact?
        \\
        \\t2
        \\---
        \\l1: $ R $ by both [p [], use [exact?]]
        \\
        \\t3
        \\---
        \\l1: $ isty o $ by o_ty
    ;
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    try std.testing.expectEqual(.not_searched, result.markers[0].outcome);
    try std.testing.expectEqualStrings("l1", result.markers[0].blocked_by.?);
    try std.testing.expectEqual(.found, result.markers[1].outcome);
}

// The lemma after the malformed header stays in scope for `t2`'s line.
test "search driver searches past a malformed block header" {
    try mm0.CompilerSupport.Tactics.require("search");
    const proof_src =
        \\t1
        \\-
        \\l1: $ R $ by both [p [], use [p []]]
        \\
        \\lemma lq: $ Q $
        \\---
        \\l1: $ Q $ by use [p []]
        \\
        \\t2
        \\---
        \\l1: $ Q $ by lq
        \\l2: $ R $ by both [exact?, l1]
        \\
        \\t3
        \\---
        \\l1: $ isty _A $ by auto?
        \\l2: $ isty o $ by o_ty
    ;
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    try std.testing.expectEqual(.found, result.markers[0].outcome);
    try std.testing.expectEqualStrings("t2", result.markers[0].theorem);
    try std.testing.expectEqual(.found, result.markers[1].outcome);
    try std.testing.expectEqual(@as(usize, 1), result.markers[1].holes.len);
    try std.testing.expectEqualStrings("o", result.markers[1].holes[0].value);
}

test "search driver searches each block in the theory one walk reaches it in" {
    try mm0.CompilerSupport.Tactics.require("search");
    // The find in t1 makes the text longer before the lemma and t3, whose
    // spans and filled assertion must still index the text as given; no
    // statement names the last block.
    const proof_src =
        \\t1
        \\---
        \\l1: $ P $ by exact?
        \\l2: $ R $ by both [l1, use [l1]]
        \\
        \\lemma lq: $ Q $
        \\---
        \\l1: $ Q $ by use [exact?]
        \\
        \\t2
        \\---
        \\l1: $ R $ by both [p [], lq]
        \\
        \\t3
        \\---
        \\l1: $ isty _A $ by auto?
        \\l2: $ isty o $ by o_ty
        \\
        \\nosuch
        \\---
        \\l1: $ P $ by exact?
        \\
    ;
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 4), result.markers.len);
    const expected = [_]struct { []const u8, @TypeOf(result.markers[0].outcome) }{
        .{ "t1", .found },
        .{ "lq", .found },
        .{ "t3", .found },
        .{ "nosuch", .failed },
    };
    for (result.markers, expected) |marker, want| {
        try std.testing.expectEqualStrings(want[0], marker.theorem);
        try std.testing.expectEqual(want[1], marker.outcome);
        try std.testing.expect(std.mem.startsWith(
            u8,
            proof_src[marker.span.start..],
            marker.tactic,
        ));
    }
    try std.testing.expectEqual(error.MissingTheorem, result.markers[3].failure.?);
    try std.testing.expectEqualStrings("o", result.markers[2].holes[0].value);

    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(
        \\t1
        \\---
        \\l1: $ P $ by p
        \\l2: $ R $ by both [l1, use [l1]]
        \\
        \\lemma lq: $ Q $
        \\---
        \\l1: $ Q $ by use [p []]
        \\
        \\t2
        \\---
        \\l1: $ R $ by both [p [], lq]
        \\
        \\t3
        \\---
        \\l1: $ isty o $ by o_ty
        \\l2: $ isty o $ by o_ty
        \\
        \\nosuch
        \\---
        \\l1: $ P $ by exact?
        \\
    , filled);
}

test "search driver searches a theorem's first block and fails a later one as extra" {
    try mm0.CompilerSupport.Tactics.require("search");
    const proof_src =
        \\t1
        \\---
        \\l1: $ P $ by exact?
        \\l2: $ R $ by both [l1, use [l1]]
        \\
        \\t1
        \\---
        \\l1: $ P $ by exact?
        \\
    ;
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    try std.testing.expectEqual(.found, result.markers[0].outcome);
    try std.testing.expectEqual(.failed, result.markers[1].outcome);
    try std.testing.expectEqual(error.MissingTheorem, result.markers[1].failure.?);
}

test "search driver reports the hole values a find gives its line" {
    try mm0.CompilerSupport.Tactics.require("search");
    const proof_src =
        \\t1
        \\---
        \\l1: $ R $ by both [p [], use [p []]]
        \\
        \\t2
        \\---
        \\l1: $ R $ by both [p [], use [p []]]
        \\
        \\t3
        \\---
        \\l1: $ isty _A $ by auto?
        \\l2: $ isty o $ by o_ty
    ;
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 1), result.markers.len);
    const marker = result.markers[0];
    try std.testing.expectEqual(.found, marker.outcome);
    try std.testing.expectEqualStrings("o_ty", marker.suggestions[0]);
    try std.testing.expectEqual(@as(usize, 1), marker.holes.len);
    try std.testing.expectEqualStrings("_A", marker.holes[0].name);
    try std.testing.expectEqualStrings("o", marker.holes[0].value);

    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expect(std.mem.endsWith(
        u8,
        filled,
        \\l1: $ isty o $ by o_ty
        \\l2: $ isty o $ by o_ty
        ,
    ));
}

test "search driver finds two markers on one line and fills its assertion once" {
    try mm0.CompilerSupport.Tactics.require("search");
    // Each marker's find is checked in the whole line, while the other
    // marker still stands there (#409).
    const proof_src =
        \\t3
        \\---
        \\l1: $ isty _A $ by pair [exact?, auto?]
    ;
    var result = try SearchDriver.run(std.testing.allocator,
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\--| @hole _A
        \\sort ty;
        \\term o: ty;
        \\term isty (A: ty): wff;
        \\term P: wff;
        \\term Q: wff;
        \\axiom p: $ P $;
        \\axiom use: $ P $ > $ Q $;
        \\axiom pair: $ P $ > $ Q $ > $ isty o $;
        \\theorem t3: $ isty o $;
    , proof_src, .{});
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    for (result.markers) |marker| {
        try std.testing.expectEqual(.found, marker.outcome);
    }
    try std.testing.expect(result.markers[0].filled_assertion != null);
    try std.testing.expect(result.markers[1].filled_assertion == null);
    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(
        \\t3
        \\---
        \\l1: $ isty o $ by pair [p [], use [p []]]
    , filled);
}

test "search driver proves two markers of a line together when one's goal is a hole" {
    try mm0.CompilerSupport.Tactics.require("search");
    // The second marker's goal is `_w`, which nothing has fixed yet, so
    // the first marker's slot is searched with its line, and the proof
    // found fills both.
    const proof_src =
        \\t
        \\---
        \\l1: $ p /\ _w $ by both [auto?, auto?]
        \\l2: $ p /\ q $ by both [#1, #2]
    ;
    var result = try SearchDriver.run(std.testing.allocator,
        \\--| @hole _w
        \\provable sort wff;
        \\term an: wff > wff > wff;
        \\infixl an: $/\$ prec 20;
        \\axiom both (a b: wff): $ a $ > $ b $ > $ a /\ b $;
        \\theorem t (p q: wff): $ p $ > $ q $ > $ p /\ q $;
    , proof_src, .{});
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 1), result.markers.len);
    try std.testing.expectEqual(.found, result.markers[0].outcome);
    try std.testing.expectEqualStrings("both [#1, #1]", result.markers[0].suggestions[0]);
    // The proof replaces the line's application, and the line's hole is
    // reported and filled as for a proof in a marker's place.
    try std.testing.expectEqual(@as(usize, 1), result.markers[0].holes.len);
    try std.testing.expectEqualStrings("p", result.markers[0].holes[0].value);
    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(
        \\t
        \\---
        \\l1: $ p /\ p $ by both [#1, #1]
        \\l2: $ p /\ q $ by both [#1, #2]
    , filled);
}

test "search driver fills a line's anonymous holes and keeps its named unknowns" {
    try mm0.CompilerSupport.Tactics.require("search");
    // `l1` alone says what `?x` is, and `l2` needs it.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\--| @hole _
        \\--| @unknown ?
        \\provable sort wff;
        \\term P: wff;
        \\term Q: wff;
        \\term pair (a b: wff): wff;
        \\axiom pq: $ pair P Q $;
        \\axiom weak (a b: wff): $ a $ > $ Q $;
        \\theorem named: $ Q $;
        \\theorem mixed: $ Q $;
    ;
    const proof_src =
        \\named
        \\-----
        \\l1: $ pair ?x Q $ by exact?
        \\l2: $ Q $ by weak (b := $ ?x $) [l1]
        \\
        \\mixed
        \\-----
        \\l1: $ pair ?x _ $ by exact?
        \\l2: $ Q $ by weak (b := $ ?x $) [l1]
    ;
    var result = try SearchDriver.run(std.testing.allocator, mm0_src, proof_src, .{});
    defer result.deinit();
    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(
        \\named
        \\-----
        \\l1: $ pair ?x Q $ by pq
        \\l2: $ Q $ by weak (b := $ ?x $) [l1]
        \\
        \\mixed
        \\-----
        \\l1: $ pair ?x Q $ by pq
        \\l2: $ Q $ by weak (b := $ ?x $) [l1]
    , filled);
    var compiler = mm0.Compiler.initWithProof(std.testing.allocator, mm0_src, filled);
    std.testing.allocator.free(try compiler.compileMmb(std.testing.allocator));
}

const shared_slot_mm0 =
    \\provable sort wff;
    \\term im: wff > wff > wff;
    \\infixr im: $->$ prec 25;
    \\term S: wff;
    \\term Q: wff;
    \\term R: wff;
    \\axiom s: $ S $;
    \\axiom rq: $ R -> Q $;
    \\axiom r: $ R $;
    \\axiom r3 (a: wff): $ S $ > $ a -> Q $ > $ a $ > $ Q $;
    \\axiom r4 (a: wff): $ a -> Q $ > $ a $ > $ S $ > $ Q $;
    \\axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
    \\theorem t: $ Q $;
;

test "search driver searches a line whole from a slot beside open ones" {
    try mm0.CompilerSupport.Tactics.require("search");
    // The first slot's goal is `S`, but no proof of it alone checks in a
    // line whose other slots leave `a` open.
    const proof_src =
        \\t
        \\---
        \\l1: $ Q $ by r3 [auto?, auto?, auto?]
    ;
    var result = try SearchDriver.run(std.testing.allocator, shared_slot_mm0, proof_src, .{});
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 1), result.markers.len);
    try std.testing.expectEqual(.found, result.markers[0].outcome);
    try std.testing.expectEqualStrings("r3 [s [], rq [], r []]", result.markers[0].suggestions[0]);
}

test "search driver searches a line whole once for all its markers when that misses" {
    try mm0.CompilerSupport.Tactics.require("search");
    // Without `s` there is no proof of the line. Each `auto?` would search
    // the line whole, to the same outline: the first does, and the others
    // take its result. A marker with other limits searches for itself.
    const theory =
        \\provable sort wff;
        \\term im: wff > wff > wff;
        \\infixr im: $->$ prec 25;
        \\term S: wff;
        \\term Q: wff;
        \\term R: wff;
        \\axiom rq: $ R -> Q $;
        \\axiom r: $ R $;
        \\axiom r3 (a: wff): $ S $ > $ a -> Q $ > $ a $ > $ Q $;
        \\theorem t: $ Q $;
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ Q $ by r3 [auto?, auto?, auto? (depth: 2)]
    ;
    var result = try SearchDriver.run(std.testing.allocator, theory, proof_src, .{});
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 3), result.markers.len);
    const first = result.markers[0];
    try std.testing.expect(first.outcome == .missed or first.outcome == .cut_short);
    try std.testing.expect(first.cost.searched);
    try std.testing.expect(first.cost.ticks != 0);
    const second = result.markers[1];
    try std.testing.expectEqual(first.outcome, second.outcome);
    try std.testing.expectEqual(first.end, second.end);
    try std.testing.expectEqual(@as(u64, 0), second.cost.ticks);
    try std.testing.expect(!second.cost.searched);
    // Its limits differ, so its search is its own.
    try std.testing.expect(result.markers[2].cost.searched);
}

test "search driver folds a slot's proof into the proof of its line's application" {
    try mm0.CompilerSupport.Tactics.require("search");
    // `exact?` fills its slot. One proof then fills both `auto?` slots, so
    // it replaces the line's application, and has the first one in it.
    const proof_src =
        \\t
        \\---
        \\l1: $ Q $ by r4 [exact?, auto?, auto?]
    ;
    var result = try SearchDriver.run(std.testing.allocator, shared_slot_mm0, proof_src, .{});
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    try std.testing.expectEqual(.found, result.markers[0].outcome);
    try std.testing.expect(result.markers[0].edit == null);
    try std.testing.expectEqual(.found, result.markers[1].outcome);
    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(
        \\t
        \\---
        \\l1: $ Q $ by r4 [rq [], r [], s []]
    , filled);
}

test "search driver retries a miss with the larger limits its report advises" {
    try mm0.CompilerSupport.Tactics.require("search");
    const proof_src =
        \\t1
        \\---
        \\l1: $ R $ by auto? (depth: 1)
        \\
        \\t2
        \\---
        \\l1: $ R $ by both [exact?, use [p []]]
        \\
        \\t3
        \\---
        \\l1: $ isty o $ by o_ty
    ;
    var once = try run(proof_src);
    defer once.deinit();
    try std.testing.expectEqual(.missed, once.markers[0].outcome);
    // The depth limit hid the proof: a miss, but not the end of the search.
    try std.testing.expect(!once.markers[0].end.exhaustive);
    try std.testing.expectEqual(.depth, once.markers[0].end.stop.?);
    try std.testing.expectEqual(@as(usize, 0), once.markers[0].rounds.len);
    const retry = once.markers[0].retry.?;

    var result = try runWith(proof_src, .{ .retries = 1 });
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 2), result.markers.len);
    const marker = result.markers[0];
    try std.testing.expectEqual(.found, marker.outcome);
    try std.testing.expectEqual(@as(usize, 1), marker.rounds.len);
    try std.testing.expectEqual(.missed, marker.rounds[0].outcome);
    try std.testing.expectEqualStrings(retry, marker.rounds[0].retry);
    try std.testing.expectEqual(.found, result.markers[1].outcome);
    // The edits replace the markers as written, not as retried.
    const filled = try applyEdits(proof_src, result.markers);
    defer std.testing.allocator.free(filled);
    try std.testing.expectEqualStrings(result.text, filled);
    try std.testing.expect(std.mem.indexOf(u8, result.text, "auto?") == null);
}

test "search driver searches only the markers named, with default limits" {
    try mm0.CompilerSupport.Tactics.require("search");
    const nowhere: mm0.CompilerSupport.Search.Span = .{ .start = 0, .end = 0 };
    const depth_one: SearchDriver.Options = .{
        .only = .{ .theorem = "t1" },
        .params = &.{.{ .tactic = "auto?", .param = .{
            .name = "depth",
            .name_span = nowhere,
            .value = 1,
            .value_span = nowhere,
            .span = nowhere,
        } }},
    };
    const blocks =
        \\
        \\t2
        \\---
        \\l1: $ R $ by auto?
        \\
        \\t3
        \\---
        \\l1: $ isty o $ by o_ty
    ;

    // `t2`'s marker is not searched, and `R` needs depth 2.
    var limited = try runWith("t1\n---\nl1: $ R $ by auto?\n" ++ blocks, depth_one);
    defer limited.deinit();
    try std.testing.expectEqual(@as(usize, 1), limited.markers.len);
    try std.testing.expectEqualStrings("t1", limited.markers[0].theorem);
    try std.testing.expectEqual(.missed, limited.markers[0].outcome);

    // A marker's own depth wins over the run's.
    var own = try runWith("t1\n---\nl1: $ R $ by auto? (depth: 2)\n" ++ blocks, depth_one);
    defer own.deinit();
    try std.testing.expectEqual(@as(usize, 1), own.markers.len);
    try std.testing.expectEqual(.found, own.markers[0].outcome);
    try std.testing.expect(std.mem.endsWith(u8, own.text, blocks));

    var line = try runWith(
        "t1\n---\nl1: $ P $ by exact?\nl2: $ R $ by auto?\n" ++ blocks,
        .{ .only = .{ .theorem = "t1", .label = "l2" } },
    );
    defer line.deinit();
    try std.testing.expectEqual(@as(usize, 1), line.markers.len);
    try std.testing.expectEqualStrings("l2", line.markers[0].label);
}

test "search driver does not search a marker in an open goal's refs" {
    // The `?` owns its refs: its actions, not a search, replace it.
    const proof_src =
        \\t1
        \\---
        \\l1: $ P $ by p
        \\l2: $ R $ by ? [l1, auto?]
    ;
    var result = try run(proof_src);
    defer result.deinit();

    try std.testing.expectEqual(@as(usize, 1), result.markers.len);
    try std.testing.expectEqual(.not_searched, result.markers[0].outcome);
    try std.testing.expectEqual(@as(usize, 0), result.markers[0].suggestions.len);
    try std.testing.expectEqualStrings(proof_src, result.text);
}

test "search driver offers no proof that breaks a line citing the marker's unknown" {
    try mm0.CompilerSupport.Tactics.require("search");
    // `ax` proves l1 by giving ?G1 the value `hyp b`, but l2 then needs
    // `hyp b , h` to be `hyp a`. The search sees only l1; the whole proof
    // with `ax` in place does not check, so `ax` is not offered.
    const mm0_src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\--| @hole _ctx
        \\--| @unknown ?G
        \\sort ctx;
        \\term iff (a b: wff): wff;
        \\infixr iff: $<->$ prec 20;
        \\term ctx_eq (g h: ctx): wff;
        \\term emp: ctx;
        \\--| @acui ctx_assoc ctx_comm emp _
        \\term join (g h: ctx): ctx;
        \\term hyp (a: wff): ctx;
        \\term nd (g: ctx) (a: wff): wff;
        \\--| @relation wff iff iff_refl iff_trans iff_sym iff_mp
        \\axiom iff_refl (a: wff): $ a <-> a $;
        \\axiom iff_trans (a b c: wff): $ a <-> b $ > $ b <-> c $ > $ a <-> c $;
        \\axiom iff_sym (a b: wff): $ a <-> b $ > $ b <-> a $;
        \\axiom iff_mp (a b: wff): $ a <-> b $ > $ a $ > $ b $;
        \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
        \\axiom ctx_refl (g: ctx): $ ctx_eq g g $;
        \\axiom ctx_trans (g h i: ctx): $ ctx_eq g h $ > $ ctx_eq h i $ > $ ctx_eq g i $;
        \\axiom ctx_sym (g h: ctx): $ ctx_eq g h $ > $ ctx_eq h g $;
        \\axiom ctx_assoc (g h i: ctx): $ ctx_eq (join (join g h) i) (join g (join h i)) $;
        \\axiom ctx_comm (g h: ctx): $ ctx_eq (join g h) (join h g) $;
        \\axiom ctx_unit (g: ctx): $ ctx_eq (join emp g) g $;
        \\--| @congr
        \\axiom join_congr (g1 g2 h1 h2: ctx):
        \\  $ ctx_eq g1 g2 $ > $ ctx_eq h1 h2 $ > $ ctx_eq (join g1 h1) (join g2 h2) $;
        \\--| @congr
        \\axiom hyp_congr (a b: wff): $ a <-> b $ > $ ctx_eq (hyp a) (hyp b) $;
        \\--| @congr
        \\axiom nd_congr (g h: ctx) (a b: wff): $ ctx_eq g h $ > $ a <-> b $ > $ nd g a <-> nd h b $;
        \\axiom ax (a: wff): $ nd (hyp a) a $;
        \\axiom reit (g h: ctx) (a: wff): $ nd g a $ > $ nd (join g h) a $;
        \\theorem t (a b: wff): $ nd (hyp a) b $;
    ;
    const proof_src =
        \\t
        \\---
        \\l1: $ nd ?G1 b $ by auto?
        \\l2: $ nd (hyp a) b $ by reit [l1]
    ;
    var result = try SearchDriver.run(std.testing.allocator, mm0_src, proof_src, .{});
    defer result.deinit();
    try std.testing.expectEqual(@as(usize, 1), result.markers.len);
    try std.testing.expectEqual(.missed, result.markers[0].outcome);
}

test "search driver checks a proof as the compiler will, whatever the search brought up" {
    try mm0.CompilerSupport.Tactics.require("search");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const cwd = std.Io.Dir.cwd();
    const mm0_src = try cwd.readFileAlloc(std.testing.io, "tests/proof_cases/pelletier.mm0", allocator, .unlimited);
    const auf_src = try cwd.readFileAlloc(std.testing.io, "tests/proof_cases/pelletier.auf", allocator, .unlimited);

    // The proof of a slot deep in `pel34`, whose context comes to hold two
    // instances of a `∀` for one `all_left`. Which one the checker takes when
    // the proof does not say must not depend on the variable that came up
    // first: the search brings them up in another order than the proof does.
    const theorem = std.mem.indexOf(u8, auf_src, "\npel34\n").?;
    const slot = "all_left (p := $ ¬ ∀ y (P x ↔ P y) $) [";
    const start = slot.len + std.mem.lastIndexOf(
        u8,
        auf_src[0..std.mem.indexOfPos(u8, auf_src, theorem, "\n\npel35").?],
        slot,
    ).?;
    var end = start;
    var depth: usize = 1;
    while (true) : (end += 1) switch (auf_src[end]) {
        '[' => depth += 1,
        ']' => {
            depth -= 1;
            if (depth == 0) break;
        },
        else => {},
    };
    const proof_src = try std.mem.concat(allocator, u8, &.{ auf_src[0..start], "auto?", auf_src[end..] });
    var result = try SearchDriver.run(std.testing.allocator, mm0_src, proof_src, .{});
    defer result.deinit();
    try std.testing.expectEqual(@as(usize, 1), result.markers.len);
    try std.testing.expectEqual(.found, result.markers[0].outcome);
    var compiler = mm0.Compiler.initWithProof(std.testing.allocator, mm0_src, result.text);
    std.testing.allocator.free(try compiler.compileMmb(std.testing.allocator));
}
