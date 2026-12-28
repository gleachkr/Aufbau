//! A theory's own tactics, `<stem>.lua`, in the language server.

const std = @import("std");
const mm0 = @import("mm0");
const support = @import("./lsp_support.zig");
const Session = support.Session;
const testPosition = support.testPosition;

const Tactics = mm0.CompilerSupport.Tactics;

const dir = "file:///tmp/lsp-scripts/";
const mm0_uri = dir ++ "main.mm0";
const proof_uri = dir ++ "main.auf";
const script_uri = dir ++ "main.lua";

const mm0_text = "provable sort wff;\nterm a: wff;\nterm b: wff;\naxiom pa: $ a $;\naxiom pb: $ b $;\ntheorem t: $ a $;\ntheorem u: $ a $;\n";
const proof_text = "t\n---\nl1: $ a $ by easy!\n\nu\n---\nl1: $ a $ by pa\n";
/// Proofs of both theorems of `mm0_text`, for a test that adds a third.
const proved = "t\n---\nl1: $ a $ by pa\n\nu\n---\nl1: $ a $ by pa\n\n";
const works = "tactic(\"easy\", function(goal) return rule.pa() end)\n";

fn openAll(session: *Session, script: []const u8) !void {
    try session.handler.putDocument(script_uri, script, 1);
    try session.handler.putDocument(mm0_uri, mm0_text, 1);
    try session.open(proof_uri, proof_text);
}

test "LSP runs the theory's tactics and checks again when their script changes" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try openAll(&session, works);
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
    const before = session.checks();

    // A proof that is no longer right: only the block with the call is
    // checked again.
    session.transport.clearMessages();
    try session.change(script_uri, 2, "tactic(\"easy\", function(goal) return rule.pb() end)\n");
    try std.testing.expect(!session.transport.lastPublishedNone(proof_uri));
    try std.testing.expectEqual(before.run + 1, session.checks().run);

    session.transport.clearMessages();
    try session.change(script_uri, 3, works);
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
}

test "LSP runs a tactic that tries others" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try openAll(&session, "tactic(\"easy\", function(goal)\n" ++
        "  return try(goal, call.other {}) and try(goal, call.other {}) and rule.pa()\n" ++
        "end)\ntactic(\"other\", function() return rule.pa() end)\n");
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
}

test "LSP reports a script that does not load in the script" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const broken = "\n  local x = = 1\n";
    try openAll(&session, broken);
    try std.testing.expect(session.transport.containsMessage("unexpected symbol near '='"));
    const ranges = try session.transport.publishedRanges(session.arena(), script_uri);
    try std.testing.expectEqual(1, ranges.len);
    try support.expectRangeText(broken, ranges[0], "local x = = 1");
    // The call says why there is no such tactic.
    try std.testing.expect(session.transport.containsMessage("main.lua:2: unexpected symbol"));

    session.transport.clearMessages();
    try session.change(script_uri, 2, works);
    try std.testing.expect(session.transport.lastPublishedNone(script_uri));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
}

test "LSP reports on a script when no open theory uses it" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    // Without its theory there is nothing to load it for.
    try session.open(script_uri, "x = = 1");
    try std.testing.expect(session.transport.lastPublishedNone(script_uri));
}

test "LSP offers the theory's tactics and puts in the proofs they find" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const arena = session.arena();
    try session.handler.putDocument(script_uri, works, 1);
    try session.handler.putDocument(mm0_uri, mm0_text, 1);
    const text = "t\n---\nl1: $ a $ by easy?\n";
    try session.open(proof_uri, text);

    const completions = (try session.handler.@"textDocument/completion"(arena, .{
        .textDocument = .{ .uri = proof_uri },
        .position = try testPosition(text, "easy?"),
    })).?;
    var offered = false;
    for (completions.completion_list.items) |item| {
        if (std.mem.eql(u8, item.label, "easy?")) offered = true;
    }
    try std.testing.expect(offered);

    const actions = try session.codeActions(proof_uri, text, "easy?");
    const edit = support.codeActionSingleEdit(actions[0].code_action, proof_uri).?;
    try std.testing.expectEqualStrings("pa", edit.newText);
}

const TestTactic = struct {
    session: *Session,
    version: i32 = 1,

    /// Open or change the proof, and say how many tactics its check ran.
    fn edit(self: *TestTactic, text: []const u8) !usize {
        const calls = &self.session.handler.check_memo.calls;
        const before = calls.runs;
        self.session.transport.clearMessages();
        self.version += 1;
        try self.session.change(proof_uri, self.version, text);
        return calls.runs - before;
    }
};

const three_calls =
    \\t
    \\---
    \\l1: $ b $ by pb
    \\l2: $ a $ by easy!
    \\l3: $ b $ by pb
    \\l4: $ a $ by same! [l2]
    \\
    \\u
    \\---
    \\l1: $ a $ by pa
    \\
;

const same_script = works ++
    \\tactic("same", function(goal) return have(goal, call.easy {}) and rule.pa() end)
    \\
;

/// `text` with `from`, which it has once, as `to`.
fn with(arena: std.mem.Allocator, text: []const u8, from: []const u8, to: []const u8) ![]const u8 {
    try std.testing.expectEqual(1, std.mem.count(u8, text, from));
    return try std.mem.replaceOwned(u8, arena, text, from, to);
}

test "LSP runs only the tactics an edit affects" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const arena = session.arena();
    try openAll(&session, same_script);
    var proof: TestTactic = .{ .session = &session };

    // Only `same!` is new: `easy!` had this goal in the text opened first,
    // and has it again in the line `same!` states.
    try std.testing.expectEqual(1, try proof.edit(three_calls));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));

    // Another line; a line in front; a line that fails, or is half typed,
    // for a while.
    try std.testing.expectEqual(0, try proof.edit(try with(arena, three_calls, "l1: $ b $ by pb", "l1: $ a $ by pa")));
    try std.testing.expectEqual(0, try proof.edit(try with(arena, three_calls, "l1: $ b", "l0: $ a $ by pa\nl1: $ b")));
    try std.testing.expectEqual(0, try proof.edit(try with(arena, three_calls, "l3: $ b $ by pb", "l3: $ b $ by p")));
    try std.testing.expect(!session.transport.lastPublishedNone(proof_uri));
    try std.testing.expectEqual(0, try proof.edit(try with(arena, three_calls, "l1: $ b $ by pb", "l1: $ b")));
    try std.testing.expect(!session.transport.lastPublishedNone(proof_uri));
    // Not the text of before, whose check the memo has whole.
    try std.testing.expectEqual(0, try proof.edit(try with(arena, three_calls, "l1: $ b $ by pb", "l1: $ b $  by pb")));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));

    // The arguments of a call.
    try std.testing.expectEqual(1, try proof.edit(try with(arena, three_calls, "same! [l2]", "same! [l1]")));

    // The script: its tactics, each once for a goal.
    session.transport.clearMessages();
    const before = session.handler.check_memo.calls.runs;
    try session.change(script_uri, 2, same_script ++ "\n");
    try std.testing.expectEqual(before + 2, session.handler.check_memo.calls.runs);
}

test "LSP runs a tactic again when the proof kept for its call no longer checks" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const arena = session.arena();
    // The proof cites the first line it finds that says so.
    try openAll(&session, "local facts = fact_index(function(s) return s end)\n" ++
        "tactic(\"old\", function(goal) local s, p = facts(goal)() return s and rule.both { p } or fail 'none' end)\n");
    try session.change(mm0_uri, 2, mm0_text ++ "axiom both: $ a $ > $ a $;\ntheorem v: $ a $;\n");
    var proof: TestTactic = .{ .session = &session };
    const text = "t\n---\nl1: $ a $ by pa\n\nu\n---\nl1: $ a $ by pa\n\nv\n---\nl1: $ a $ by pa\nl2: $ b $ by pb\nl3: $ a $ by old!\n";
    try std.testing.expectEqual(1, try proof.edit(text));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
    try std.testing.expectEqual(0, try proof.edit(try with(arena, text, "l2: $ b $ by pb", "l2: $ a $ by pa")));

    // The line it cites is another; then there is none.
    const renamed = try with(arena, text, "l1: $ a $ by pa\nl2", "m1: $ a $ by pa\nl2");
    try std.testing.expectEqual(1, try proof.edit(renamed));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
    const none = try with(arena, renamed, "m1: $ a $ by pa\n", "");
    try std.testing.expectEqual(1, try proof.edit(none));
    try std.testing.expect(session.transport.containsMessage("none"));

    // The miss is kept while nothing the call can see changes, and is
    // shown where the line is.
    const moved = try with(arena, none, "l2: $ b $ by pb\n", "l2: $ b $   by   pb\n");
    try std.testing.expectEqual(0, try proof.edit(moved));
    try std.testing.expect(session.transport.containsMessage("none"));
    const ranges = try session.transport.publishedRanges(arena, proof_uri);
    try support.expectRangeText(moved, ranges[0], "old!");

    // The proof that cited `l1` went when one without it held.
    try std.testing.expectEqual(1, try proof.edit(text));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
}

test "LSP runs a tactic that failed again when the theory or a fact before it changes" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const arena = session.arena();
    const theory = mm0_text ++ "axiom ab: $ b $ > $ a $;\ntheorem v: $ a $;\n";
    try openAll(&session, "local facts = fact_index(function(s) return s.head end)\n" ++
        "tactic(\"from\", function(goal)\n" ++
        "  local s, p = facts('b')()\n" ++
        "  return rule.extra and rule.extra() or s and rule.ab { p } or fail 'nothing gives it'\n" ++
        "end)\n");
    try session.change(mm0_uri, 2, theory);
    var proof: TestTactic = .{ .session = &session };
    const text = proved ++ "v\n---\nl1: $ a $ by pa\nl2: $ a $ by from!\n";
    try std.testing.expectEqual(1, try proof.edit(text));
    try std.testing.expect(session.transport.containsMessage("nothing gives it"));
    try std.testing.expectEqual(0, try proof.edit(try with(arena, text, "l1: $ a $ by pa\nl2", "l1: $ a $  by pa\nl2")));

    // The label is the same, and what the line says another.
    try std.testing.expectEqual(1, try proof.edit(try with(arena, text, "v\n---\nl1: $ a $ by pa", "v\n---\nl1: $ b $ by pb")));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
    _ = try proof.edit(text);
    try std.testing.expect(!session.transport.lastPublishedNone(proof_uri));

    // A rule more.
    session.transport.clearMessages();
    try session.change(mm0_uri, 3, try with(arena, theory, "axiom ab", "axiom extra: $ a $;\naxiom ab"));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
}

/// Contexts are an `@acui` bag, so the lines around one with a hole do not
/// fill it before its proof is found.
const contexts_mm0 =
    \\delimiter $ ( ) , $;
    \\strict provable sort wff;
    \\--| @hole _
    \\sort ctx;
    \\term ctx_eq (G H: ctx): wff;
    \\term emp: ctx;
    \\--| @acui ctx_assoc ctx_comm emp ctx_idem
    \\term join (G H: ctx): ctx;
    \\infixl join: $,$ prec 5;
    \\--| @relation ctx ctx_eq ctx_refl ctx_trans ctx_sym _
    \\axiom ctx_refl (G: ctx): $ ctx_eq G G $;
    \\axiom ctx_trans (G H K: ctx): $ ctx_eq G H $ > $ ctx_eq H K $ > $ ctx_eq G K $;
    \\axiom ctx_sym (G H: ctx): $ ctx_eq G H $ > $ ctx_eq H G $;
    \\axiom ctx_assoc (G H K: ctx): $ ctx_eq ((G , H) , K) (G , (H , K)) $;
    \\axiom ctx_comm (G H: ctx): $ ctx_eq (G , H) (H , G) $;
    \\axiom ctx_idem (G: ctx): $ ctx_eq (G , G) G $;
    \\axiom ctx_unit (G: ctx): $ ctx_eq (emp , G) G $;
    \\term iff (p q: wff): wff; infixr iff: $<->$ prec 1;
    \\--| @relation wff iff biid bitr bisym mpbi
    \\axiom biid (p: wff): $ p <-> p $;
    \\axiom bitr (p q r: wff): $ p <-> q $ > $ q <-> r $ > $ p <-> r $;
    \\axiom bisym (p q: wff): $ p <-> q $ > $ q <-> p $;
    \\axiom mpbi (p q: wff): $ p <-> q $ > $ p $ > $ q $;
    \\--| @congr
    \\axiom join_congr (A B C D: ctx): $ ctx_eq A B $ > $ ctx_eq C D $ > $ ctx_eq (A , C) (B , D) $;
    \\term a: ctx; term b: ctx; term c: ctx;
    \\term T (x: ctx): wff;
    \\term S (x: ctx): wff;
    \\--| @congr
    \\axiom T_congr (A B: ctx): $ ctx_eq A B $ > $ T A <-> T B $;
    \\--| @congr
    \\axiom S_congr (A B: ctx): $ ctx_eq A B $ > $ S A <-> S B $;
    \\axiom pa: $ T a $;
    \\axiom pb: $ T b $;
    \\axiom up (G H: ctx): $ T G $ > $ S (G , H) $;
    \\term R: wff;
    \\axiom fa: $ S (a , c) $ > $ R $;
    \\axiom fb: $ S (b , c) $ > $ R $;
    \\axiom fr (G H: ctx): $ T (G , H) $;
    \\axiom out: $ T c $ > $ R $ > $ T b $;
    \\axiom r: $ R $;
    \\theorem t: $ T b $;
    \\
;

test "LSP finds the proof of a line with a hole again when the lines it must suit change" {
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try session.handler.putDocument(mm0_uri, contexts_mm0, 1);
    const text = "t\n---\nl1: $ T _ $ by exact!\nl2: $ S (a , c) $ by up [l1]\nl3: $ T b $ by pb\n";
    try session.open(proof_uri, text);
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
    var proof: TestTactic = .{ .session = &session };
    try std.testing.expectEqual(1, try proof.edit(try with(session.arena(), text, "S (a , c)", "S (b , c)")));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
}

test "LSP gives a warning once when a kept proof fails and its line is checked again" {
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try session.handler.putDocument(mm0_uri, contexts_mm0, 1);
    // `fr []` can be completed in several ways. The proof kept is `l0`.
    try session.open(proof_uri, "t\n---\nl0: $ R $ by r\nm0: $ T a $ by pa\nl1: $ T b $ by out [fr [], ref!]\n");
    var proof: TestTactic = .{ .session = &session };
    const swapped = "t\n---\nl0: $ T a $ by pa\nm0: $ R $ by r\nl1: $ T b $ by out [fr [], ref!]\n";
    // The second time from the check's memo.
    for ([_]usize{ 1, 0 }) |runs| {
        try std.testing.expectEqual(runs, try proof.edit(swapped));
        try std.testing.expectEqual(1, (try session.transport.publishedRanges(session.arena(), proof_uri)).len);
    }
}

test "LSP unpacks a proof that calls the tactics of a file with an import" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try openAll(&session, "");
    const user_uri = dir ++ "user.auf";
    const text = "w\n---\nl1: $ a $ by mine!\nl2: $ a $ by keep [pa []]\n";
    try session.handler.putDocument(dir ++ "user.lua", "tactic(\"mine\", function() return rule.pa() end)\n", 1);
    try session.handler.putDocument(dir ++ "user.mm0", "import \"main.mm0\";\naxiom keep: $ a $ > $ a $;\ntheorem w: $ a $;\n", 1);
    try session.open(user_uri, text);
    try std.testing.expect(session.transport.lastPublishedNone(user_uri));
    const actions = try session.codeActions(user_uri, text, "keep [pa");
    for (actions) |action| {
        if (std.mem.eql(u8, action.code_action.title, "Unpack inline application")) return;
    }
    return error.MissingUnpackCodeAction;
}

test "LSP drops what it kept for calls a proof that holds no longer has" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const arena = session.arena();
    try openAll(&session, works ++ "tactic(\"never\", function(goal) fail 'no' end)\n");
    var proof: TestTactic = .{ .session = &session };
    const calls = &session.handler.check_memo.calls;
    const text = "t\n---\nl1: $ a $ by easy!\nl2: $ b $ by never!\nl3: $ a $ by easy! [l1]\n\nu\n---\nl1: $ a $ by pa\n";
    _ = try proof.edit(text);
    try std.testing.expectEqual(.{ 2, 1 }, kept(calls));
    // While it has an error everything stays, beside how the other two
    // lines fail without the first.
    _ = try proof.edit(try with(arena, text, "l1: $ a $ by easy!\n", ""));
    try std.testing.expectEqual(.{ 2, 3 }, kept(calls));
    _ = try proof.edit(try with(arena, text, "l2: $ b $ by never!\nl3: $ a $ by easy! [l1]\n", ""));
    try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
    try std.testing.expectEqual(.{ 1, 0 }, kept(calls));
}

/// How many proofs and how many failures are kept, over all theorems.
fn kept(calls: anytype) [2]usize {
    var counts: [2]usize = .{ 0, 0 };
    var it = calls.theorems.valueIterator();
    while (it.next()) |theorem| {
        counts[0] += theorem.*.proofs.count();
        counts[1] += theorem.*.failures.count();
    }
    return counts;
}

test "LSP offers a proof whose own lines call tactics" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try session.handler.putDocument(script_uri, works ++
        "tactic(\"steps\", function(goal) return rule.same { have(goal, call.easy {}) } end)\n", 1);
    try session.handler.putDocument(mm0_uri, mm0_text ++ "axiom same (p: wff): $ p $ > $ p $;\ntheorem v: $ a $;\n", 1);
    const text = proved ++ "v\n---\nl1: $ a $ by steps?\n";
    try session.open(proof_uri, text);
    const actions = try session.codeActions(proof_uri, text, "steps?");
    const edit = support.codeActionSingleEdit(actions[0].code_action, proof_uri).?;
    try std.testing.expect(std.mem.containsAtLeast(u8, edit.newText, 1, "by easy!"));
    try std.testing.expect(std.mem.containsAtLeast(u8, edit.newText, 1, "by same ["));
}

test "LSP keeps the error of an open script when a file that reads it is closed" {
    try Tactics.require("lua");
    const user_mm0 = dir ++ "user.mm0";
    const user_proof = dir ++ "user.auf";
    for ([_]bool{ true, false }) |serial| {
        var session: Session = undefined;
        if (serial) session.initSerial() else session.init();
        defer session.deinit();
        try openAll(&session, "x = = 1\n");
        try session.handler.putDocument(user_mm0, "import \"main.mm0\";\ntheorem w: $ a $;\n", 1);
        try session.open(user_proof, "w\n---\nl1: $ a $ by easy!\n");

        // The other proof still shows it.
        try session.close(user_proof);
        try std.testing.expect(!session.transport.lastPublishedNone(script_uri));
        // No proof does: the script reports on itself.
        try session.close(proof_uri);
        try std.testing.expect(!session.transport.lastPublishedNone(script_uri));
        try session.change(script_uri, 2, works);
        try std.testing.expect(session.transport.lastPublishedNone(script_uri));
    }
}

test "LSP shows a library's errors when it is opened beside a file that reads it" {
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const user_mm0 = dir ++ "user.mm0";
    const user_proof = dir ++ "user.auf";
    try session.handler.putDocument(mm0_uri, mm0_text, 1);
    try session.handler.putDocument(user_mm0, "import \"main.mm0\";\ntheorem w: $ a $;\n", 1);
    try session.open(user_proof, "w\n---\nl1: $ a $ by pa\n");
    try session.open(proof_uri, "t\n---\nl1: $ a $ by pb\n\nu\n---\nl1: $ a $ by pa\n");
    try session.change(user_proof, 2, "w\n---\nl1: $ a $  by pa\n");
    try std.testing.expect(!session.transport.lastPublishedNone(proof_uri));
}

test "LSP clears a script's error when the theory it is for is closed" {
    try Tactics.require("lua");
    for ([_]bool{ true, false }) |serial| {
        var session: Session = undefined;
        if (serial) session.initSerial() else session.init();
        defer session.deinit();
        try openAll(&session, "x = term.a()\n");
        try std.testing.expect(!session.transport.lastPublishedNone(script_uri));
        try session.close(mm0_uri);
        try std.testing.expect(session.transport.lastPublishedNone(script_uri));
    }
}

test "LSP says a proof file has no theory once no root reads it any more" {
    for ([_]bool{ true, false }) |serial| {
        var session: Session = undefined;
        if (serial) session.initSerial() else session.init();
        defer session.deinit();
        const user_mm0 = dir ++ "user.mm0";
        const user_proof = dir ++ "user.auf";
        // Its theory is closed.
        try session.handler.putDocument(mm0_uri, mm0_text, 1);
        try session.handler.putDocument(user_mm0, "import \"main.mm0\";\ntheorem w: $ a $;\n", 1);
        try session.open(user_proof, "w\n---\nl1: $ a $ by pa\n");
        try session.open(proof_uri, proved);
        try std.testing.expect(session.transport.lastPublishedNone(proof_uri));
        try session.close(mm0_uri);
        try std.testing.expect(!session.transport.lastPublishedNone(proof_uri));

        // The include of it is gone.
        const lemmas = dir ++ "lemmas.auf";
        try session.open(mm0_uri, mm0_text);
        try session.open(lemmas, "lemma more: $ a $\n---\nl1: $ a $ by pa\n");
        try session.change(proof_uri, 2, "include \"lemmas.auf\";\n\n" ++ proved);
        try std.testing.expect(session.transport.lastPublishedNone(lemmas));
        session.transport.clearMessages();
        try session.change(proof_uri, 3, proved);
        try std.testing.expect(!session.transport.lastPublishedNone(lemmas));
    }
}

test "LSP asks to be told of files that change on disk, and checks what reads them" {
    try Tactics.require("lua");
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = std.testing.io;
    try tmp.dir.writeFile(io, .{ .sub_path = "main.mm0", .data = mm0_text });
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const arena = session.arena();
    _ = session.handler.initialize(arena, .{ .capabilities = .{ .workspace = .{
        .didChangeWatchedFiles = .{ .dynamicRegistration = true },
    } } });
    try session.handler.initialized(arena, .{});
    try std.testing.expect(session.transport.containsMessage("**/*.{mm0,auf,lua}"));

    const root = try tmp.dir.realPathFileAlloc(io, ".", arena);
    const proof = try std.fmt.allocPrint(arena, "file://{s}/main.auf", .{root});
    const script = try std.fmt.allocPrint(arena, "file://{s}/main.lua", .{root});
    try session.open(proof, proof_text);
    try std.testing.expect(!session.transport.lastPublishedNone(proof));
    try tmp.dir.writeFile(io, .{ .sub_path = "main.lua", .data = works });
    try session.handler.@"workspace/didChangeWatchedFiles"(arena, .{
        .changes = &.{.{ .uri = script, .type = .Created }},
    });
    try session.settle();
    try std.testing.expect(session.transport.lastPublishedNone(proof));
}

test "LSP says again whether a later line has the label a kept failure is about" {
    try Tactics.require("lua");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    const arena = session.arena();
    try openAll(&session, works ++ "tactic(\"cites\", function(goal, p) return rule.pa() end)\n");
    try session.change(mm0_uri, 2, mm0_text ++ "axiom two: $ a $ > $ a $ > $ a $;\ntheorem v: $ a $;\n");
    var proof: TestTactic = .{ .session = &session };
    const text = proved ++ "v\n---\nl1: $ a $ by two [easy!, m]\nl2: $ a $ by pa\n";
    _ = try proof.edit(text);
    try std.testing.expect(!session.transport.containsMessage("later line"));
    _ = try proof.edit(try with(arena, text, "l2:", "m:"));
    try std.testing.expect(session.transport.containsMessage("later line"));
    _ = try proof.edit(try with(arena, text, "l2: $ a $ by", "l2: $ a $  by"));
    try std.testing.expect(!session.transport.containsMessage("later line"));
}

test "LSP writes a found proof with the parameters of the calls in it" {
    try Tactics.require("lua");
    try Tactics.require("search");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try session.handler.putDocument(script_uri, "tactic(\"deep\", function(goal) return rule.same { call.auto { depth = 3 } } end)\n", 1);
    try session.handler.putDocument(mm0_uri, mm0_text ++ "axiom same (p: wff): $ p $ > $ p $;\ntheorem v: $ a $;\n", 1);
    const text = proved ++ "v\n---\nl1: $ a $ by deep?\n";
    try session.open(proof_uri, text);
    const actions = try session.codeActions(proof_uri, text, "deep?");
    const edit = support.codeActionSingleEdit(actions[0].code_action, proof_uri).?;
    try std.testing.expectEqualStrings("same [auto! (depth: 3) []]", edit.newText);
}

test "LSP finds a proof for a marker beside a tactic call" {
    try Tactics.require("lua");
    try Tactics.require("search");
    var session: Session = undefined;
    session.init();
    defer session.deinit();
    try session.handler.putDocument(script_uri, works, 1);
    try session.handler.putDocument(mm0_uri, mm0_text ++ "axiom two: $ a $ > $ b $ > $ a $;\ntheorem v: $ a $;\n", 1);
    const text = proved ++ "v\n---\nl1: $ a $ by two [easy!, exact?]\n";
    try session.open(proof_uri, text);
    const actions = try session.codeActions(proof_uri, text, "exact?");
    const edit = support.codeActionSingleEdit(actions[0].code_action, proof_uri).?;
    try std.testing.expectEqualStrings("pb []", edit.newText);
}
