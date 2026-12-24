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
