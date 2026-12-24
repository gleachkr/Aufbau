//! How a compile takes the proofs a tactic offers a call `name!`. The
//! tactic here offers rule names, right or wrong; what the real ones find
//! is in the proof cases `pass_tactic_call` and `fail_tactic_call_*`.

const std = @import("std");
const tactic = @import("../api.zig");
const Pipeline = @import("../../compiler/pipeline.zig");
const CompilerContext = @import("../../compiler/context.zig").CompilerContext;
const DiagnosticSink = @import("../../compiler/diagnostic_sink.zig").DiagnosticSink;
const Diagnostic = @import("../../diag.zig").Diagnostic;

const mm0_src =
    \\provable sort wff;
    \\term a: wff;
    \\term b: wff;
    \\axiom pa: $ a $;
    \\axiom pb: $ b $;
    \\theorem t: $ a $;
;
const proof_src =
    \\t
    \\---
    \\l1: $ a $ by offer!
;

/// The error of the compile with a tactic that offers each of `rules`, or
/// null. Allocated on `arena`.
fn failure(arena: std.mem.Allocator, rules: []const []const u8) !?Diagnostic {
    var offered = rules;
    var registry: tactic.Registry = .{ .allocator = arena };
    try registry.add(.{
        .marker = "offer?",
        .summary = "",
        .doc = "",
        .ctx = @ptrCast(&offered),
        .run = offer,
    });
    var sink = DiagnosticSink.init(mm0_src, proof_src);
    var compiler = CompilerContext.init(mm0_src, proof_src, .none, &sink);
    compiler.tactics = &registry;
    Pipeline.run(&compiler, arena, null) catch return compiler.getDiagnostic().?;
    return null;
}

fn offer(ctx: ?*anyopaque, site: *tactic.Site) anyerror!tactic.Outcome {
    const rules: *const []const []const u8 = @ptrCast(@alignCast(ctx.?));
    const fragments = try site.work.alloc(tactic.Fragment, rules.len);
    for (rules.*, fragments) |rule, *fragment| fragment.* = .{ .by = .{ .application = .{
        .rule_name = rule,
        .rule_span = .{ .start = 0, .end = 0 },
        .span = .{ .start = 0, .end = 0 },
    } } };
    return .{ .fragments = fragments };
}

test "a tactic call takes the first proof that checks" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    try std.testing.expect(try failure(arena.allocator(), &.{ "pb", "pa" }) == null);
}

test "a tactic call's only proof fails as if it were written on the line" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try failure(arena.allocator(), &.{"pb"})).?;
    try std.testing.expectEqual(error.ConclusionMismatch, diag.err);
    try std.testing.expectEqualStrings("pb", diag.rule_name.?);
    try std.testing.expectEqualStrings("$ a $", proof_src[diag.span.?.start..diag.span.?.end]);
}

test "a tactic call whose proofs all fail to check found none" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try failure(arena.allocator(), &.{ "pb", "pb" })).?;
    try std.testing.expectEqual(error.TacticFailed, diag.err);
}
