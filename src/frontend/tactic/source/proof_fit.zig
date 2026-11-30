//! Keeping a found proof only when the rest of its proof still checks with
//! it in place.
//!
//! A goal with holes is searched as its own line, and the proof found fills
//! the holes as that line needs. Another line may need them otherwise: one
//! that names the same unknown, or one that cites this line and so takes
//! its statement, holes and all. The search sees neither, so a proof it
//! finds can give a hole a value that breaks the other line. Checked here
//! in the whole proof, such a proof is dropped.

const std = @import("std");
const ProofScript = @import("../../proof_script.zig");
const Span = ProofScript.Span;
const ProofBlock = ProofScript.ProofBlock;
const Analyze = @import("../../compiler/pipeline/analyze.zig");
const DiagnosticSink = @import("../../compiler/diagnostic_sink.zig").DiagnosticSink;
const Diagnostic = @import("../../diag.zig").Diagnostic;
const SourceSuggestion = @import("../types.zig").SourceSuggestion;
const TacticRegistry = @import("../api.zig").Registry;

/// The suggestions of `items` that keep `block`, a block of `proof_src`,
/// checking: with one in place, no line fails that checks without it, or
/// that fails without it only for a named unknown the proof does not yet
/// determine (it may check once the unknown is). `tactics` is the table
/// the theory is read with. The result is allocated with `allocator`, as
/// the checks are.
pub fn keptInProof(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    block: ProofBlock,
    known_bodies: ?ProofScript.KnownBodies,
    tactics: *const TacticRegistry,
    items: []const SourceSuggestion,
) ![]const SourceSuggestion {
    if (items.len == 0) return items;
    // The text the block is checked in changes only inside the block, so
    // one walk to it serves every check.
    var point = Analyze.blockPoint(allocator, mm0_src, proof_src, block, known_bodies, tactics) catch |err| switch (err) {
        error.OutOfMemory => return err,
        // The search's own fixture took this walk; it cannot fail here.
        else => return items,
    };
    var failing: std.StringHashMapUnmanaged(void) = .empty;
    for (try failures(allocator, &point, mm0_src, proof_src, block)) |diag| {
        if (waits(diag)) continue;
        try failing.put(allocator, diag.line_label orelse "", {});
    }
    var kept: std.ArrayListUnmanaged(SourceSuggestion) = .empty;
    for (items) |item| {
        if (try breaks(allocator, &point, mm0_src, proof_src, item, &failing)) continue;
        try kept.append(allocator, item);
    }
    return kept.items;
}

/// Whether `item` in place makes a line fail that `failing` does not list.
fn breaks(
    allocator: std.mem.Allocator,
    point: *Analyze.BlockPoint,
    mm0_src: []const u8,
    proof_src: []const u8,
    item: SourceSuggestion,
    failing: *const std.StringHashMapUnmanaged(void),
) !bool {
    const text = try std.mem.concat(allocator, u8, &.{
        proof_src[0..item.replace_span.start],
        item.replacement,
        proof_src[item.replace_span.end..],
    });
    // The edit lies inside the block and leaves the text before it alone,
    // so its start is in the rewritten block too.
    const rewritten = (try ProofScript.blockTouching(allocator, text, item.replace_span.start)) orelse return true;
    for (try failures(allocator, point, mm0_src, text, rewritten)) |diag| {
        if (!failing.contains(diag.line_label orelse "")) return true;
    }
    return false;
}

/// The failures of `block` of `proof_src`, checked past them with search
/// placeholders admitted as the analysis admits them: each failed line's
/// diagnostic but the last, which the check holds as its own error.
fn failures(
    allocator: std.mem.Allocator,
    point: *Analyze.BlockPoint,
    mm0_src: []const u8,
    proof_src: []const u8,
    block: ProofBlock,
) ![]const Diagnostic {
    const sink = try allocator.create(DiagnosticSink);
    sink.* = DiagnosticSink.init(mm0_src, proof_src);
    var held: ?Diagnostic = null;
    point.checkAlone(allocator, mm0_src, proof_src, block, .{
        .placeholders = true,
        .past_failures = true,
        .diagnostics = sink,
    }) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => held = sink.last_diagnostic orelse Diagnostic{ .kind = .generic, .err = error.UnifyMismatch },
    };
    const reported = sink.primaryDiagnostics();
    const out = try allocator.alloc(Diagnostic, reported.len + @intFromBool(held != null));
    @memcpy(out[0..reported.len], reported);
    if (held) |diag| out[reported.len] = diag;
    return out;
}

/// Whether `diag`'s line does not fail for good but waits: on a line it
/// cites that is not finished (the marker's, say), or on a named unknown
/// the proof does not determine yet.
fn waits(diag: Diagnostic) bool {
    if (diag.err == error.CitesUnfinishedLine) return true;
    for (diag.notes[0..diag.note_count]) |note| {
        if (note.message == .names_not_determined) return true;
    }
    return false;
}
