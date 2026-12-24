//! Keeping a found proof only when the rest of its proof still checks with
//! it in place.
//!
//! A goal with holes is searched as its own line, and the proof found fills
//! the holes as that line needs. Another line may need them otherwise: one
//! that names the same unknown, or one that cites this line and so takes
//! its statement, holes and all. The search sees neither, so a proof it
//! finds can give a hole a value that breaks the other line. Checked here
//! in the whole proof, such a proof is dropped. A tactic whose search can
//! go on past a proof asks as it finds each (`land.Fitting`), so the next
//! one gets its turn.

const std = @import("std");
const ArenaAllocator = @import("../../arena_allocator.zig").ArenaAllocator;
const ProofScript = @import("../../proof_script.zig");
const Span = ProofScript.Span;
const ProofBlock = ProofScript.ProofBlock;
const Analyze = @import("../../compiler/pipeline/analyze.zig");
const DiagnosticSink = @import("../../compiler/diagnostic_sink.zig").DiagnosticSink;
const Diagnostic = @import("../../diag.zig").Diagnostic;
const SourceSuggestion = @import("../types.zig").SourceSuggestion;

/// Whether an edit keeps `block`, a block of `proof_src`, checking: with
/// it made, no line fails that checks without it, or that fails without it
/// only for a named unknown the proof does not yet determine (it may check
/// once the unknown is). `point` is the theory the block is checked in; the
/// text it is checked in changes only inside the block, so it serves every
/// check. A check frees its work to `allocator`; what the first check
/// learns of the block stays there.
pub const Fit = struct {
    allocator: std.mem.Allocator,
    point: Analyze.BlockPoint,
    mm0_src: []const u8,
    proof_src: []const u8,
    block: ProofBlock,
    /// The labels of the lines that fail as the block stands; read by the
    /// first check.
    failing: ?std.StringHashMapUnmanaged(void) = null,
    /// Where a parser reads the block from (`ProofScript.blockReadFrom`);
    /// found by the first check.
    read_from: ?usize = null,

    /// Whether the block still checks with `replacement` in place of
    /// `span`, a span inside it. A search asks this of each proof it finds,
    /// and the text may be that of a whole library: only the block is
    /// copied, and its check ends at the first failure that decides.
    pub fn keeps(self: *Fit, span: Span, replacement: []const u8) !bool {
        const allocator = self.allocator;
        if (self.failing == null) {
            var failing: std.StringHashMapUnmanaged(void) = .empty;
            for (try failures(allocator, self.point, self.mm0_src, self.proof_src, self.block, null)) |diag| {
                if (waits(diag)) continue;
                try failing.put(allocator, diag.line_label orelse "", {});
            }
            self.failing = failing;
        }
        var scratch_state = ArenaAllocator.init(allocator);
        defer scratch_state.deinit();
        const scratch = scratch_state.allocator();
        const read_from = self.read_from orelse try ProofScript.blockReadFrom(scratch, self.proof_src, self.block);
        self.read_from = read_from;
        const text = try std.mem.concat(scratch, u8, &.{
            self.proof_src[read_from..span.start],
            replacement,
            self.proof_src[span.end..self.block.body_end],
        });
        // The edit lies inside the block and leaves the text before it
        // alone, so its start is in the block.
        const rewritten = (try ProofScript.blockTouching(scratch, text, span.start - read_from)) orelse return false;
        for (try failures(scratch, self.point, self.mm0_src, text, rewritten, &self.failing.?)) |diag| {
            if (!self.failing.?.contains(diag.line_label orelse "")) return false;
        }
        return true;
    }
};

/// The suggestions of `items` that keep `fit`'s block checking. The
/// result is allocated with `fit.allocator`.
pub fn keptInProof(fit: *Fit, items: []const SourceSuggestion) ![]const SourceSuggestion {
    var kept: std.ArrayListUnmanaged(SourceSuggestion) = .empty;
    for (items) |item| {
        if (!try fit.keeps(item.replace_span, item.replacement)) continue;
        try kept.append(fit.allocator, item);
    }
    return kept.items;
}

/// The failures of `block` of `proof_src`, checked with search placeholders
/// admitted as the analysis admits them: each failed line's diagnostic but
/// the last, which the check holds as its own error. The check goes past
/// the failures of the lines `only_past` labels, or past all when null.
fn failures(
    allocator: std.mem.Allocator,
    point: Analyze.BlockPoint,
    mm0_src: []const u8,
    proof_src: []const u8,
    block: ProofBlock,
    only_past: ?*const std.StringHashMapUnmanaged(void),
) ![]const Diagnostic {
    const sink = try allocator.create(DiagnosticSink);
    sink.* = DiagnosticSink.init(mm0_src, proof_src);
    var held: ?Diagnostic = null;
    point.checkAlone(allocator, mm0_src, proof_src, block, .{
        .placeholders = true,
        .run_tactics = false,
        .past_failures = if (only_past) |labels| .{ .of_lines = labels } else .all,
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
