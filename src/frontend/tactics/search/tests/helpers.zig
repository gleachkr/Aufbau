//! What the search provider's tests share: calls through its tuned entry,
//! which sets the search's options directly.

const std = @import("std");
const shared = @import("../../../tactic/tests/helpers.zig");
const types = shared.types;

pub const search_tactic = @import("../../search.zig");
pub const miss = search_tactic.miss;

/// Runs the search at the first `needle` in `proof_src` (usually the
/// search token itself, such as `"auto?"`).
pub fn suggestionsAtNeedle(
    arena: *std.heap.ArenaAllocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    needle: []const u8,
    options: search_tactic.TunedOptions,
) !types.SourceSuggestions {
    const offset = std.mem.indexOf(u8, proof_src, needle) orelse
        return error.MissingNeedle;
    var suggestions = try search_tactic.suggestionsTuned(
        arena.allocator(),
        mm0_src,
        proof_src,
        offset,
        options,
    );
    try shared.expectTrimmed(&suggestions);
    return suggestions;
}

/// Fails unless the search at `needle` offers exactly `expected`, in order,
/// printing what was offered instead.
pub fn expectOffers(
    mm0_src: []const u8,
    proof_src: []const u8,
    needle: []const u8,
    options: search_tactic.TunedOptions,
    expected: []const []const u8,
) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var suggestions = try suggestionsAtNeedle(&arena, mm0_src, proof_src, needle, options);
    defer suggestions.deinit();
    const same = expected.len == suggestions.items.len and for (expected, suggestions.items) |wanted, item| {
        if (!std.mem.eql(u8, wanted, item.replacement)) break false;
    } else true;
    if (same) return;
    for (expected) |wanted| std.debug.print("  expected: {s}\n", .{wanted});
    for (suggestions.items) |item| std.debug.print("  offered: {s}\n", .{item.replacement});
    return error.UnexpectedSuggestions;
}
