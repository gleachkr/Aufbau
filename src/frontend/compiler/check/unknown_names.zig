//! Names for new named unknowns: those a proof writes already, and ones that
//! differ from them.

const std = @import("std");
const ProofScript = @import("../../proof_script.zig");
const TextUtil = @import("../../text_util.zig");
const Parser = @FieldType(@import("../../parse_recovery.zig").MM0Parser, "core");

/// Names of unknowns, as written.
pub const Set = std.StringHashMapUnmanaged(void);

/// The unknown names `lines` write: every token of a statement or a binding
/// value, inline applications' included, that reads as a named unknown.
pub fn ofLines(
    allocator: std.mem.Allocator,
    parser: *const Parser,
    lines: []const ProofScript.ProofLine,
) !Set {
    var names: Set = .empty;
    errdefer names.deinit(allocator);
    if (parser.sort_unknown_prefixes.count() == 0) return names;
    for (lines) |line| {
        try addFrom(allocator, parser, &names, line.assertion.text);
        try addFromApplication(allocator, parser, &names, line.application);
    }
    return names;
}

fn addFromApplication(
    allocator: std.mem.Allocator,
    parser: *const Parser,
    names: *Set,
    application: ProofScript.RuleApplication,
) !void {
    for (application.arg_bindings) |binding| {
        try addFrom(allocator, parser, names, binding.formula.text);
    }
    for (application.refs) |ref| switch (ref) {
        .application => |child| try addFromApplication(allocator, parser, names, child),
        .hyp, .line => {},
    };
}

fn addFrom(allocator: std.mem.Allocator, parser: *const Parser, names: *Set, math: []const u8) !void {
    var tokens: TextUtil.MathTokenCursor = .{
        .src = math,
        .left_delims = parser.left_delims,
        .right_delims = parser.right_delims,
    };
    while (tokens.next()) |token| {
        if (parser.unknownPrefixOf(token.text) != null) try names.put(allocator, token.text, {});
    }
}

/// `prefix` and `base` with the first number, from `first` on, that makes a
/// name neither in `used` nor in `minted`; 0 is written as no number. Null
/// when the token would not read as an unknown with `prefix`.
pub fn fresh(
    allocator: std.mem.Allocator,
    parser: *const Parser,
    prefix: []const u8,
    base: []const u8,
    first: usize,
    used: Set,
    minted: []const []const u8,
) !?[]const u8 {
    for (base) |c| {
        if (parser.left_delims[c] or parser.right_delims[c]) return null;
    }
    var number = first;
    while (true) : (number += 1) {
        const name = if (number == 0)
            try std.mem.concat(allocator, u8, &.{ prefix, base })
        else
            try std.fmt.allocPrint(allocator, "{s}{s}{d}", .{ prefix, base, number });
        const read = parser.unknownPrefixOf(name) orelse return null;
        if (!std.mem.eql(u8, read, prefix) or parser.hole_tokens.contains(name)) return null;
        if (!used.contains(name) and !contains(minted, name)) return name;
    }
}

fn contains(names: []const []const u8, name: []const u8) bool {
    for (names) |other| {
        if (std.mem.eql(u8, other, name)) return true;
    }
    return false;
}
