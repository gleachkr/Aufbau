//! The providers compiled into this build (`-Dproviders`), in the order
//! their tactics are offered. This is the only place the framework
//! (`tactic/`) meets a provider: a provider left out of the build is never
//! imported.

const std = @import("std");
const tactic = @import("./tactic/api.zig");
const imports = @import("./imports.zig");
const Span = imports.Span;
pub const Script = imports.Script;
const selected: []const []const u8 = @import("build_options").providers;

/// Whether the provider `name` is compiled in.
pub fn has(comptime name: []const u8) bool {
    for (selected) |each| {
        if (std.mem.eql(u8, each, name)) return true;
    }
    return false;
}

/// `exact?`, `auto?` and `@auto`. Only for a build that `has("search")`.
pub const search = @import("./tactics/search.zig");
/// `conversion?`, `@conversion` and `@compute`. Only for a build that
/// `has("conversion")`.
pub const conversion = @import("./tactics/conversion.zig");

/// The tactics a theory's own scripts define. Not in `all`: they depend on
/// the theory (`ofTheory`). Only for a build that `has("lua")`.
pub const lua = @import("./tactics/lua.zig");

/// The providers whose tactics every theory has.
pub const all = (if (has("search")) [_]tactic.Provider{search.provider(null)} else [_]tactic.Provider{}) ++
    (if (has("conversion")) [_]tactic.Provider{conversion.provider} else [_]tactic.Provider{});

/// The tactics of one theory: `all`'s and those its scripts define.
pub const OfTheory = struct {
    registry: tactic.Registry,
    /// What is wrong with the scripts, when they do not load. `registry`
    /// then has none of their tactics.
    problem: ?Problem = null,
};

/// An error in a theory's scripts.
pub const Problem = struct {
    /// Which of them.
    script: usize,
    /// From 1; null when it is at no line.
    line: ?usize,
    message: []const u8,

    /// The line the error is at in `source`, the script's text, without its
    /// indentation; the first when it is at none.
    pub fn lineSpan(self: Problem, source: []const u8) Span {
        var lines = std.mem.splitScalar(u8, source, '\n');
        for (1..self.line orelse 1) |_| _ = lines.next();
        const start = lines.index orelse source.len;
        const line = std.mem.trimEnd(u8, lines.next() orelse "", " \t\r");
        const indent = line.len - std.mem.trimStart(u8, line, " \t").len;
        return .{ .start = start + indent, .end = start + line.len };
    }

    /// `nat.lua:3: ..`
    pub fn text(self: Problem, arena: std.mem.Allocator, scripts: []const Script) ![]const u8 {
        const label = scripts[self.script].label;
        const line = self.line orelse
            return std.fmt.allocPrint(arena, "{s}: {s}", .{ label, self.message });
        return std.fmt.allocPrint(arena, "{s}:{d}: {s}", .{ label, line, self.message });
    }
};

/// Load `scripts`, a theory's and those of the theories it imports, in the
/// order of the join. A build without Lua ignores them, so that such a
/// theory compiles there until a proof calls one of their tactics.
/// Allocated on `arena`.
pub fn ofTheory(arena: std.mem.Allocator, scripts: []const Script) !*OfTheory {
    const self = try arena.create(OfTheory);
    self.* = .{ .registry = try .initBuiltin(arena) };
    if (!has("lua") or scripts.len == 0) return self;
    const loaded = try lua.Scripts.load(arena, scripts, &self.registry);
    var hash = std.hash.Wyhash.init(0);
    for (scripts) |script| for ([_][]const u8{ script.label, script.text }) |part| {
        hash.update(std.mem.asBytes(&@as(u64, part.len)));
        hash.update(part);
    };
    // 0 stands for no scripts.
    self.registry.scripts = @max(hash.final(), 1);
    switch (loaded) {
        .scripts => |found| {
            const kept = try arena.create(lua.Scripts);
            kept.* = found;
            try lua.provider(kept).register(&self.registry, kept);
        },
        .broken => |problem| {
            self.problem = problem;
            self.registry.broken_scripts = try problem.text(arena, scripts);
        },
    }
    return self;
}

/// For a test of the provider `name`: skips it in a build without it.
pub fn require(comptime name: []const u8) error{SkipZigTest}!void {
    if (comptime !has(name)) return error.SkipZigTest;
}
