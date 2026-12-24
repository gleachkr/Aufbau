//! The providers compiled into this build (`-Dproviders`), in the order
//! their tactics are offered. This is the only place the framework
//! (`tactic/`) meets a provider: a provider left out of the build is never
//! imported.

const std = @import("std");
const tactic = @import("./tactic/api.zig");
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

/// The tactics of a theory's own scripts, `lua.provider(&scripts)`. Not in
/// `all`: which tactics it has depends on the theory. Only for a build that
/// `has("lua")`.
pub const lua = @import("./tactics/lua.zig");

/// The providers whose tactics every theory has.
pub const all = (if (has("search")) [_]tactic.Provider{search.provider(null)} else [_]tactic.Provider{}) ++
    (if (has("conversion")) [_]tactic.Provider{conversion.provider} else [_]tactic.Provider{});

/// For a test of the provider `name`: skips it in a build without it.
pub fn require(comptime name: []const u8) error{SkipZigTest}!void {
    if (comptime !has(name)) return error.SkipZigTest;
}
