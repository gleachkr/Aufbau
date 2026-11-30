//! The tactic boundary: what a tactic is, and the table of those a host
//! offers.
//!
//! A tactic is a marker `name?` in a proof that a host (the editor,
//! `abc search`) replaces by the proof text the tactic finds. A compile
//! never runs one. The parser accepts any `IDENT?` as a marker
//! (`proof_script.isSearchPlaceholderRuleName`); which names mean something
//! is decided here, at run time.
//!
//! A `Provider` is a module that registers any number of tactics. The
//! providers compiled in are listed in `providers.zig`; a host may also
//! build a `Registry` from providers of its own.

const std = @import("std");
const SourceSuggestions = @import("./types.zig").SourceSuggestions;

/// The call a tactic runs in: the marker, its goal, and the theory and
/// proof around it (`source.zig`).
pub const Site = @import("./source.zig").Site;

/// One `name: INTEGER` parameter a tactic accepts on its marker.
pub const ParamSpec = struct {
    name: []const u8,
    /// Inclusive bounds on the value.
    min: u64,
    max: u64,
};

pub const Tactic = struct {
    /// As written in a proof, with its `?`: `auto?`.
    marker: []const u8,
    /// One line for a completion list.
    summary: []const u8,
    /// Markdown shown with the completion.
    doc: []const u8,
    params: []const ParamSpec = &.{},
    /// Handed back to `run`; a provider's own state.
    ctx: ?*anyopaque = null,
    /// Search at `site`. The result is allocated on `site.work`.
    run: *const fn (ctx: ?*anyopaque, site: *Site) anyerror!SourceSuggestions,

    pub fn param(self: *const Tactic, name: []const u8) ?ParamSpec {
        for (self.params) |spec| {
            if (std.mem.eql(u8, spec.name, name)) return spec;
        }
        return null;
    }
};

pub const RegisterError = std.mem.Allocator.Error || error{DuplicateTactic};

pub const Provider = struct {
    name: []const u8,
    /// Handed to `register`, which gives it to its tactics as their `ctx`:
    /// how a host configures a provider.
    ctx: ?*anyopaque = null,
    register: *const fn (registry: *Registry, ctx: ?*anyopaque) RegisterError!void,
};

/// The tactics a host offers, in the order they were registered. The
/// descriptors' strings belong to their providers and outlive the registry.
pub const Registry = struct {
    allocator: std.mem.Allocator,
    tactics: std.ArrayListUnmanaged(Tactic) = .empty,

    pub fn init(
        allocator: std.mem.Allocator,
        providers: []const Provider,
    ) RegisterError!Registry {
        var self: Registry = .{ .allocator = allocator };
        errdefer self.deinit();
        for (providers) |provider| try provider.register(&self, provider.ctx);
        return self;
    }

    /// The tactics of the providers compiled in.
    pub fn initBuiltin(allocator: std.mem.Allocator) RegisterError!Registry {
        return init(allocator, &@import("./providers.zig").all);
    }

    pub fn deinit(self: *Registry) void {
        self.tactics.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn add(self: *Registry, tactic: Tactic) RegisterError!void {
        std.debug.assert(std.mem.endsWith(u8, tactic.marker, "?"));
        if (self.find(tactic.marker) != null) return error.DuplicateTactic;
        try self.tactics.append(self.allocator, tactic);
    }

    /// The tactic written `marker` (`auto?`), if one is registered.
    pub fn find(self: *const Registry, marker: []const u8) ?*const Tactic {
        for (self.tactics.items) |*tactic| {
            if (std.mem.eql(u8, tactic.marker, marker)) return tactic;
        }
        return null;
    }
};

test "a registry rejects a second tactic of one name" {
    var registry = try Registry.initBuiltin(std.testing.allocator);
    defer registry.deinit();
    const auto = registry.find("auto?") orelse return error.TestExpectedTactic;
    try std.testing.expectError(error.DuplicateTactic, registry.add(auto.*));
    try std.testing.expect(registry.find("auto") == null);
}
