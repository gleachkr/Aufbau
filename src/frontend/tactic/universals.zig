//! The universal metas of a forward pass: the placeholder leaves its derived
//! facts are general in. A rolled-back mint leaves a dead leaf in the
//! interner, which nothing refers to.

const std = @import("std");
const ExprModule = @import("../expr.zig");
const ExprId = ExprModule.ExprId;
const PlaceholderId = ExprModule.PlaceholderId;
const TheoremContext = ExprModule.TheoremContext;

pub const Universals = struct {
    allocator: std.mem.Allocator,
    metas: std.AutoArrayHashMapUnmanaged(PlaceholderId, void) = .empty,
    /// How many were ever minted, and how often some were taken back.
    created: usize = 0,
    rollbacks: usize = 0,

    pub fn init(allocator: std.mem.Allocator) Universals {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *Universals) void {
        self.metas.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn mint(self: *Universals, theorem: *TheoremContext, sort_name: []const u8) !ExprId {
        const expr = try theorem.addMetaPlaceholderResolved(sort_name);
        try self.metas.put(self.allocator, theorem.interner.node(expr).placeholder, {});
        self.created += 1;
        return expr;
    }

    pub fn contains(self: *const Universals, pid: PlaceholderId) bool {
        return self.metas.contains(pid);
    }

    pub fn mark(self: *const Universals) usize {
        return self.metas.count();
    }

    pub fn rollbackTo(self: *Universals, to: usize) void {
        if (to >= self.mark()) return;
        self.metas.shrinkRetainingCapacity(to);
        self.rollbacks += 1;
    }

    /// Whether `expr` mentions one.
    pub fn mentionedIn(self: *const Universals, theorem: *const TheoremContext, expr: ExprId) bool {
        ExprModule.work_ticks_walk +%= 1;
        return switch (theorem.interner.node(expr).*) {
            .variable => false,
            .placeholder => |pid| self.contains(pid),
            .app => |app| for (app.args) |arg| {
                if (self.mentionedIn(theorem, arg)) break true;
            } else false,
        };
    }

    /// Those `expr` mentions, each once, added to `out`.
    pub fn collect(
        self: *const Universals,
        theorem: *const TheoremContext,
        expr: ExprId,
        out: *std.ArrayListUnmanaged(PlaceholderId),
    ) !void {
        var visited: TheoremContext.DagMemo(void) = .{};
        defer visited.deinit(self.allocator);
        try self.collectIn(theorem, &visited, expr, out);
    }

    fn collectIn(
        self: *const Universals,
        theorem: *const TheoremContext,
        visited: *TheoremContext.DagMemo(void),
        expr: ExprId,
        out: *std.ArrayListUnmanaged(PlaceholderId),
    ) !void {
        switch (theorem.interner.node(expr).*) {
            .variable => {},
            .placeholder => |pid| if (self.contains(pid) and std.mem.indexOfScalar(PlaceholderId, out.items, pid) == null) {
                try out.append(self.allocator, pid);
            },
            .app => |app| {
                if (visited.get(expr) != null) return;
                for (app.args) |arg| try self.collectIn(theorem, visited, arg, out);
                try visited.put(self.allocator, expr, {});
            },
        }
    }
};
