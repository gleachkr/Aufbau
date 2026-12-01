//! The frame of a relation statement: what surrounds the relation term.
//! In `G ⇒ A = B` the relation term is `A = B` and the frame is `G ⇒ □`;
//! the frame's binders (`G`) are the statement's parameters. A relation
//! stated bare (`A ≐ B`) has the empty frame.

const std = @import("std");
const TemplateExpr = @import("./rules.zig").TemplateExpr;
const expr_mod = @import("./expr.zig");
const ExprId = expr_mod.ExprId;
const TheoremContext = expr_mod.TheoremContext;

pub const RelationFrame = struct {
    /// Binder `k` is the frame's `k`'th parameter, numbered by first
    /// occurrence; binder `hole` is where the relation term stands.
    template: TemplateExpr,
    params: usize,

    const hole = std.math.maxInt(usize);

    pub const empty: RelationFrame = .{
        .template = .{ .binder = hole },
        .params = 0,
    };

    pub fn isEmpty(self: RelationFrame) bool {
        return self.template == .binder;
    }

    pub fn eql(self: RelationFrame, other: RelationFrame) bool {
        return self.params == other.params and self.template.eql(other.template);
    }

    /// The heads of the applications the relation term stands beneath,
    /// innermost first.
    pub fn enclosingHeads(
        self: RelationFrame,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(u32),
    ) !void {
        _ = try headsAround(self.template, allocator, out);
    }

    fn headsAround(
        template: TemplateExpr,
        allocator: std.mem.Allocator,
        out: *std.ArrayListUnmanaged(u32),
    ) !bool {
        switch (template) {
            .binder => |idx| return idx == hole,
            .app => |app| {
                for (app.args) |arg| {
                    if (!try headsAround(arg, allocator, out)) continue;
                    try out.append(allocator, app.term_id);
                    return true;
                }
                return false;
            },
        }
    }

    pub const Read = struct {
        frame: RelationFrame,
        /// The relation term's two arguments.
        sides: [2]TemplateExpr,
    };

    /// The frame `template` puts around its one application of `rel`.
    /// Null when `rel` occurs more or less than once, or not with two
    /// arguments.
    pub fn read(
        allocator: std.mem.Allocator,
        template: TemplateExpr,
        rel: u32,
    ) !?Read {
        if (countHead(template, rel) != 1) return null;
        var reader: Reader = .{ .allocator = allocator, .rel = rel };
        const framed = try reader.copy(template);
        const sides = reader.sides orelse return null;
        return .{
            .frame = .{ .template = framed, .params = reader.binders.items.len },
            .sides = sides,
        };
    }

    const Reader = struct {
        allocator: std.mem.Allocator,
        rel: u32,
        /// Rule binders met so far; a binder's index is its parameter.
        binders: std.ArrayListUnmanaged(usize) = .empty,
        sides: ?[2]TemplateExpr = null,

        fn copy(self: *Reader, template: TemplateExpr) !TemplateExpr {
            switch (template) {
                .binder => |idx| {
                    for (self.binders.items, 0..) |seen, param| {
                        if (seen == idx) return .{ .binder = param };
                    }
                    try self.binders.append(self.allocator, idx);
                    return .{ .binder = self.binders.items.len - 1 };
                },
                .app => |app| {
                    if (app.term_id == self.rel) {
                        if (app.args.len == 2) {
                            self.sides = .{ app.args[0], app.args[1] };
                        }
                        return .{ .binder = hole };
                    }
                    const args = try self.allocator.alloc(TemplateExpr, app.args.len);
                    for (app.args, args) |arg, *out| out.* = try self.copy(arg);
                    return .{ .app = .{ .term_id = app.term_id, .args = args } };
                },
            }
        }
    };

    /// Read `template` as a statement in this frame: `params[k]` receives
    /// what stands at the `k`'th parameter, and the result is what stands
    /// in the hole. Null when `template` is not of the frame's shape.
    pub fn matchTemplate(
        self: RelationFrame,
        template: TemplateExpr,
        params: []?TemplateExpr,
    ) ?TemplateExpr {
        std.debug.assert(params.len == self.params);
        @memset(params, null);
        var body: ?TemplateExpr = null;
        if (!matchTemplateAt(self.template, template, params, &body)) return null;
        return body;
    }

    fn matchTemplateAt(
        frame: TemplateExpr,
        template: TemplateExpr,
        params: []?TemplateExpr,
        body: *?TemplateExpr,
    ) bool {
        switch (frame) {
            .binder => |idx| {
                if (idx == hole) {
                    body.* = template;
                    return true;
                }
                if (params[idx]) |seen| return seen.eql(template);
                params[idx] = template;
                return true;
            },
            .app => |frame_app| {
                const app = switch (template) {
                    .app => |app| app,
                    .binder => return false,
                };
                if (app.term_id != frame_app.term_id or
                    app.args.len != frame_app.args.len) return false;
                for (frame_app.args, app.args) |frame_arg, arg| {
                    if (!matchTemplateAt(frame_arg, arg, params, body)) return false;
                }
                return true;
            },
        }
    }

    /// Read the expression `expr` as a statement in this frame; as
    /// `matchTemplate`.
    pub fn matchExpr(
        self: RelationFrame,
        theorem: *const TheoremContext,
        expr: ExprId,
        params: []?ExprId,
    ) ?ExprId {
        std.debug.assert(params.len == self.params);
        @memset(params, null);
        var body: ?ExprId = null;
        if (!matchExprAt(self.template, theorem, expr, params, &body)) return null;
        return body;
    }

    fn matchExprAt(
        frame: TemplateExpr,
        theorem: *const TheoremContext,
        expr: ExprId,
        params: []?ExprId,
        body: *?ExprId,
    ) bool {
        switch (frame) {
            .binder => |idx| {
                if (idx == hole) {
                    body.* = expr;
                    return true;
                }
                if (params[idx]) |seen| return seen == expr;
                params[idx] = expr;
                return true;
            },
            .app => |frame_app| {
                const app = switch (theorem.interner.node(expr).*) {
                    .app => |app| app,
                    else => return false,
                };
                if (app.term_id != frame_app.term_id or
                    app.args.len != frame_app.args.len) return false;
                for (frame_app.args, app.args) |frame_arg, arg| {
                    if (!matchExprAt(frame_arg, theorem, arg, params, body)) return false;
                }
                return true;
            },
        }
    }

    /// The statement with `params` at the parameters and `body` in the
    /// hole.
    pub fn build(
        self: RelationFrame,
        allocator: std.mem.Allocator,
        theorem: *TheoremContext,
        params: []const ExprId,
        body: ExprId,
    ) !ExprId {
        std.debug.assert(params.len == self.params);
        return try buildAt(self.template, allocator, theorem, params, body);
    }

    fn buildAt(
        frame: TemplateExpr,
        allocator: std.mem.Allocator,
        theorem: *TheoremContext,
        params: []const ExprId,
        body: ExprId,
    ) !ExprId {
        switch (frame) {
            .binder => |idx| return if (idx == hole) body else params[idx],
            .app => |app| {
                const args = try allocator.alloc(ExprId, app.args.len);
                defer allocator.free(args);
                for (app.args, args) |arg, *out| {
                    out.* = try buildAt(arg, allocator, theorem, params, body);
                }
                return try theorem.interner.internApp(app.term_id, args);
            },
        }
    }
};

fn countHead(template: TemplateExpr, head: u32) usize {
    return switch (template) {
        .binder => 0,
        .app => |app| blk: {
            var count: usize = if (app.term_id == head) 1 else 0;
            for (app.args) |arg| count += countHead(arg, head);
            break :blk count;
        },
    };
}

test "a frame is read from a law and matched against another" {
    const allocator = std.testing.allocator;
    var arena_state = std.heap.ArenaAllocator.init(allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    // seq(G, eq(a, b)) with seq = 7, eq = 3, binders G = 0, a = 1, b = 2.
    const sides = [_]TemplateExpr{ .{ .binder = 1 }, .{ .binder = 2 } };
    const seq_args = [_]TemplateExpr{
        .{ .binder = 0 },
        .{ .app = .{ .term_id = 3, .args = &sides } },
    };
    const law: TemplateExpr = .{ .app = .{ .term_id = 7, .args = &seq_args } };
    const got = (try RelationFrame.read(arena, law, 3)).?;
    try std.testing.expectEqual(@as(usize, 1), got.frame.params);
    try std.testing.expect(!got.frame.isEmpty());
    try std.testing.expect(got.sides[0].eql(.{ .binder = 1 }));

    // seq(b, a): parameter `b`, body `a`.
    const other_args = [_]TemplateExpr{ .{ .binder = 2 }, .{ .binder = 1 } };
    const other: TemplateExpr = .{ .app = .{ .term_id = 7, .args = &other_args } };
    var params: [1]?TemplateExpr = undefined;
    const body = got.frame.matchTemplate(other, &params).?;
    try std.testing.expect(body.eql(.{ .binder = 1 }));
    try std.testing.expect(params[0].?.eql(.{ .binder = 2 }));

    // The bare relation has the empty frame.
    const bare: TemplateExpr = .{ .app = .{ .term_id = 3, .args = &sides } };
    const closed = (try RelationFrame.read(arena, bare, 3)).?;
    try std.testing.expect(closed.frame.eql(RelationFrame.empty));
    // Two occurrences give no frame.
    const twice_args = [_]TemplateExpr{ bare, bare };
    const twice: TemplateExpr = .{ .app = .{ .term_id = 7, .args = &twice_args } };
    try std.testing.expect((try RelationFrame.read(arena, twice, 3)) == null);
}
