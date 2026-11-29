const std = @import("std");

const ExprModule = @import("../trusted/expressions.zig");
const Expr = ExprModule.Expr;
const SourceSpan = ExprModule.SourceSpan;
const MM0Parser = @import("parse_recovery.zig").MM0Parser;
const ExprId = @import("./expr.zig").ExprId;
const TheoremContext = @import("./expr.zig").TheoremContext;
const GlobalEnv = @import("./env.zig").GlobalEnv;
const RewriteRegistry = @import("./rewrite_registry.zig").RewriteRegistry;

pub fn containsHole(expr: *const Expr) bool {
    return switch (expr.*) {
        .hole => true,
        .variable => false,
        .term => |term| blk: {
            for (term.args) |arg| {
                if (containsHole(arg)) break :blk true;
            }
            break :blk false;
        },
    };
}

/// Whether `expr` holds a named unknown (`?a`).
pub fn containsNamedHole(expr: *const Expr) bool {
    return switch (expr.*) {
        .hole => |hole| hole.name != null,
        .variable => false,
        .term => |term| for (term.args) |arg| {
            if (containsNamedHole(arg)) break true;
        } else false,
    };
}

pub fn firstHoleSourceSpan(expr: *const Expr) ?SourceSpan {
    return switch (expr.*) {
        .hole => |hole| hole.token_span,
        .variable => null,
        .term => |term| blk: {
            for (term.args) |arg| {
                if (firstHoleSourceSpan(arg)) |span| break :blk span;
            }
            break :blk null;
        },
    };
}

pub fn sortNameById(env: *const GlobalEnv, sort_id: u7) ?[]const u8 {
    var it = env.sort_names.iterator();
    while (it.next()) |entry| {
        if (entry.value_ptr.* == sort_id) return entry.key_ptr.*;
    }
    return null;
}

pub fn parserSortName(parser: *const MM0Parser, sort: u7) []const u8 {
    var iter = parser.core.sort_names.iterator();
    while (iter.next()) |entry| {
        if (entry.value_ptr.* == sort) return entry.key_ptr.*;
    }
    return "?";
}

pub fn exprIdSortName(
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    expr_id: ExprId,
) ![]const u8 {
    return switch (theorem.interner.node(expr_id).*) {
        .app => |app| blk: {
            if (app.term_id >= env.terms.items.len) return error.UnknownTerm;
            break :blk env.terms.items[app.term_id].ret_sort_name;
        },
        .variable, .placeholder => theorem.currentLeafSortName(expr_id) orelse {
            return error.UnknownSort;
        },
    };
}

pub fn containsStructuralHole(
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    expr: *const Expr,
) !bool {
    return switch (expr.*) {
        .hole => |hole| blk: {
            const sort_name = sortNameById(env, hole.sort) orelse {
                break :blk false;
            };
            break :blk (try registry.resolveStructuralCombinerForSort(
                env,
                sort_name,
            )) != null;
        },
        .variable => false,
        .term => |term| blk: {
            for (term.args) |arg| {
                if (try containsStructuralHole(env, registry, arg)) {
                    break :blk true;
                }
            }
            break :blk false;
        },
    };
}

/// Intern a holey surface into `theorem`, with `mint(context, theorem,
/// sort_name, name)` in place of each hole (`name` is a named unknown's
/// token, null for an anonymous hole). Null when a hole's sort is unknown or
/// `mint` declines it. A node the surface shares is interned once: a hole
/// met twice is one mint, and a shared part costs one walk.
pub fn internHoley(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    expr: *const Expr,
    context: anytype,
    comptime mint: fn (@TypeOf(context), *TheoremContext, []const u8, ?[]const u8) anyerror!?ExprId,
) anyerror!?ExprId {
    return internHoleyKnown(theorem, env, expr, null, context, mint);
}

/// `internHoley`, with each node `known` holds interned as it holds it.
pub fn internHoleyKnown(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    expr: *const Expr,
    known: ?*const std.AutoHashMapUnmanaged(*const Expr, ExprId),
    context: anytype,
    comptime mint: fn (@TypeOf(context), *TheoremContext, []const u8, ?[]const u8) anyerror!?ExprId,
) anyerror!?ExprId {
    var interned: std.AutoHashMapUnmanaged(*const Expr, ExprId) = .empty;
    defer interned.deinit(theorem.allocator);
    return internHoleyIn(theorem, env, expr, known, context, mint, &interned);
}

fn internHoleyIn(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    expr: *const Expr,
    known: ?*const std.AutoHashMapUnmanaged(*const Expr, ExprId),
    context: anytype,
    comptime mint: fn (@TypeOf(context), *TheoremContext, []const u8, ?[]const u8) anyerror!?ExprId,
    interned: *std.AutoHashMapUnmanaged(*const Expr, ExprId),
) anyerror!?ExprId {
    if (known) |forms| if (forms.get(expr)) |id| return id;
    if (interned.get(expr)) |id| return id;
    const id = switch (expr.*) {
        .variable => try theorem.internParsedExpr(expr),
        .hole => |hole| blk: {
            const sort_name = sortNameById(env, hole.sort) orelse return null;
            break :blk (try mint(context, theorem, sort_name, hole.name)) orelse return null;
        },
        .term => |term| blk: {
            const args = try theorem.allocator.alloc(ExprId, term.args.len);
            defer theorem.allocator.free(args);
            for (term.args, 0..) |arg, idx| {
                args[idx] = (try internHoleyIn(theorem, env, arg, known, context, mint, interned)) orelse
                    return null;
            }
            break :blk try theorem.interner.internApp(term.id, args);
        },
    };
    try interned.put(theorem.allocator, expr, id);
    return id;
}

/// Intern a holey surface with each hole replaced by its sort's structural
/// unit. Null when a hole's sort has no structural combiner, or when a hole
/// is a named unknown: the unit is a guess, and a name keeps whatever it is
/// first filled with, so only a forced value may fill it.
pub fn lowerStructuralHolesToUnits(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    expr: *const Expr,
) !?ExprId {
    const Units = struct {
        env: *const GlobalEnv,
        registry: *RewriteRegistry,

        fn mint(self: @This(), t: *TheoremContext, sort_name: []const u8, name: ?[]const u8) anyerror!?ExprId {
            if (name != null) return null;
            const acui = try self.registry.resolveStructuralCombinerForSort(
                self.env,
                sort_name,
            ) orelse return null;
            return try t.interner.internApp(acui.unit_term_id, &.{});
        }
    };
    return internHoley(theorem, env, expr, Units{ .env = env, .registry = registry }, Units.mint);
}
