const builtin = @import("builtin");
const std = @import("std");
const ArenaAllocator = @import("./arena_allocator.zig").ArenaAllocator;
const GlobalEnv = @import("./env.zig").GlobalEnv;
const ExprId = @import("./expr.zig").ExprId;
const TheoremContext = @import("./expr.zig").TheoremContext;
const Expr = @import("./parsed_expr.zig").Expr;
const MM0Parser = @import("./parse_recovery.zig").MM0Parser;
const BindingMode = @import("./def_ops.zig").BindingMode;
const BindingSeed = @import("./def_ops.zig").BindingSeed;
const BoundValue = @import("./def_ops/types.zig").BoundValue;
const SymbolicExpr = @import("./def_ops/types.zig").SymbolicExpr;
const pretty_print = @import("./pretty_print.zig");
const interner_view = @import("./interner_view.zig");
const text_util = @import("./text_util.zig");

pub fn printViewBindings(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    view_arg_names: []const ?[]const u8,
    label: []const u8,
    bindings: []const ?ExprId,
    seeds: ?[]const BindingSeed,
) anyerror!void {
    debugPrint("[debug:views] {s}\n", .{label});
    for (bindings, 0..) |binding, idx| {
        const name = binderLabel(view_arg_names, idx);
        if (binding) |expr_id| {
            const text = try formatExpr(allocator, theorem, env, expr_id);
            defer allocator.free(text);
            debugPrint(
                "[debug:views]   {s}#{d} = {s}\n",
                .{ name, idx, text },
            );
        } else {
            debugPrint(
                "[debug:views]   {s}#{d} = <null>\n",
                .{ name, idx },
            );
        }
        if (seeds) |all_seeds| {
            if (idx < all_seeds.len) {
                const seed_text = try formatBindingSeed(
                    allocator,
                    theorem,
                    env,
                    view_arg_names,
                    all_seeds,
                    all_seeds[idx],
                );
                defer allocator.free(seed_text);
                debugPrint(
                    "[debug:views]     seed: {s}\n",
                    .{seed_text},
                );
            }
        }
    }
}

pub fn printRecoverState(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    view_arg_names: []const ?[]const u8,
    target_idx: usize,
    source_idx: usize,
    pattern_idx: usize,
    hole_idx: usize,
    bindings: []const ?ExprId,
    seeds: ?[]const BindingSeed,
) anyerror!void {
    debugPrint(
        "[debug:views] recover {s}#{d} from {s}#{d} via {s}#{d} hole {s}#{d}\n",
        .{
            binderLabel(view_arg_names, target_idx),
            target_idx,
            binderLabel(view_arg_names, source_idx),
            source_idx,
            binderLabel(view_arg_names, pattern_idx),
            pattern_idx,
            binderLabel(view_arg_names, hole_idx),
            hole_idx,
        },
    );
    try printSingleBinding(
        allocator,
        theorem,
        env,
        view_arg_names,
        "target",
        target_idx,
        bindings,
        seeds,
    );
    try printSingleBinding(
        allocator,
        theorem,
        env,
        view_arg_names,
        "source",
        source_idx,
        bindings,
        seeds,
    );
    try printSingleBinding(
        allocator,
        theorem,
        env,
        view_arg_names,
        "pattern",
        pattern_idx,
        bindings,
        seeds,
    );
    try printSingleBinding(
        allocator,
        theorem,
        env,
        view_arg_names,
        "hole",
        hole_idx,
        bindings,
        seeds,
    );
}

pub fn printMessage(comptime fmt: []const u8, args: anytype) void {
    debugPrint("[debug:views] " ++ fmt ++ "\n", args);
}

/// `expr_id` in internal coordinates (`v0`, `.d1`, `.p2`), for debug output
/// and as the fallback of `formatExprNamed`. Cut with `…` past the
/// default `pretty_print.Limit`, like any display render.
pub fn formatExpr(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    expr_id: ExprId,
) ![]u8 {
    const max_len = pretty_print.Limit.default_max_len;
    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(allocator);
    try appendExpr(&out, allocator, theorem, env, expr_id, max_len);
    if (out.items.len > max_len) {
        out.shrinkRetainingCapacity(text_util.truncateUtf8(out.items, max_len).len);
        try out.appendSlice(allocator, "…");
    }
    return try out.toOwnedSlice(allocator);
}

/// Maps theorem-local variable nodes to their user-facing source names for
/// diagnostics, and carries the notation provider used to render them. Built by
/// inverting the checker's `NameExprMap` through the theorem's `parser_vars`
/// (see `interner_view.invertNameMap`). Variables without a recorded name
/// (anonymous dummies, search placeholders) fall back to internal coordinates.
pub const DiagNames = struct {
    map: std.AutoHashMapUnmanaged(u64, []const u8) = .empty,
    parser: *const MM0Parser,

    pub fn build(
        allocator: std.mem.Allocator,
        theorem: *const TheoremContext,
        parser: *const MM0Parser,
        name_exprs: *const std.StringHashMap(*const Expr),
    ) !DiagNames {
        var self = DiagNames{ .parser = parser };
        errdefer self.deinit(allocator);
        try interner_view.invertNameMap(
            allocator,
            theorem,
            name_exprs,
            &self.map,
        );
        return self;
    }

    pub fn deinit(self: *DiagNames, allocator: std.mem.Allocator) void {
        self.map.deinit(allocator);
    }
};

/// `DiagNames` for a diagnostic renderer, when they can be had: present
/// only when both a notation provider and a binder map are in scope.
/// Absent — including when the build itself fails — the renderers fall back
/// to the internal prefix/coordinate form, which every one of them accepts.
/// A diagnostic is never lost because its pretty names could not be built.
pub const OptionalDiagNames = struct {
    names: ?DiagNames = null,

    pub fn build(
        allocator: std.mem.Allocator,
        theorem: *const TheoremContext,
        parser: ?*const MM0Parser,
        name_exprs: ?*const std.StringHashMap(*const Expr),
    ) OptionalDiagNames {
        const actual_parser = parser orelse return .{};
        const vars = name_exprs orelse return .{};
        return .{
            .names = DiagNames.build(
                allocator,
                theorem,
                actual_parser,
                vars,
            ) catch null,
        };
    }

    pub fn deinit(
        self: *OptionalDiagNames,
        allocator: std.mem.Allocator,
    ) void {
        if (self.names) |*built| built.deinit(allocator);
    }

    /// The `?*const DiagNames` the renderers take. Points into this value,
    /// so it must not outlive it or survive a copy.
    pub fn ptr(self: *const OptionalDiagNames) ?*const DiagNames {
        return if (self.names) |*built| built else null;
    }
};

/// Render `expr_id` for a user-facing diagnostic using the declared notation
/// (the provider carried by `names`) and real binder names. Falls back to the
/// internal prefix/coordinate form (`formatExpr`) if the notation render cannot
/// complete. Caller owns the returned slice.
pub fn formatExprNamed(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    names: *const DiagNames,
    expr_id: ExprId,
) ![]const u8 {
    if (try renderNamed(allocator, theorem, env, names, expr_id, .truncate)) |text| {
        return text;
    }
    return try formatExpr(allocator, theorem, env, expr_id);
}

/// `formatExprNamed` for text that must be whole (it is spliced into the
/// source): null when the render passes the default `pretty_print.Limit`.
pub fn formatExprNamedWhole(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    names: *const DiagNames,
    expr_id: ExprId,
) !?[]const u8 {
    return try renderNamed(allocator, theorem, env, names, expr_id, .fail);
}

fn renderNamed(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    names: *const DiagNames,
    expr_id: ExprId,
    overflow: @FieldType(pretty_print.Limit, "overflow"),
) !?[]const u8 {
    var coord_buf: [24]u8 = undefined;
    const view: interner_view.View = .{
        .names = .{ .vars = &names.map, .coord_buf = &coord_buf },
        .theorem = theorem,
        .env = env,
    };
    return try pretty_print.render(allocator, names.parser, view, expr_id, .{ .overflow = overflow });
}

/// Render `expr_id` as math text a proof can contain: notation-aware, with
/// every variable under its source name. Null when some variable or
/// placeholder has no source name (an anonymous dummy, a search
/// placeholder), since no text would parse back to it. Past the printer's
/// limits it is null too, or cut there, as `overflow` says.
pub fn formatExprSource(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    names: *const DiagNames,
    expr_id: ExprId,
    overflow: pretty_print.Limit.Overflow,
) !?[]const u8 {
    const view: interner_view.View = .{
        .names = .{ .vars = &names.map },
        .theorem = theorem,
        .env = env,
    };
    return try pretty_print.render(allocator, names.parser, view, expr_id, .{ .overflow = overflow });
}

pub fn formatBindingSeed(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    view_arg_names: []const ?[]const u8,
    all_seeds: []const BindingSeed,
    seed: BindingSeed,
) ![]u8 {
    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(allocator);
    var seen = std.ArrayListUnmanaged(usize).empty;
    defer seen.deinit(allocator);
    try appendSeed(
        &out,
        allocator,
        theorem,
        env,
        view_arg_names,
        all_seeds,
        seed,
        &seen,
    );
    return try out.toOwnedSlice(allocator);
}

fn printSingleBinding(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    view_arg_names: []const ?[]const u8,
    role: []const u8,
    idx: usize,
    bindings: []const ?ExprId,
    seeds: ?[]const BindingSeed,
) anyerror!void {
    const name = binderLabel(view_arg_names, idx);
    if (idx < bindings.len) {
        if (bindings[idx]) |expr_id| {
            const text = try formatExpr(allocator, theorem, env, expr_id);
            defer allocator.free(text);
            debugPrint(
                "[debug:views]   {s} {s}#{d} = {s}\n",
                .{ role, name, idx, text },
            );
        } else {
            debugPrint(
                "[debug:views]   {s} {s}#{d} = <null>\n",
                .{ role, name, idx },
            );
        }
    } else {
        debugPrint(
            "[debug:views]   {s} {s}#{d} = <null>\n",
            .{ role, name, idx },
        );
    }
    if (seeds) |all_seeds| {
        if (idx < all_seeds.len) {
            const seed_text = try formatBindingSeed(
                allocator,
                theorem,
                env,
                view_arg_names,
                all_seeds,
                all_seeds[idx],
            );
            defer allocator.free(seed_text);
            debugPrint(
                "[debug:views]     {s} seed: {s}\n",
                .{ role, seed_text },
            );
        }
    }
}

fn debugPrint(comptime fmt: []const u8, args: anytype) void {
    if (comptime builtin.target.os.tag == .freestanding) return;
    std.debug.print(fmt, args);
}

fn appendExpr(
    out: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    expr_id: ExprId,
    max_len: usize,
) anyerror!void {
    // Past `max_len` the caller cuts the text, so stop adding to it.
    if (out.items.len > max_len) return;
    switch (theorem.interner.node(expr_id).*) {
        .variable => |var_id| switch (var_id) {
            .theorem_var => |idx| {
                try out.print(allocator, "v{d}", .{idx});
            },
            .dummy_var => |idx| {
                try out.print(allocator, ".d{d}", .{idx});
            },
        },
        .placeholder => |idx| {
            try out.print(allocator, ".p{d}", .{idx});
        },
        .app => |app| {
            const term_name = if (app.term_id < env.terms.items.len)
                env.terms.items[app.term_id].name
            else
                "<term>";
            try out.print(allocator, "{s}", .{term_name});
            if (app.args.len == 0) return;
            try out.append(allocator, '(');
            for (app.args, 0..) |arg, idx| {
                if (idx != 0) try out.appendSlice(allocator, ", ");
                try appendExpr(out, allocator, theorem, env, arg, max_len);
            }
            try out.append(allocator, ')');
        },
    }
}

fn appendSeed(
    out: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    view_arg_names: []const ?[]const u8,
    all_seeds: []const BindingSeed,
    seed: BindingSeed,
    seen: *std.ArrayListUnmanaged(usize),
) anyerror!void {
    switch (seed) {
        .none => try out.appendSlice(allocator, "none"),
        .exact => |expr_id| {
            try out.appendSlice(allocator, "exact(");
            try appendExpr(out, allocator, theorem, env, expr_id, pretty_print.Limit.default_max_len);
            try out.append(allocator, ')');
        },
        .semantic => |semantic| {
            try out.print(
                allocator,
                "semantic({s}, ",
                .{bindingModeName(semantic.mode)},
            );
            try appendExpr(out, allocator, theorem, env, semantic.expr_id, pretty_print.Limit.default_max_len);
            try out.append(allocator, ')');
        },
        .bound => |bound| try appendBoundValue(
            out,
            allocator,
            theorem,
            env,
            view_arg_names,
            all_seeds,
            bound,
            seen,
        ),
    }
}

fn appendBoundValue(
    out: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    view_arg_names: []const ?[]const u8,
    all_seeds: []const BindingSeed,
    bound: BoundValue,
    seen: *std.ArrayListUnmanaged(usize),
) anyerror!void {
    switch (bound) {
        .concrete => |concrete| {
            try out.print(
                allocator,
                "bound.concrete({s}, raw=",
                .{bindingModeName(concrete.mode)},
            );
            try appendExpr(
                out,
                allocator,
                theorem,
                env,
                concrete.raw,
                pretty_print.Limit.default_max_len,
            );
            try out.append(allocator, ')');
        },
        .symbolic => |symbolic| {
            try out.print(
                allocator,
                "bound.symbolic({s}, ",
                .{bindingModeName(symbolic.mode)},
            );
            try appendSymbolic(
                out,
                allocator,
                theorem,
                env,
                view_arg_names,
                all_seeds,
                symbolic.expr,
                seen,
            );
            try out.append(allocator, ')');
        },
    }
}

fn appendSymbolic(
    out: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    view_arg_names: []const ?[]const u8,
    all_seeds: []const BindingSeed,
    symbolic: *const SymbolicExpr,
    seen: *std.ArrayListUnmanaged(usize),
) anyerror!void {
    switch (symbolic.*) {
        .binder => |idx| {
            const name = binderLabel(view_arg_names, idx);
            try out.print(
                allocator,
                "binder({s}#{d}",
                .{ name, idx },
            );
            if (!containsIndex(seen.items, idx) and idx < all_seeds.len) {
                try seen.append(allocator, idx);
                defer _ = seen.pop();
                try out.appendSlice(allocator, " => ");
                try appendSeed(
                    out,
                    allocator,
                    theorem,
                    env,
                    view_arg_names,
                    all_seeds,
                    all_seeds[idx],
                    seen,
                );
            }
            try out.append(allocator, ')');
        },
        .fixed => |expr_id| {
            try out.appendSlice(allocator, "fixed(");
            try appendExpr(out, allocator, theorem, env, expr_id, pretty_print.Limit.default_max_len);
            try out.append(allocator, ')');
        },
        .dummy => |slot| {
            try out.print(allocator, "dummy({d})", .{slot});
        },
        .app => |app| {
            const term_name = if (app.term_id < env.terms.items.len)
                env.terms.items[app.term_id].name
            else
                "<term>";
            try out.print(allocator, "{s}(", .{term_name});
            for (app.args, 0..) |arg, idx| {
                if (idx != 0) try out.appendSlice(allocator, ", ");
                try appendSymbolic(
                    out,
                    allocator,
                    theorem,
                    env,
                    view_arg_names,
                    all_seeds,
                    arg,
                    seen,
                );
            }
            try out.append(allocator, ')');
        },
    }
}

pub fn binderLabel(view_arg_names: []const ?[]const u8, idx: usize) []const u8 {
    if (idx < view_arg_names.len) {
        if (view_arg_names[idx]) |name| return name;
    }
    return "_";
}

fn bindingModeName(mode: BindingMode) []const u8 {
    return switch (mode) {
        .exact => "exact",
        .transparent => "transparent",
        .normalized => "normalized",
    };
}

fn containsIndex(items: []const usize, needle: usize) bool {
    for (items) |item| {
        if (item == needle) return true;
    }
    return false;
}

test "formatExprSource prints source names and refuses an unnamed variable" {
    const src =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\term imp (a b: wff): wff;
        \\infixr imp: $->$ prec 25;
        \\term and (a b: wff): wff;
        \\infixl and: $/\$ prec 30;
        \\theorem thm (a b: wff): $ a $;
    ;
    var arena_state = ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();

    var parser = MM0Parser.init(src, arena);
    var env = GlobalEnv.init(arena);
    var theorem = TheoremContext.init(arena);
    defer theorem.deinit();
    var name_exprs = std.StringHashMap(*const Expr).init(arena);
    while (try parser.next()) |stmt| {
        try env.addStmt(stmt);
        switch (stmt) {
            .assertion => |assertion| {
                try theorem.seedAssertion(assertion);
                for (assertion.arg_names, assertion.arg_exprs) |name, expr| {
                    try name_exprs.put(name.?, expr);
                }
            },
            else => {},
        }
    }
    var names = try DiagNames.build(arena, &theorem, &parser, &name_exprs);
    defer names.deinit(arena);

    const named = try theorem.internParsedExpr(
        try parser.parseFormulaText("(a -> b) /\\ a", &name_exprs),
    );
    const text = try formatExprSource(arena, &theorem, &env, &names, named, .fail);
    try std.testing.expectEqualStrings("(a -> b) /\\ a", text.?);

    const dummy = try theorem.addDummyVarResolved("wff", 0);
    const with_dummy = try theorem.interner.internApp(
        env.term_names.get("imp").?,
        &.{ theorem.theorem_vars.items[0], dummy },
    );
    try std.testing.expect(
        (try formatExprSource(arena, &theorem, &env, &names, with_dummy, .fail)) == null,
    );
    const placeholder = try theorem.interner.internPlaceholder(0);
    try std.testing.expect(
        (try formatExprSource(arena, &theorem, &env, &names, placeholder, .fail)) == null,
    );
}
