const std = @import("std");
const ArenaAllocator = @import("../../arena_allocator.zig").ArenaAllocator;
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RuleDecl = @import("../../env.zig").RuleDecl;
const TermDecl = @import("../../env.zig").TermDecl;
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
const ArgInfo = @import("../../parse_recovery.zig").ArgInfo;
const AssertionKind = @import("../../parse_recovery.zig").AssertionKind;
const RewriteRegistry = @import("../../rewrite_registry.zig").RewriteRegistry;
const StructuralCombiner =
    @import("../../rewrite_registry.zig").StructuralCombiner;

/// Mints the leaf for an open binder: an anonymous hole, or a line hole.
pub const HoleKind = enum { meta, line };

fn mintHole(theorem: *TheoremContext, sort_name: []const u8, kind: HoleKind) !ExprId {
    return switch (kind) {
        .meta => theorem.addMetaPlaceholderResolved(sort_name),
        .line => theorem.addLineHolePlaceholder(sort_name),
    };
}

pub const MissingBinderContext = struct {
    holes: HoleKind = .meta,
    /// Optional per-rule-binder cache.  When present, repeated occurrences of
    /// one unresolved binder are rendered as the same logical unknown.  Existing
    /// callers leave this null to preserve the historical fresh-placeholder
    /// behavior for holey inline hints.
    logical_unknowns: ?[]?ExprId = null,
};

/// `bindings` with a stand-in for each unknown argument. The stand-ins are
/// bindings the probe's dependency checks read, so a bound binder gets a fresh
/// bound-variable placeholder (a distinct variable) and an ordinary one an
/// anonymous meta hole, which spends no dependency slot.
pub fn fillOptionalBindingsForProbe(
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    bindings: []const ?ExprId,
) ![]const ExprId {
    const allocator = theorem.allocator;
    const concrete = try allocator.alloc(ExprId, bindings.len);
    errdefer allocator.free(concrete);
    for (bindings, 0..) |binding, idx| {
        const arg = rule.args[idx];
        concrete[idx] = binding orelse if (arg.bound)
            try theorem.addPlaceholderResolved(arg.sort_name)
        else
            try theorem.addMetaPlaceholderResolved(arg.sort_name);
    }
    return concrete;
}

pub fn templateHasUnresolvedBinder(
    template: TemplateExpr,
    bindings: []const ?ExprId,
) bool {
    return switch (template) {
        .binder => |idx| idx >= bindings.len or bindings[idx] == null,
        .app => |app| blk: {
            for (app.args) |arg| {
                if (templateHasUnresolvedBinder(arg, bindings)) {
                    break :blk true;
                }
            }
            break :blk false;
        },
    };
}

pub fn instantiateTemplatePartial(
    theorem: *TheoremContext,
    template: TemplateExpr,
    binders: []const ?ExprId,
) !?ExprId {
    return try instantiateTemplateStrict(theorem, template, binders, true);
}

/// Concrete-only instantiation for search generation.  Returns null when a
/// referenced binder is not present or has not been solved.
pub fn instantiateTemplateConcrete(
    theorem: *TheoremContext,
    template: TemplateExpr,
    binders: []const ?ExprId,
) !?ExprId {
    return try instantiateTemplateStrict(theorem, template, binders, false);
}

fn instantiateTemplateStrict(
    theorem: *TheoremContext,
    template: TemplateExpr,
    binders: []const ?ExprId,
    missing_index_is_error: bool,
) !?ExprId {
    return switch (template) {
        .binder => |idx| blk: {
            if (idx >= binders.len) {
                if (missing_index_is_error) {
                    return error.TemplateBinderOutOfRange;
                }
                break :blk null;
            }
            break :blk binders[idx];
        },
        .app => |app| blk: {
            const args = try theorem.allocator.alloc(ExprId, app.args.len);
            errdefer theorem.allocator.free(args);
            for (app.args, 0..) |arg, idx| {
                args[idx] = (try instantiateTemplateStrict(
                    theorem,
                    arg,
                    binders,
                    missing_index_is_error,
                )) orelse {
                    theorem.allocator.free(args);
                    break :blk null;
                };
            }
            break :blk try theorem.interner.internAppOwned(app.term_id, args);
        },
    };
}

/// Like `instantiateTemplatePartial`, but open binders are rendered as
/// sort-typed placeholders.  If an ACUI structural-combiner subtree contains an
/// open binder, the whole subtree is collapsed to one wildcard placeholder; a
/// wildcard summand inside a structural combiner would make later context
/// splitting ambiguous.
pub fn instantiateTemplateHoley(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    rule: *const RuleDecl,
    template: TemplateExpr,
    binders: []const ?ExprId,
    missing: MissingBinderContext,
) !?ExprId {
    var state = missing;
    return try instantiateTemplateHoleyState(
        theorem,
        env,
        registry,
        rule,
        template,
        binders,
        &state,
    );
}

fn instantiateTemplateHoleyState(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    rule: *const RuleDecl,
    template: TemplateExpr,
    binders: []const ?ExprId,
    missing: *MissingBinderContext,
) !?ExprId {
    return switch (template) {
        .binder => |idx| blk: {
            if (idx >= binders.len) return error.TemplateBinderOutOfRange;
            if (binders[idx]) |expr| break :blk expr;
            break :blk try unresolvedBinderExpr(theorem, rule, idx, missing);
        },
        .app => |app| blk: {
            if (registry.hasStructuralCombiner(app.term_id) and
                app.term_id < env.terms.items.len and
                templateHasUnresolvedBinder(template, binders))
            {
                break :blk try mintHole(theorem, env.terms.items[app.term_id].ret_sort_name, missing.holes);
            }
            const args = try theorem.allocator.alloc(ExprId, app.args.len);
            errdefer theorem.allocator.free(args);
            for (app.args, 0..) |arg, idx| {
                args[idx] = (try instantiateTemplateHoleyState(
                    theorem,
                    env,
                    registry,
                    rule,
                    arg,
                    binders,
                    missing,
                )) orelse {
                    theorem.allocator.free(args);
                    break :blk null;
                };
            }
            break :blk try theorem.interner.internAppOwned(app.term_id, args);
        },
    };
}

fn unresolvedBinderExpr(
    theorem: *TheoremContext,
    rule: *const RuleDecl,
    idx: usize,
    missing: *MissingBinderContext,
) !ExprId {
    if (idx >= rule.args.len) return error.TemplateBinderOutOfRange;
    if (missing.logical_unknowns) |unknowns| {
        if (idx >= unknowns.len) return error.TemplateBinderOutOfRange;
        if (unknowns[idx]) |expr| return expr;
        const expr = try mintHole(theorem, rule.args[idx].sort_name, missing.holes);
        unknowns[idx] = expr;
        return expr;
    }
    return try mintHole(theorem, rule.args[idx].sort_name, missing.holes);
}

fn argInfo(sort_name: []const u8) ArgInfo {
    return .{ .sort_name = sort_name, .bound = false, .deps = 0 };
}

fn appendTerm(env: *GlobalEnv, name: []const u8, ret_sort: []const u8) !u32 {
    const id: u32 = @intCast(env.terms.items.len);
    try env.terms.append(env.allocator, TermDecl{
        .name = name,
        .args = &.{},
        .arg_names = &.{},
        .dummy_args = &.{},
        .dummy_names = &.{},
        .ret_sort_name = ret_sort,
        .is_def = false,
        .body = null,
    });
    try env.term_names.put(name, id);
    return id;
}

fn tmplApp(term_id: u32, args: []const TemplateExpr) TemplateExpr {
    return .{ .app = .{ .term_id = term_id, .args = args } };
}

fn testRule(args: []const ArgInfo, concl: TemplateExpr) RuleDecl {
    return .{
        .name = "r",
        .args = args,
        .arg_names = &.{},
        .hyps = &.{},
        .concl = concl,
        .kind = AssertionKind.axiom,
        .is_local = false,
    };
}

test "partial instantiation returns null for missing binder" {
    var theorem = TheoremContext.init(std.testing.allocator);
    defer theorem.deinit();
    try theorem.seedBinderCount(1);

    const bindings = [_]?ExprId{ theorem.theorem_vars.items[0], null };
    const result = try instantiateTemplatePartial(
        &theorem,
        .{ .binder = 1 },
        &bindings,
    );
    try std.testing.expect(result == null);
}

test "holey instantiation preserves concrete structure" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var env = GlobalEnv.init(allocator);
    var registry = RewriteRegistry.init(allocator);
    const f = try appendTerm(&env, "f", "wff");
    var theorem = TheoremContext.init(std.testing.allocator);
    defer theorem.deinit();
    try theorem.seedBinderCount(1);

    const args = [_]ArgInfo{ argInfo("obj"), argInfo("obj") };
    const tmpl_args = [_]TemplateExpr{ .{ .binder = 0 }, .{ .binder = 1 } };
    const template = tmplApp(f, &tmpl_args);
    const rule = testRule(&args, template);
    const bindings = [_]?ExprId{ theorem.theorem_vars.items[0], null };

    const result = (try instantiateTemplateHoley(
        &theorem,
        &env,
        &registry,
        &rule,
        template,
        &bindings,
        .{},
    )) orelse return error.ExpectedHoleyInstantiation;
    const node = theorem.interner.node(result).*;
    const result_app = switch (node) {
        .app => |a| a,
        else => return error.ExpectedApp,
    };
    try std.testing.expectEqual(f, result_app.term_id);
    try std.testing.expectEqual(theorem.theorem_vars.items[0], result_app.args[0]);
    try std.testing.expectEqual(@as(usize, 1), theorem.theorem_placeholders.items.len);
}

test "unresolved binder under ACUI combiner collapses to whole wildcard" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var env = GlobalEnv.init(allocator);
    var registry = RewriteRegistry.init(allocator);
    const comma = try appendTerm(&env, "comma", "ctx");
    try registry.acui_by_head.put(comma, StructuralCombiner{
        .unit_term_name = "emp",
        .assoc_name = "comma_assoc",
        .comm_name = "comma_comm",
        .idem_name = "comma_idem",
    });
    var theorem = TheoremContext.init(std.testing.allocator);
    defer theorem.deinit();
    try theorem.seedBinderCount(1);

    const args = [_]ArgInfo{ argInfo("ctx"), argInfo("ctx") };
    const tmpl_args = [_]TemplateExpr{ .{ .binder = 0 }, .{ .binder = 1 } };
    const template = tmplApp(comma, &tmpl_args);
    const rule = testRule(&args, template);
    const bindings = [_]?ExprId{ theorem.theorem_vars.items[0], null };

    const result = (try instantiateTemplateHoley(
        &theorem,
        &env,
        &registry,
        &rule,
        template,
        &bindings,
        .{},
    )) orelse return error.ExpectedHoleyInstantiation;
    try std.testing.expectEqual(@as(usize, 1), theorem.theorem_placeholders.items.len);
    try std.testing.expectEqual(
        @as(u32, 0),
        theorem.interner.node(result).*.placeholder,
    );
}

test "holey instantiation renders every unknown as a hole" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var env = GlobalEnv.init(allocator);
    var registry = RewriteRegistry.init(allocator);
    const f = try appendTerm(&env, "f", "wff");
    const comma = try appendTerm(&env, "comma", "ctx");
    try registry.acui_by_head.put(comma, StructuralCombiner{
        .unit_term_name = "emp",
        .assoc_name = "comma_assoc",
        .comm_name = "comma_comm",
        .idem_name = "comma_idem",
    });
    var theorem = TheoremContext.init(std.testing.allocator);
    defer theorem.deinit();

    // f(a, x, comma(g, g')): `a` ordinary, `x` bound, the comma subtree open.
    // Each is an unknown in a pattern, so each is a hole, the bound one too.
    const args = [_]ArgInfo{
        argInfo("obj"),
        .{ .sort_name = "obj", .bound = true, .deps = 1 },
        argInfo("ctx"),
    };
    const ctx_args = [_]TemplateExpr{ .{ .binder = 2 }, .{ .binder = 2 } };
    const tmpl_args = [_]TemplateExpr{ .{ .binder = 0 }, .{ .binder = 1 }, tmplApp(comma, &ctx_args) };
    const template = tmplApp(f, &tmpl_args);
    const rule = testRule(&args, template);
    const bindings = [_]?ExprId{ null, null, null };

    const result = (try instantiateTemplateHoley(
        &theorem,
        &env,
        &registry,
        &rule,
        template,
        &bindings,
        .{},
    )) orelse return error.ExpectedHoleyInstantiation;
    const result_args = theorem.interner.node(result).*.app.args;
    for (result_args) |arg| {
        try std.testing.expectEqual(.meta, theorem.placeholderClass(theorem.interner.node(arg).*.placeholder));
    }
}

test "probe fill spends a dependency slot only on a bound binder" {
    var theorem = TheoremContext.init(std.testing.allocator);
    defer theorem.deinit();
    const args = [_]ArgInfo{
        argInfo("obj"),
        .{ .sort_name = "obj", .bound = true, .deps = 1 },
    };
    const rule = testRule(&args, .{ .binder = 0 });

    const filled = try fillOptionalBindingsForProbe(&theorem, &rule, &.{ null, null });
    defer std.testing.allocator.free(filled);
    const ordinary = theorem.interner.node(filled[0]).*.placeholder;
    const bound = theorem.interner.node(filled[1]).*.placeholder;
    try std.testing.expectEqual(.meta, theorem.placeholderClass(ordinary));
    try std.testing.expectEqual(.standard, theorem.placeholderClass(bound));

    // A hole needs no slot, so the probe still fills the ordinary binder
    // once every slot is taken.
    while (theorem.depSlotsLeft() > 0) _ = try theorem.addPlaceholderResolved("obj");
    const refilled = try fillOptionalBindingsForProbe(&theorem, &rule, &.{ null, filled[1] });
    defer std.testing.allocator.free(refilled);
    try std.testing.expect(theorem.isPlaceholder(refilled[0]));
}

test "repeated unresolved binder can share one logical unknown" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();

    var env = GlobalEnv.init(allocator);
    var registry = RewriteRegistry.init(allocator);
    const f = try appendTerm(&env, "pair", "obj");
    var theorem = TheoremContext.init(std.testing.allocator);
    defer theorem.deinit();

    const args = [_]ArgInfo{argInfo("obj")};
    const tmpl_args = [_]TemplateExpr{ .{ .binder = 0 }, .{ .binder = 0 } };
    const template = tmplApp(f, &tmpl_args);
    const rule = testRule(&args, template);
    const bindings = [_]?ExprId{null};
    var unknowns = [_]?ExprId{null};

    const result = (try instantiateTemplateHoley(
        &theorem,
        &env,
        &registry,
        &rule,
        template,
        &bindings,
        .{ .logical_unknowns = &unknowns },
    )) orelse return error.ExpectedHoleyInstantiation;
    const result_app = theorem.interner.node(result).*.app;
    try std.testing.expectEqual(result_app.args[0], result_app.args[1]);
    try std.testing.expectEqual(@as(usize, 1), theorem.theorem_placeholders.items.len);
}
