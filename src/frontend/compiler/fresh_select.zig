const std = @import("std");
const ExprId = @import("../expr.zig").ExprId;
const TheoremContext = @import("../expr.zig").TheoremContext;
const GlobalEnv = @import("../env.zig").GlobalEnv;
const RuleDecl = @import("../env.zig").RuleDecl;
const Idents = @import("../idents.zig");
const Inference = @import("./inference.zig");
const CompilerVars = @import("./vars.zig");
const SortVarRegistry = CompilerVars.SortVarRegistry;
const DefOps = @import("../def_ops.zig");
const DerivedBindings = @import("../derived_bindings.zig");
const DerivedBinding = DerivedBindings.DerivedBinding;
const Rules = @import("../rules.zig");
const TemplateExpr = Rules.TemplateExpr;
const ArgInfo = @import("../parse_recovery.zig").ArgInfo;
const AssertionStmt = @import("../parse_recovery.zig").AssertionStmt;
const MM0Parser = @import("../parse_recovery.zig").MM0Parser;

const annotationMatchesTag = Idents.annotationMatchesTag;
const findRuleArgIndex = Idents.findRuleArgIndex;
const isIdentStart = Idents.isIdentStart;
const isIdentChar = Idents.isIdentChar;

pub const FreshDecl = struct {
    target_arg_idx: usize,
};

pub const FreshenDecl = struct {
    target_arg_idx: usize,
    blocker_arg_idx: usize,
};

pub const FreshSelection = struct {
    expr_id: ExprId,
    deps: u55,
    token: []const u8,
};

pub const HiddenRootNeed = struct {
    root_slot: usize,
    sort_name: []const u8,
};

pub const HiddenRootAssignment = struct {
    root_slot: usize,
    expr_id: ExprId,
    deps: u55,
};

/// Read the `@fresh` and `@freshen` annotations of a rule. `at` follows
/// the annotation being read, so an error can be reported there.
pub fn processFreshAnnotations(
    allocator: std.mem.Allocator,
    parser: *const MM0Parser,
    env: *const GlobalEnv,
    assertion: AssertionStmt,
    fresh_bindings: *std.AutoHashMap(u32, []const FreshDecl),
    freshen_bindings: *std.AutoHashMap(u32, []const FreshenDecl),
    annotations: []const []const u8,
    at: *usize,
) !void {
    const rule_id = env.getRuleId(assertion.name) orelse return;
    const rule = &env.rules.items[rule_id];

    var decls = std.ArrayListUnmanaged(FreshDecl).empty;
    defer decls.deinit(allocator);
    var freshen_decls = std.ArrayListUnmanaged(FreshenDecl).empty;
    defer freshen_decls.deinit(allocator);

    for (annotations, 0..) |ann, idx| {
        at.* = idx;
        if (annotationMatchesTag(ann, "@dummy")) {
            return error.DummyAnnotationRemoved;
        }
        if (annotationMatchesTag(ann, "@fresh")) {
            const decl = try parseFreshAnnotation(
                parser,
                rule,
                ann["@fresh".len..],
            );

            for (decls.items) |existing| {
                if (existing.target_arg_idx == decl.target_arg_idx) {
                    return error.DuplicateFreshBinder;
                }
            }
            try decls.append(allocator, decl);
            continue;
        }
        if (!annotationMatchesTag(ann, "@freshen")) continue;

        const decl = try parseFreshenAnnotation(
            rule,
            ann["@freshen".len..],
        );
        for (freshen_decls.items) |existing| {
            if (existing.target_arg_idx == decl.target_arg_idx and
                existing.blocker_arg_idx == decl.blocker_arg_idx)
            {
                return error.DuplicateFreshenPair;
            }
        }
        try freshen_decls.append(allocator, decl);
    }

    if (decls.items.len != 0) {
        try fresh_bindings.put(rule_id, try decls.toOwnedSlice(allocator));
    }
    if (freshen_decls.items.len != 0) {
        try freshen_bindings.put(
            rule_id,
            try freshen_decls.toOwnedSlice(allocator),
        );
    }
}

/// `@recover`'s fresh variables (`DerivedBindings.FreshVar`), chosen by
/// `chooseFreshBinding` from the sorts' `@vars` pools.
pub const PoolFreshVar = struct {
    fresh: Inference.HiddenWitnessFreshContext,
    theorem: *TheoremContext,

    pub fn freshVar(self: *PoolFreshVar) DerivedBindings.FreshVar {
        return .{ .ctx = self, .choose = choose };
    }

    fn choose(
        ctx: *anyopaque,
        sort_name: []const u8,
        avoid_deps: u55,
    ) anyerror!?ExprId {
        const self: *PoolFreshVar = @ptrCast(@alignCast(ctx));
        const selection = chooseFreshBinding(
            self.fresh.parser,
            self.theorem,
            self.fresh.theorem_vars,
            self.fresh.sort_vars,
            sort_name,
            avoid_deps,
            0,
        ) catch |err| switch (err) {
            error.FreshNoAvailableVar => return null,
            else => return err,
        };
        return selection.expr_id;
    }
};

pub fn chooseFreshBinding(
    parser: *MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: anytype,
    sort_vars: *const SortVarRegistry,
    sort_name: []const u8,
    used_deps: u55,
    reserved_deps: u55,
) !FreshSelection {
    const pool = sort_vars.getPool(sort_name) orelse {
        return error.FreshNoAvailableVar;
    };
    var first_unallocated: ?[]const u8 = null;

    for (pool.tokens.items) |token| {
        if (theorem_vars.get(token)) |parser_expr| {
            const var_id = theorem.parser_vars.get(parser_expr) orelse {
                return error.UnknownTheoremVariable;
            };
            switch (var_id) {
                .dummy_var => |dummy_id| {
                    const dummy_info = try theorem.requireDummyInfo(dummy_id);
                    if ((used_deps & dummy_info.deps) != 0) continue;
                    if ((reserved_deps & dummy_info.deps) != 0) continue;
                    return .{
                        .expr_id = try theorem.interner.internVar(var_id),
                        .deps = dummy_info.deps,
                        .token = token,
                    };
                },
                .theorem_var => continue,
            }
        } else if (first_unallocated == null) {
            first_unallocated = token;
        }
    }

    const token = first_unallocated orelse return error.FreshNoAvailableVar;
    try theorem.ensureNamedDummyParserVar(
        parser.core.allocator,
        theorem_vars,
        token,
        pool.sort_name,
        pool.sort_id,
        sort_vars.getTokenDecl(token).?.rank,
    );
    const parser_expr = theorem_vars.get(token) orelse {
        return error.UnknownTheoremVariable;
    };
    const var_id = theorem.parser_vars.get(parser_expr) orelse {
        return error.UnknownTheoremVariable;
    };
    return switch (var_id) {
        .dummy_var => |dummy_id| blk: {
            const dummy_info = try theorem.requireDummyInfo(dummy_id);
            break :blk .{
                .expr_id = try theorem.interner.internVar(var_id),
                .deps = dummy_info.deps,
                .token = token,
            };
        },
        .theorem_var => error.FreshNoAvailableVar,
    };
}

pub fn collectUsedDeps(
    theorem: *const TheoremContext,
    line_expr: ExprId,
    ref_exprs: []const ExprId,
    bindings: []const ?ExprId,
    extra_used_deps: u55,
) !u55 {
    return try collectUsedDepsFromLineDeps(
        theorem,
        try theorem.exprDeps(line_expr, .{}),
        ref_exprs,
        bindings,
        extra_used_deps,
    );
}

pub fn collectUsedDepsFromLineDeps(
    theorem: *const TheoremContext,
    line_deps: u55,
    ref_exprs: []const ExprId,
    bindings: []const ?ExprId,
    extra_used_deps: u55,
) !u55 {
    var deps = extra_used_deps | line_deps;
    for (ref_exprs) |expr_id| {
        deps |= try theorem.exprDeps(expr_id, .{});
    }
    for (bindings) |maybe_expr_id| {
        if (maybe_expr_id) |expr_id| {
            deps |= try theorem.exprDeps(expr_id, .{});
        }
    }
    return deps;
}

pub fn assignHiddenRootsFromVarsPool(
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: anytype,
    sort_vars: *const SortVarRegistry,
    line_expr: ExprId,
    ref_exprs: []const ExprId,
    explicit_bindings: []const ?ExprId,
    extra_used_deps: u55,
    needs: []const HiddenRootNeed,
) ![]HiddenRootAssignment {
    return try assignHiddenRootsFromVarsPoolWithLineDeps(
        allocator,
        parser,
        theorem,
        theorem_vars,
        sort_vars,
        try theorem.exprDeps(line_expr, .{}),
        ref_exprs,
        explicit_bindings,
        extra_used_deps,
        needs,
    );
}

pub fn assignHiddenRootsFromVarsPoolWithLineDeps(
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: anytype,
    sort_vars: *const SortVarRegistry,
    line_deps: u55,
    ref_exprs: []const ExprId,
    explicit_bindings: []const ?ExprId,
    extra_used_deps: u55,
    needs: []const HiddenRootNeed,
) ![]HiddenRootAssignment {
    const used_deps = try collectUsedDepsFromLineDeps(
        theorem,
        line_deps,
        ref_exprs,
        explicit_bindings,
        extra_used_deps,
    );
    const assignments = try allocator.alloc(HiddenRootAssignment, needs.len);
    errdefer allocator.free(assignments);

    var reserved_deps: u55 = 0;
    for (needs, 0..) |need, idx| {
        const selection = try chooseFreshBinding(
            parser,
            theorem,
            theorem_vars,
            sort_vars,
            need.sort_name,
            used_deps,
            reserved_deps,
        );
        assignments[idx] = .{
            .root_slot = need.root_slot,
            .expr_id = selection.expr_id,
            .deps = selection.deps,
        };
        reserved_deps |= selection.deps;
    }
    return assignments;
}

/// Names the hidden definition dummies `roots` with variables from their
/// sorts' `@vars` pools, in root-slot order, none of them used by the line,
/// its references, its explicit bindings or `extra_used_deps`. Null when a
/// root is not bound or its sort has no pool. The checker's conversion
/// provider and inference's rule-match finalization both name dummies here,
/// so they pick the same variables.
pub fn materializeHiddenRoots(
    allocator: std.mem.Allocator,
    fresh: Inference.HiddenWitnessFreshContext,
    theorem: *TheoremContext,
    roots: []const DefOps.UnresolvedDummyRoot,
    line_deps: u55,
    ref_exprs: []const ExprId,
    explicit_bindings: []const ?ExprId,
    extra_used_deps: u55,
) !?[]DefOps.MaterializedDummyAssignment {
    for (roots) |root| {
        if (!root.bound) return null;
        if (fresh.sort_vars.getPool(root.sort_name) == null) return null;
    }

    const needs = try allocator.alloc(HiddenRootNeed, roots.len);
    defer allocator.free(needs);
    for (roots, needs) |root, *need| {
        need.* = .{
            .root_slot = root.root_slot,
            .sort_name = root.sort_name,
        };
    }
    std.mem.sort(HiddenRootNeed, needs, {}, struct {
        fn lessThan(_: void, a: HiddenRootNeed, b: HiddenRootNeed) bool {
            return a.root_slot < b.root_slot;
        }
    }.lessThan);

    const selected = assignHiddenRootsFromVarsPoolWithLineDeps(
        allocator,
        fresh.parser,
        theorem,
        fresh.theorem_vars,
        fresh.sort_vars,
        line_deps,
        ref_exprs,
        explicit_bindings,
        extra_used_deps,
        needs,
    ) catch |err| switch (err) {
        error.FreshNoAvailableVar => return error.HiddenWitnessNoAvailableVar,
        else => return err,
    };
    defer allocator.free(selected);

    const assignments = try allocator.alloc(
        DefOps.MaterializedDummyAssignment,
        selected.len,
    );
    for (selected, assignments) |selection, *assignment| {
        assignment.* = .{
            .root_slot = selection.root_slot,
            .expr_id = selection.expr_id,
        };
    }
    return assignments;
}

pub fn seedRecoverHolesFromVarsPool(
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: anytype,
    sort_vars: *const SortVarRegistry,
    line_expr: ExprId,
    ref_exprs: []const ExprId,
    partial_bindings: []const ?ExprId,
    num_binders: usize,
    binder_map: []const ?usize,
    arg_infos: []const ArgInfo,
    conclusion: TemplateExpr,
    hyps: []const TemplateExpr,
    derived_bindings: []const DerivedBinding,
) ![]DefOps.BindingSeed {
    const seeds = try allocator.alloc(DefOps.BindingSeed, num_binders);
    errdefer allocator.free(seeds);
    @memset(seeds, .none);

    const used_deps = try collectUsedDeps(
        theorem,
        line_expr,
        ref_exprs,
        partial_bindings,
        0,
    );
    var reserved_deps: u55 = 0;
    const seeded_holes = try allocator.alloc(bool, num_binders);
    defer allocator.free(seeded_holes);
    @memset(seeded_holes, false);

    // A hole the view matcher can determine from the goal or a cited premise
    // must not be pool-seeded — the seed would contradict the matched
    // variable. Pool invention is only for holes genuinely erased from the
    // instance (a vacuous quantifier).
    const visible_conclusion_binders = try allocator.alloc(bool, num_binders);
    defer allocator.free(visible_conclusion_binders);
    @memset(visible_conclusion_binders, false);
    markVisibleTemplateBinders(
        conclusion,
        line_expr,
        theorem,
        visible_conclusion_binders,
    );
    const paired_hyps = @min(hyps.len, ref_exprs.len);
    for (hyps[0..paired_hyps], ref_exprs[0..paired_hyps]) |hyp, ref_expr| {
        markVisibleTemplateBinders(
            hyp,
            ref_expr,
            theorem,
            visible_conclusion_binders,
        );
    }

    for (derived_bindings) |binding| {
        const recover = switch (binding) {
            .recover => |recover| recover,
            .abstract => continue,
        };
        const hole_view_idx = recover.hole_view_idx;
        if (seeded_holes[hole_view_idx]) continue;
        if (visible_conclusion_binders[hole_view_idx]) continue;
        const rule_idx = binder_map[hole_view_idx] orelse continue;
        if (partial_bindings[rule_idx] != null) continue;
        // Whether the hole is erased can only be read off a pattern
        // something fixes: with the pattern still open, so is the hole.
        if (!patternFixed(recover.pattern_view_idx, binder_map, partial_bindings, conclusion, hyps[0..paired_hyps])) continue;
        if (!arg_infos[hole_view_idx].bound) continue;

        const selection = chooseFreshBinding(
            parser,
            theorem,
            theorem_vars,
            sort_vars,
            arg_infos[hole_view_idx].sort_name,
            used_deps,
            reserved_deps,
        ) catch |err| switch (err) {
            error.FreshNoAvailableVar => continue,
            else => return err,
        };
        seeds[hole_view_idx] = .{ .exact = selection.expr_id };
        reserved_deps |= selection.deps;
        seeded_holes[hole_view_idx] = true;
    }
    return seeds;
}

/// Whether something fixes view binder `idx`: an explicit binding, the
/// conclusion, or a premise a fact is cited for.
fn patternFixed(
    idx: usize,
    binder_map: []const ?usize,
    partial_bindings: []const ?ExprId,
    conclusion: TemplateExpr,
    cited_hyps: []const TemplateExpr,
) bool {
    if (binder_map[idx]) |rule_idx| {
        if (partial_bindings[rule_idx] != null) return true;
    }
    if (Rules.templateMentionsBinder(conclusion, idx)) return true;
    for (cited_hyps) |hyp| {
        if (Rules.templateMentionsBinder(hyp, idx)) return true;
    }
    return false;
}

// Marks each conclusion binder that is *positionally reachable* in `expr_id`
// (the goal), as a proxy for "the conclusion matcher will determine it." This
// is reachability, not determinability: under an ACUI/commutative head the args
// can align positionally without the match actually pinning the binder. That is
// safe here because we only ever *skip* seeding — deferring to the real matcher
// can at worst fail inference, never over-commit a wrong seed.
fn markVisibleTemplateBinders(
    template: TemplateExpr,
    expr_id: ExprId,
    theorem: *const TheoremContext,
    out: []bool,
) void {
    switch (template) {
        .binder => |idx| {
            if (idx < out.len) out[idx] = true;
        },
        .app => |template_app| {
            const expr_app = switch (theorem.interner.node(expr_id).*) {
                .app => |app| app,
                .variable, .placeholder => return,
            };
            if (template_app.term_id != expr_app.term_id) return;
            if (template_app.args.len != expr_app.args.len) return;
            for (template_app.args, expr_app.args) |arg, expr_arg| {
                markVisibleTemplateBinders(arg, expr_arg, theorem, out);
            }
        },
    }
}

fn parseFreshAnnotation(
    parser: *const MM0Parser,
    rule: *const RuleDecl,
    text: []const u8,
) !FreshDecl {
    const trimmed = std.mem.trim(u8, text, " \t\r\n;");
    if (trimmed.len == 0) return error.InvalidFreshAnnotation;
    if (!isIdentStart(trimmed[0])) return error.InvalidFreshAnnotation;

    var name_end: usize = 1;
    while (name_end < trimmed.len and isIdentChar(trimmed[name_end])) {
        name_end += 1;
    }
    if (std.mem.trim(u8, trimmed[name_end..], " \t\r\n").len != 0) {
        return error.InvalidFreshAnnotation;
    }

    const name = trimmed[0..name_end];
    const target_arg_idx = findRuleArgIndex(rule, name) orelse {
        return error.UnknownFreshBinder;
    };
    if (!rule.args[target_arg_idx].bound) {
        return error.FreshRequiresBoundBinder;
    }

    const sort_name = rule.args[target_arg_idx].sort_name;
    const sort_id = parser.core.sort_names.get(sort_name) orelse {
        return error.UnknownSort;
    };
    const sort = parser.core.sort_infos.items[sort_id];
    if (sort.strict) return error.FreshStrictSort;
    if (sort.free) return error.FreshFreeSort;

    return .{
        .target_arg_idx = target_arg_idx,
    };
}

fn parseFreshenAnnotation(
    rule: *const RuleDecl,
    text: []const u8,
) !FreshenDecl {
    var it = std.mem.tokenizeAny(
        u8,
        std.mem.trimEnd(u8, text, " \t\r\n;"),
        " \t\r\n",
    );
    const target_name = it.next() orelse return error.InvalidFreshenAnnotation;
    const blocker_name =
        it.next() orelse return error.InvalidFreshenAnnotation;
    if (it.next() != null) return error.InvalidFreshenAnnotation;

    const target_arg_idx = findRuleArgIndex(rule, target_name) orelse {
        return error.UnknownFreshenBinder;
    };
    const blocker_arg_idx = findRuleArgIndex(rule, blocker_name) orelse {
        return error.UnknownFreshenBinder;
    };
    if (rule.args[target_arg_idx].bound) {
        return error.FreshenTargetMustBeRegularBinder;
    }
    if (!rule.args[blocker_arg_idx].bound) {
        return error.FreshenBlockerMustBeBoundBinder;
    }

    return .{
        .target_arg_idx = target_arg_idx,
        .blocker_arg_idx = blocker_arg_idx,
    };
}
