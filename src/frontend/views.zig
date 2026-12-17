const std = @import("std");
const GlobalEnv = @import("./env.zig").GlobalEnv;
const ExprId = @import("./expr.zig").ExprId;
const TheoremContext = @import("./expr.zig").TheoremContext;
const Rules = @import("./rules.zig");
const TemplateExpr = Rules.TemplateExpr;
const RewriteRegistry = @import("./rewrite_registry.zig").RewriteRegistry;
const ResolvedStructuralCombiner =
    @import("./rewrite_registry.zig").ResolvedStructuralCombiner;
const AcuiSupport = @import("./acui_support.zig");
const AcuiBag = @import("./acui_bag.zig");
const DefOps = @import("./def_ops.zig");
const DerivedBindings = @import("./derived_bindings.zig");
const BindingValidation = @import("./binding_validation.zig");
const Expr = @import("../trusted/expressions.zig").Expr;
const ArgInfo = @import("./parse_recovery.zig").ArgInfo;
const AssertionStmt = @import("./parse_recovery.zig").AssertionStmt;
const MM0Parser = @import("./parse_recovery.zig").MM0Parser;
const ViewTrace = @import("./view_trace.zig");
const Idents = @import("./idents.zig");

const findRuleArgIndex = Idents.findRuleArgIndex;

const ViewSignature = struct {
    arg_names: []const ?[]const u8,
    arg_infos: []const ArgInfo,
    arg_exprs: []const *const Expr,
    hyps: []const *const Expr,
    concl: *const Expr,
};

pub const RecoverDecl = DerivedBindings.RecoverDecl;
pub const AbstractDecl = DerivedBindings.AbstractDecl;
pub const AbstractPlug = DerivedBindings.AbstractPlug;
pub const DerivedBinding = DerivedBindings.DerivedBinding;

pub const ViewDecl = struct {
    hyps: []const TemplateExpr,
    concl: TemplateExpr,
    num_binders: usize,
    arg_names: []const ?[]const u8,
    arg_infos: []const ArgInfo,
    /// Maps view binder index -> rule arg index, null for phantom binders.
    binder_map: []const ?usize,
    derived_bindings: []const DerivedBinding,
};

/// Read the `@view`, `@recover` and `@abstract` annotations of a rule.
/// `at` follows the annotation being read, so an error can be reported
/// there.
pub fn processViewAnnotations(
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    env: *const GlobalEnv,
    assertion: AssertionStmt,
    annotations: []const []const u8,
    views: *std.AutoHashMap(u32, ViewDecl),
    at: *usize,
) !void {
    const rule_id = env.getRuleId(assertion.name) orelse return;
    const rule = &env.rules.items[rule_id];
    const view_prefix = "@view ";
    const recover_prefix = "@recover ";
    const abstract_prefix = "@abstract ";

    var maybe_view: ?ViewDecl = null;
    var view_sig: ?ViewSignature = null;
    var derived_bindings = std.ArrayListUnmanaged(DerivedBinding).empty;
    defer derived_bindings.deinit(allocator);

    for (annotations, 0..) |ann, ann_idx| {
        at.* = ann_idx;
        if (std.mem.startsWith(u8, ann, view_prefix)) {
            if (maybe_view != null) return error.DuplicateViewAnnotation;

            const sig = try parseViewSignature(
                allocator,
                parser,
                ann[view_prefix.len..],
            );
            if (sig.hyps.len != rule.hyps.len) {
                return error.ViewHypCountMismatch;
            }

            const binder_map = try allocator.alloc(?usize, sig.arg_names.len);
            for (sig.arg_names, 0..) |view_name, vi| {
                binder_map[vi] = if (view_name) |name|
                    findRuleArgIndex(rule, name)
                else
                    null;
            }

            const view_hyps = try allocator.alloc(TemplateExpr, sig.hyps.len);
            for (sig.hyps, 0..) |hyp, idx| {
                view_hyps[idx] = try TemplateExpr.fromExpr(
                    allocator,
                    hyp,
                    sig.arg_exprs,
                );
            }
            const view_concl = try TemplateExpr.fromExpr(
                allocator,
                sig.concl,
                sig.arg_exprs,
            );

            maybe_view = .{
                .hyps = view_hyps,
                .concl = view_concl,
                .num_binders = sig.arg_names.len,
                .arg_names = sig.arg_names,
                .arg_infos = sig.arg_infos,
                .binder_map = binder_map,
                .derived_bindings = &.{},
            };
            view_sig = sig;
            continue;
        }

        if (std.mem.startsWith(u8, ann, recover_prefix)) {
            const sig = view_sig orelse return error.RecoverWithoutView;
            const view = maybe_view orelse return error.RecoverWithoutView;
            try derived_bindings.append(
                allocator,
                .{ .recover = try parseRecoverAnnotation(
                    ann[recover_prefix.len..],
                    sig,
                    view.binder_map,
                    env,
                ) },
            );
            continue;
        }

        if (std.mem.startsWith(u8, ann, abstract_prefix)) {
            const sig = view_sig orelse return error.AbstractWithoutView;
            const view = maybe_view orelse return error.AbstractWithoutView;
            try derived_bindings.append(
                allocator,
                .{ .abstract = try parseAbstractAnnotation(
                    allocator,
                    parser,
                    ann[abstract_prefix.len..],
                    sig,
                    view.binder_map,
                    env,
                ) },
            );
        }
    }

    if (maybe_view) |*view| {
        view.derived_bindings = try derived_bindings.toOwnedSlice(allocator);
        try views.put(rule_id, view.*);
    }
}

const ViewConclusion = union(enum) {
    concrete: ExprId,
    /// A holey line with a line hole for each hole
    /// (`Holes.internWithLineHoles`).
    holey: ExprId,
};

pub fn applyViewBindings(
    allocator: std.mem.Allocator,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    view: *const ViewDecl,
    line_expr: ExprId,
    ref_exprs: []const ExprId,
    partial_bindings: []?ExprId,
    seed_overrides: ?[]const DefOps.BindingSeed,
    exported_state: ?*?DefOps.MatchSeedState,
    fresh_var: ?DerivedBindings.FreshVar,
    debug_views: bool,
) !void {
    return applyViewBindingsWithConclusion(
        allocator,
        theorem,
        env,
        registry,
        view,
        .{ .concrete = line_expr },
        ref_exprs,
        partial_bindings,
        seed_overrides,
        exported_state,
        fresh_var,
        debug_views,
    );
}

pub fn applyViewBindingsHoleyConclusion(
    allocator: std.mem.Allocator,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    view: *const ViewDecl,
    holey_concl: ?ExprId,
    ref_exprs: []const ExprId,
    partial_bindings: []?ExprId,
    seed_overrides: ?[]const DefOps.BindingSeed,
    exported_state: ?*?DefOps.MatchSeedState,
    debug_views: bool,
) !void {
    return applyViewBindingsWithConclusion(
        allocator,
        theorem,
        env,
        registry,
        view,
        // A whole-line hole (null) constrains nothing: only the refs match.
        if (holey_concl) |holey| .{ .holey = holey } else null,
        ref_exprs,
        partial_bindings,
        seed_overrides,
        exported_state,
        null,
        debug_views,
    );
}

pub fn applyViewBindingsRefsOnly(
    allocator: std.mem.Allocator,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    view: *const ViewDecl,
    ref_exprs: []const ExprId,
    partial_bindings: []?ExprId,
    seed_overrides: ?[]const DefOps.BindingSeed,
    exported_state: ?*?DefOps.MatchSeedState,
    debug_views: bool,
) !void {
    return applyViewBindingsWithConclusion(
        allocator,
        theorem,
        env,
        registry,
        view,
        null,
        ref_exprs,
        partial_bindings,
        seed_overrides,
        exported_state,
        null,
        debug_views,
    );
}

fn applyViewBindingsWithConclusion(
    allocator: std.mem.Allocator,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    view: *const ViewDecl,
    conclusion: ?ViewConclusion,
    ref_exprs: []const ExprId,
    partial_bindings: []?ExprId,
    seed_overrides: ?[]const DefOps.BindingSeed,
    exported_state: ?*?DefOps.MatchSeedState,
    fresh_var: ?DerivedBindings.FreshVar,
    debug_views: bool,
) !void {
    const seeds = try allocator.alloc(DefOps.BindingSeed, view.num_binders);
    defer allocator.free(seeds);
    for (view.binder_map, 0..) |mapping, vi| {
        seeds[vi] = if (mapping) |rule_idx|
            if (partial_bindings[rule_idx]) |expr_id|
                .{ .exact = expr_id }
            else
                .none
        else
            .none;
    }
    if (seed_overrides) |overrides| {
        std.debug.assert(overrides.len == view.num_binders);
        for (overrides, 0..) |seed, vi| {
            switch (seed) {
                .none => {},
                else => if (seeds[vi] == .none) {
                    seeds[vi] = seed;
                },
            }
        }
    }

    var def_ops = DefOps.Context.initWithRegistry(
        allocator,
        theorem,
        env,
        registry,
    );
    defer def_ops.deinit();

    var session = try def_ops.beginRuleMatch(view.arg_infos, seeds);
    defer session.deinit();

    // The holey part of the line each view binder faced, for @recover and
    // @abstract to read back.
    var holey_bindings: ?[]?ExprId = null;
    defer if (holey_bindings) |bindings| allocator.free(bindings);
    if (conclusion) |actual_conclusion| {
        switch (actual_conclusion) {
            .holey => {
                const bindings = try allocator.alloc(?ExprId, view.num_binders);
                @memset(bindings, null);
                holey_bindings = bindings;
            },
            .concrete => {},
        }
    }

    if (debug_views) {
        try matchViewAgainstConclusionDebug(
            allocator,
            theorem,
            env,
            &session,
            view,
            conclusion,
            holey_bindings,
            ref_exprs,
        );
    } else {
        try matchViewAgainstConclusion(
            env,
            &session,
            view,
            conclusion,
            holey_bindings,
            ref_exprs,
        );
    }
    if (holey_bindings) |bindings| {
        recordHoleyParts(theorem, view.concl, conclusion.?.holey, bindings);
    }
    if (debug_views) {
        const initial_bindings = try session.materializeOptionalBindings();
        defer allocator.free(initial_bindings);
        const initial_seeds = try session.resolveBindingSeeds();
        defer allocator.free(initial_seeds);
        try ViewTrace.printViewBindings(
            allocator,
            theorem,
            env,
            view.arg_names,
            "after initial view match",
            initial_bindings,
            initial_seeds,
        );
    }

    // Keep view reuse on the resolved path, then replay only the cited refs
    // once more so symbolic witnesses prefer the concrete proof shapes
    // before @recover / @abstract try to read them back out.
    if (debug_views) {
        try matchViewHypsAgainstConcreteExprsDebug(
            allocator,
            theorem,
            env,
            &session,
            view,
            ref_exprs,
            "ref replay",
        );
    } else {
        try matchViewHypsAgainstConcreteExprs(
            &session,
            view,
            ref_exprs,
        );
    }
    if (debug_views) {
        const replay_bindings = try session.materializeOptionalBindings();
        defer allocator.free(replay_bindings);
        const replay_seeds = try session.resolveBindingSeeds();
        defer allocator.free(replay_seeds);
        try ViewTrace.printViewBindings(
            allocator,
            theorem,
            env,
            view.arg_names,
            "after ref replay",
            replay_bindings,
            replay_seeds,
        );
    }

    // Derived bindings must inspect the current resolved structure before any
    // representative projection rewrites or canonicalizes it. Symbolic
    // recover also needs the live dummy witnesses from this same state.
    var view_snapshot = DerivedBindings.MatchSnapshot{
        .view_bindings = try session.materializeOptionalBindings(),
        .view_seeds = try session.resolveBindingSeeds(),
        .dummy_witnesses = try session.materializeDummyWitnesses(),
        .fresh_var = fresh_var,
    };
    defer allocator.free(view_snapshot.view_bindings);
    defer allocator.free(view_snapshot.view_seeds.?);
    defer allocator.free(view_snapshot.dummy_witnesses.?);

    if (holey_bindings) |bindings| {
        try applyHoleyDerivedBindings(
            theorem,
            env,
            registry,
            view,
            bindings,
            view_snapshot.view_bindings,
        );
    }

    var guide_passes: usize = 0;
    while (true) {
        if (debug_views) {
            const label = try std.fmt.allocPrint(
                allocator,
                "before derived pass {d}",
                .{guide_passes},
            );
            defer allocator.free(label);
            try ViewTrace.printViewBindings(
                allocator,
                theorem,
                env,
                view.arg_names,
                label,
                view_snapshot.view_bindings,
                view_snapshot.view_seeds,
            );
        }
        try DerivedBindings.applyDerivedBindings(
            theorem,
            env,
            registry,
            view_snapshot,
            view.derived_bindings,
            view.arg_names,
            debug_views,
        );
        if (guide_passes >= view.derived_bindings.len) break;
        if (!try guideRecoverBindingsTowardSources(
            allocator,
            theorem,
            env,
            &session,
            view,
            view_snapshot.view_bindings,
            view_snapshot.view_seeds.?,
            debug_views,
        )) break;

        const next_view_bindings = try session.materializeOptionalBindings();
        errdefer allocator.free(next_view_bindings);
        const next_view_seeds = try session.resolveBindingSeeds();
        errdefer allocator.free(next_view_seeds);
        const next_dummy_witnesses = try session.materializeDummyWitnesses();
        errdefer allocator.free(next_dummy_witnesses);

        allocator.free(view_snapshot.view_bindings);
        allocator.free(view_snapshot.view_seeds.?);
        allocator.free(view_snapshot.dummy_witnesses.?);
        view_snapshot = .{
            .view_bindings = next_view_bindings,
            .view_seeds = next_view_seeds,
            .dummy_witnesses = next_dummy_witnesses,
            .fresh_var = fresh_var,
        };
        guide_passes += 1;
    }
    if (debug_views) {
        try ViewTrace.printViewBindings(
            allocator,
            theorem,
            env,
            view.arg_names,
            "after derived loop",
            view_snapshot.view_bindings,
            view_snapshot.view_seeds,
        );
    }
    const materialized_projected_bindings =
        try session.materializeOptionalBindings();
    defer allocator.free(materialized_projected_bindings);
    const project_view_binding = try allocator.alloc(bool, view.num_binders);
    defer allocator.free(project_view_binding);
    @memset(project_view_binding, false);
    for (view.binder_map, 0..) |mapping, vi| {
        project_view_binding[vi] = mapping != null;
    }
    const projected_view_bindings =
        try session.representSelectedOptionalBindingsOrRaw(
            materialized_projected_bindings,
            project_view_binding,
        );
    defer allocator.free(projected_view_bindings);

    // Binders the derived loop solved (targets and pattern-plug binders)
    // come from the snapshot, not from the session's own view match.
    const derived_targets = try allocator.alloc(bool, view.num_binders);
    defer allocator.free(derived_targets);
    @memset(derived_targets, false);
    DerivedBindings.markSolvedBinders(view.derived_bindings, derived_targets);
    for (derived_targets, 0..) |is_derived, vi| {
        if (!is_derived) continue;
        if (view_snapshot.view_bindings[vi]) |binding_expr| {
            projected_view_bindings[vi] = binding_expr;
        }
    }

    // Export symbolic-preserving state in rule-binder space if requested.
    // A view binder the match solved only symbolically — a def's hidden
    // dummy, or a body naming one — has no concrete projection to hand over
    // through partial_bindings, so its seed is carried through instead;
    // re-inferring it from the raw rule would have to re-derive the same
    // hidden structure, often from a position (an open `[x/t] p`) that
    // cannot be matched until that structure is known. Derived targets are
    // carried through unconditionally.
    if (exported_state) |out_state| {
        const rule_seeds = try allocator.alloc(
            DefOps.BindingSeed,
            partial_bindings.len,
        );
        @memset(rule_seeds, .none);
        errdefer allocator.free(rule_seeds);

        const export_view_seeds = try session.resolveBindingSeeds();
        defer allocator.free(export_view_seeds);
        var has_symbolic_seed = false;
        for (view.binder_map, 0..) |mapping, vi| {
            const rule_idx = mapping orelse continue;
            if (!derived_targets[vi] and projected_view_bindings[vi] != null) {
                continue;
            }
            switch (export_view_seeds[vi]) {
                .bound => {
                    rule_seeds[rule_idx] = export_view_seeds[vi];
                    has_symbolic_seed = true;
                },
                else => {},
            }
        }
        if (has_symbolic_seed) {
            out_state.* = try session.exportMatchSeedState(rule_seeds);
        } else {
            allocator.free(rule_seeds);
            out_state.* = null;
        }
    }

    for (view.binder_map, 0..) |mapping, vi| {
        const rule_idx = mapping orelse continue;
        const binding = projected_view_bindings[vi] orelse continue;
        if (partial_bindings[rule_idx]) |existing| {
            if (existing != binding) return error.ViewBindingConflict;
        } else {
            partial_bindings[rule_idx] = binding;
        }
    }
}

fn guideRecoverBindingsTowardSources(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    view_bindings: []const ?ExprId,
    view_seeds: []const DefOps.BindingSeed,
    debug_views: bool,
) !bool {
    var guided = false;
    for (view.derived_bindings) |binding| {
        const recover = switch (binding) {
            .recover => |recover| recover,
            .abstract => continue,
        };
        if (view_bindings[recover.target_view_idx] != null and
            view_bindings[recover.pattern_view_idx] != null)
        {
            continue;
        }
        const source_expr = view_bindings[recover.source_view_idx] orelse {
            continue;
        };
        if (debug_views) {
            try ViewTrace.printRecoverState(
                allocator,
                theorem,
                env,
                view.arg_names,
                recover.target_view_idx,
                recover.source_view_idx,
                recover.pattern_view_idx,
                recover.hole_view_idx,
                view_bindings,
                view_seeds,
            );
        }
        const made_progress = if (view_bindings[recover.target_view_idx] != null and
            view_bindings[recover.pattern_view_idx] == null)
            try session.guideBindingTowardExprReplacingHole(
                recover.pattern_view_idx,
                source_expr,
                recover.hole_view_idx,
                recover.target_view_idx,
            )
        else
            try session.guideBindingTowardExpr(
                recover.pattern_view_idx,
                source_expr,
            );
        if (made_progress) {
            if (debug_views) {
                ViewTrace.printMessage(
                    "guidance for {s}#{d} succeeded",
                    .{
                        ViewTrace.binderLabel(
                            view.arg_names,
                            recover.pattern_view_idx,
                        ),
                        recover.pattern_view_idx,
                    },
                );
            }
            guided = true;
        } else if (debug_views) {
            ViewTrace.printMessage(
                "guidance for {s}#{d} made no progress",
                .{
                    ViewTrace.binderLabel(
                        view.arg_names,
                        recover.pattern_view_idx,
                    ),
                    recover.pattern_view_idx,
                },
            );
        }
    }
    return guided;
}

fn matchViewAgainstConclusion(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ?ViewConclusion,
    holey_bindings: ?[]?ExprId,
    ref_exprs: []const ExprId,
) !void {
    var initial_state: ?DefOps.MatchSeedState = null;
    defer if (initial_state) |*state| {
        state.deinit(session.shared.allocator);
    };
    if (conclusion != null and ref_exprs.len != 0) {
        initial_state = try session.saveSeedState();
    }

    if (conclusion) |actual_conclusion| {
        const matched = try matchViewConclusion(
            env,
            session,
            view,
            actual_conclusion,
            holey_bindings,
            ref_exprs,
        );
        if (!matched) {
            const state = initial_state orelse {
                return error.ViewConclusionMismatch;
            };
            try session.restoreFromSeedState(&state);
            if (try matchViewHypsBeforeConclusion(
                env,
                session,
                view,
                actual_conclusion,
                ref_exprs,
                false,
            )) return;
            return error.ViewConclusionMismatch;
        }
    }
    matchViewHypsAgainstConcreteExprs(
        session,
        view,
        ref_exprs,
    ) catch |err| {
        if (err != error.ViewHypothesisMismatch) return err;
        const state = initial_state orelse return err;
        try session.restoreFromSeedState(&state);
        if (try matchViewHypsBeforeConclusion(
            env,
            session,
            view,
            conclusion.?,
            ref_exprs,
            false,
        )) return;
        return err;
    };
}

/// What `Wildcards` replaces.
const WildParts = enum {
    /// A bag of open shares (`matchViewConclusion`).
    open_share_bags,
    /// A bag or a @rewrite redex mentioning an open binder: the split it
    /// stands for, or what it rewrites to, is not fixed yet
    /// (`templateMeetsLeavingOpen`).
    open_parts,
};

/// A template with some of its parts replaced by wildcards: binders past
/// the rule's own, each occurring once. A wildcard matches whatever it
/// faces, through definitions, rewrites and bags as any binder does, and
/// leaves the binders of the part it replaced open.
const Wildcards = struct {
    arena: std.heap.ArenaAllocator,
    template: TemplateExpr,
    /// The rule's args, then one per wildcard.
    args: []const ArgInfo,
    base_len: usize,
    /// With `.open_share_bags`, the bag each wildcard replaced.
    bags: std.ArrayListUnmanaged(ShareBag) = .empty,

    const ShareBag = struct {
        unit_term_id: u32,
        shares: []const usize,
    };

    fn init(
        allocator: std.mem.Allocator,
        env: *const GlobalEnv,
        registry: *RewriteRegistry,
        rule_args: []const ArgInfo,
        template: TemplateExpr,
        bindings: []const ?ExprId,
        parts: WildParts,
    ) !Wildcards {
        var self: Wildcards = .{
            .arena = .init(allocator),
            .template = template,
            .args = rule_args,
            .base_len = rule_args.len,
        };
        errdefer self.arena.deinit();
        var build: Build = .{
            .wildcards = &self,
            .env = env,
            .registry = registry,
            .root = template,
            .bindings = bindings,
            .parts = parts,
        };
        // A wildcard may depend on every bound variable of the rule.
        for (rule_args) |arg| {
            if (arg.bound) build.deps |= arg.deps;
        }
        if (try build.visit(template)) |replaced| {
            self.template = replaced;
            self.args = try std.mem.concat(
                self.arena.allocator(),
                ArgInfo,
                &.{ rule_args, build.wild_args.items },
            );
        }
        return self;
    }

    fn deinit(self: *Wildcards) void {
        self.arena.deinit();
    }

    fn count(self: *const Wildcards) usize {
        return self.args.len - self.base_len;
    }

    /// Hand what a match over `args` left in `state` back to the rule's
    /// own binders. The empty bag splits only one way, so a wildcard that
    /// met it makes each of its shares empty.
    fn narrow(
        self: *const Wildcards,
        allocator: std.mem.Allocator,
        theorem: *TheoremContext,
        state: *DefOps.MatchSeedState,
    ) !void {
        for (self.bags.items, self.base_len..) |bag, idx| {
            const value = switch (state.bindings[idx]) {
                .exact => |expr| expr,
                else => continue,
            };
            const unit = try theorem.interner.internApp(bag.unit_term_id, &.{});
            if (value != unit) continue;
            for (bag.shares) |share| state.replaceSeed(allocator, share, .{ .exact = unit });
        }
        try state.resizeBindings(allocator, self.base_len);
    }

    const Build = struct {
        wildcards: *Wildcards,
        env: *const GlobalEnv,
        registry: *RewriteRegistry,
        root: TemplateExpr,
        bindings: []const ?ExprId,
        parts: WildParts,
        deps: u55 = 0,
        wild_args: std.ArrayListUnmanaged(ArgInfo) = .empty,

        /// `template` with its parts replaced, or null when none is.
        fn visit(self: *Build, template: TemplateExpr) anyerror!?TemplateExpr {
            const app = switch (template) {
                .binder => return null,
                .app => |app| app,
            };
            if (try self.wildcard(template, app)) |wild| return wild;
            var args: ?[]TemplateExpr = null;
            for (app.args, 0..) |arg, idx| {
                const part = try self.visit(arg) orelse continue;
                if (args == null) {
                    args = try self.wildcards.arena.allocator().dupe(TemplateExpr, app.args);
                }
                args.?[idx] = part;
            }
            return .{ .app = .{
                .term_id = app.term_id,
                .args = args orelse return null,
            } };
        }

        fn wildcard(
            self: *Build,
            template: TemplateExpr,
            app: TemplateExpr.App,
        ) !?TemplateExpr {
            const arena = self.wildcards.arena.allocator();
            const bag = try self.registry.resolveStructuralCombiner(self.env, app.term_id);
            switch (self.parts) {
                .open_share_bags => {
                    const acui = bag orelse return null;
                    const shares = try self.openShares(acui, template) orelse return null;
                    try self.wildcards.bags.append(arena, .{
                        .unit_term_id = acui.unit_term_id,
                        .shares = shares,
                    });
                },
                .open_parts => {
                    const opens = bag != null or self.registry.getRewriteRules(app.term_id).len != 0;
                    if (!opens or !Rules.templateHasUnboundBinder(template, self.bindings)) return null;
                },
            }
            try self.wild_args.append(arena, .{
                .sort_name = self.env.terms.items[app.term_id].ret_sort_name,
                .bound = false,
                .deps = self.deps,
            });
            return .{ .binder = self.wildcards.base_len + self.wild_args.items.len - 1 };
        }

        /// The members of the bag `template` when each is a binder still
        /// unbound that the root mentions only there, and a unit law lets
        /// any part of the goal split among them.
        fn openShares(
            self: *Build,
            acui: ResolvedStructuralCombiner,
            template: TemplateExpr,
        ) !?[]const usize {
            if (!acui.supportsLeftUnit() and !acui.supportsRightUnit()) return null;
            const arena = self.wildcards.arena.allocator();
            var leaves: std.ArrayListUnmanaged(TemplateExpr) = .empty;
            try AcuiBag.Spine.raw(acui.head_term_id).collectTemplate(arena, template, &leaves);
            const shares = try arena.alloc(usize, leaves.items.len);
            for (leaves.items, shares) |leaf, *share| {
                share.* = switch (leaf) {
                    .binder => |idx| idx,
                    .app => return null,
                };
                if (self.bindings[share.*] != null) return null;
                if (Rules.templateMentionCount(self.root, share.*) != 1) return null;
            }
            return shares;
        }
    };
};

fn matchViewHypsBeforeConclusion(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    ref_exprs: []const ExprId,
    trace: bool,
) !bool {
    return try matchHypsThenConclusion(
        env,
        session,
        view,
        conclusion,
        ref_exprs,
        0,
        trace,
    );
}

/// Hypothesis-first matching from `start_idx` on: match each remaining
/// hypothesis in order, then the conclusion. A hypothesis whose context
/// bag contains an undetermined recover-source split is resolved by
/// evaluating each candidate member transactionally — seed it, then run
/// this same procedure to the end — and committing only a unique
/// survivor; with no unique survivor the ordinary positional match
/// proceeds unseeded.
fn matchHypsThenConclusion(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    ref_exprs: []const ExprId,
    start_idx: usize,
    trace: bool,
) anyerror!bool {
    var idx = start_idx;
    while (idx < view.hyps.len) : (idx += 1) {
        const hyp_template = view.hyps[idx];
        const ref_expr = ref_exprs[idx];
        if (try planRecoverSourceSplit(
            env,
            session,
            view,
            hyp_template,
            ref_expr,
        )) |found_plan| {
            var plan = found_plan;
            defer plan.deinit(session.shared.allocator);
            if (try trialSplitCandidates(
                env,
                session,
                view,
                conclusion,
                ref_exprs,
                idx,
                &plan,
                trace,
            )) |committed| {
                return committed;
            }
        }
        if (!try matchHypRef(
            env,
            session,
            hyp_template,
            ref_expr,
            idx,
            trace,
        )) {
            return false;
        }
    }
    return try matchConclusionAfterHyps(env, session, view, conclusion, ref_exprs, trace);
}

fn matchConclusionAfterHyps(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    ref_exprs: []const ExprId,
    trace: bool,
) !bool {
    if (trace) {
        const allocator = session.shared.allocator;
        const bindings = try session.materializeOptionalBindings();
        defer allocator.free(bindings);
        const seeds = try session.resolveBindingSeeds();
        defer allocator.free(seeds);
        try ViewTrace.printViewBindings(
            allocator,
            session.shared.theorem,
            env,
            view.arg_names,
            "before conclusion match",
            bindings,
            seeds,
        );
    }
    if (try matchConclusionMaybeTraced(
        env,
        session,
        view,
        conclusion,
        ref_exprs,
        trace,
    )) {
        return true;
    }
    const line_expr = switch (conclusion) {
        .concrete, .holey => |expr| expr,
    };
    if (try assignConclusionAcuiResiduals(
        env,
        session,
        view,
        line_expr,
    )) {
        if (trace) {
            ViewTrace.printMessage(
                "assigned conclusion bag residual; re-matching",
                .{},
            );
        }
        return try matchConclusionMaybeTraced(
            env,
            session,
            view,
            conclusion,
            ref_exprs,
            trace,
        );
    }
    return false;
}

fn matchConclusionMaybeTraced(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    ref_exprs: []const ExprId,
    trace: bool,
) !bool {
    if (trace) {
        return try matchViewConclusionDebug(
            session.shared.allocator,
            session.shared.theorem,
            env,
            session,
            view,
            conclusion,
            null,
            ref_exprs,
        );
    }
    return try matchViewConclusion(env, session, view, conclusion, null, ref_exprs);
}

fn matchHypRef(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    hyp_template: TemplateExpr,
    ref_expr: ExprId,
    hyp_idx: usize,
    trace: bool,
) !bool {
    if (!trace) {
        return try session.matchModuloRewrites(hyp_template, ref_expr);
    }
    const allocator = session.shared.allocator;
    const ref_text = try ViewTrace.formatExpr(
        allocator,
        session.shared.theorem,
        env,
        ref_expr,
    );
    defer allocator.free(ref_text);
    if (try session.matchModuloRewrites(hyp_template, ref_expr)) {
        ViewTrace.printMessage(
            "hyps-first: hyp {d} matched: {s}",
            .{ hyp_idx, ref_text },
        );
        return true;
    }
    ViewTrace.printMessage(
        "hyps-first: hyp {d} mismatch: {s}",
        .{ hyp_idx, ref_text },
    );
    return false;
}

/// After the hypotheses have matched, a conclusion-only slack context binder
/// (the `i` in `g , h , i ⊢ c`) can still be unassigned: no hypothesis
/// mentions it, and the matcher never assigns a bag binder its residual. For
/// each @acui-headed conclusion subtree whose members are all plain binders
/// with exactly one of them unassigned, assign that binder the goal members
/// the resolved siblings do not cover (the combiner unit when nothing is
/// left over). This pass only guesses — callers re-run the conclusion match,
/// which validates the assignment.
fn assignConclusionAcuiResiduals(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    line_expr: ExprId,
) !bool {
    const registry = session.shared.registry orelse return false;
    const bindings = try session.materializeOptionalBindings();
    defer session.shared.allocator.free(bindings);
    var assigned = false;
    try assignAcuiResidualRec(
        env,
        session,
        registry,
        bindings,
        view.concl,
        line_expr,
        &assigned,
    );
    return assigned;
}

fn assignAcuiResidualRec(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    registry: *RewriteRegistry,
    bindings: []const ?ExprId,
    template: TemplateExpr,
    actual: ExprId,
    assigned: *bool,
) anyerror!void {
    const app = switch (template) {
        .app => |app| app,
        .binder => return,
    };
    if (try registry.resolveStructuralCombiner(env, app.term_id)) |acui| {
        try assignAcuiResidualBag(
            env,
            session,
            registry,
            bindings,
            template,
            acui,
            actual,
            assigned,
        );
        return;
    }
    const theorem = session.shared.theorem;
    const actual_app = switch (theorem.interner.node(actual).*) {
        .app => |value| value,
        else => return,
    };
    if (actual_app.term_id != app.term_id or
        actual_app.args.len != app.args.len)
    {
        return;
    }
    for (app.args, actual_app.args) |tmpl_arg, actual_arg| {
        try assignAcuiResidualRec(
            env,
            session,
            registry,
            bindings,
            tmpl_arg,
            actual_arg,
            assigned,
        );
    }
}

fn containsEqualExpr(
    theorem: *const TheoremContext,
    items: []const ExprId,
    needle: ExprId,
) bool {
    for (items) |item| {
        if (AcuiSupport.compareExprIds(theorem, item, needle) == .eq) {
            return true;
        }
    }
    return false;
}

/// Bag subtraction with explicit semantics. Without `set_semantics`,
/// multiset subtraction removing one occurrence per covered member; the
/// order of the remaining items is preserved because noncommutative
/// combiners have sequence semantics and the validating re-match rejects
/// any reordering. With `set_semantics` (idempotent combiners), covered
/// members absorb every equal occurrence. Returns null when `strict` and
/// a covered member has no occurrence in `items`. The caller owns the
/// returned list. Pub for the unit tests — end-to-end fixtures cannot
/// observe the subtraction semantics because the structural tier rescues a
/// failed view match.
pub fn subtractMembers(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    items: []const ExprId,
    covered: []const ExprId,
    set_semantics: bool,
    strict: bool,
) !?std.ArrayListUnmanaged(ExprId) {
    var residual: std.ArrayListUnmanaged(ExprId) = .empty;
    errdefer residual.deinit(allocator);
    if (set_semantics) {
        if (strict) for (covered) |member| {
            if (!containsEqualExpr(theorem, items, member)) {
                residual.deinit(allocator);
                return null;
            }
        };
        for (items) |item| {
            if (!containsEqualExpr(theorem, covered, item)) {
                try residual.append(allocator, item);
            }
        }
        return residual;
    }
    try residual.appendSlice(allocator, items);
    for (covered) |member| {
        const found = for (residual.items, 0..) |item, idx| {
            if (AcuiSupport.compareExprIds(
                theorem,
                item,
                member,
            ) == .eq) break idx;
        } else {
            if (strict) {
                residual.deinit(allocator);
                return null;
            }
            continue;
        };
        _ = residual.orderedRemove(found);
    }
    return residual;
}

fn assignAcuiResidualBag(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    registry: *RewriteRegistry,
    bindings: []const ?ExprId,
    template: TemplateExpr,
    acui: ResolvedStructuralCombiner,
    actual: ExprId,
    assigned: *bool,
) anyerror!void {
    const allocator = session.shared.allocator;
    const theorem = session.shared.theorem;
    // A holey line's bag tells no residual.
    if (theorem.containsLineHole(actual)) return;

    var leaves: std.ArrayListUnmanaged(TemplateExpr) = .empty;
    defer leaves.deinit(allocator);
    try AcuiBag.Spine.raw(acui.head_term_id).collectTemplate(allocator, template, &leaves);

    var resolved: std.ArrayListUnmanaged(ExprId) = .empty;
    defer resolved.deinit(allocator);
    var open_binder: ?usize = null;
    for (leaves.items) |leaf| switch (leaf) {
        .binder => |idx| {
            if (bindings[idx]) |expr_id| {
                try resolved.append(allocator, expr_id);
            } else {
                // Two open bag binders make the residual split ambiguous.
                if (open_binder != null) return;
                open_binder = idx;
            }
        },
        // A structured member would need matching, not residual assignment.
        .app => return,
    };
    const target_idx = open_binder orelse return;

    var support = AcuiSupport.Context.init(
        allocator,
        theorem,
        env,
        registry,
    );
    defer support.deinit();

    var goal_items: std.ArrayListUnmanaged(ExprId) = .empty;
    defer goal_items.deinit(allocator);
    try support.collectConcreteSetItems(actual, acui, &goal_items);

    var covered: std.ArrayListUnmanaged(ExprId) = .empty;
    defer covered.deinit(allocator);
    for (resolved.items) |expr_id| {
        try support.collectConcreteSetItems(expr_id, acui, &covered);
    }

    // A covered member missing from the goal makes the conclusion
    // unmatchable no matter what the open binder gets (strict subtraction).
    var residual = (try subtractMembers(
        allocator,
        theorem,
        goal_items.items,
        covered.items,
        acui.idem_id != null,
        true,
    )) orelse return;
    defer residual.deinit(allocator);
    if (residual.items.len == 0 and
        !(acui.supportsLeftUnit() and acui.supportsRightUnit()))
    {
        return;
    }
    // Goal order is kept so combiners without commutativity still line up;
    // the validating re-match canonicalizes when commutativity is available.
    const value = (try AcuiBag.Combiner.fromResolved(acui).build(theorem, residual.items)).?;
    if (try session.matchTransparent(.{ .binder = target_idx }, value)) {
        assigned.* = true;
    }
}

/// Match a view's conclusion. With no fact cited, the goal is all there is
/// to meet, and a context the view splits into shares (`G , H ⊢ c`) that
/// nothing else in its conclusion mentions says nothing about the split:
/// every split fits. Such shares stay open, a wildcard standing for their
/// bag. With facts cited, the facts fix the shares
/// (`matchViewHypsBeforeConclusion`).
fn matchViewConclusion(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    holey_bindings: ?[]?ExprId,
    ref_exprs: []const ExprId,
) !bool {
    if (ref_exprs.len == 0) if (session.shared.registry) |registry| {
        const allocator = session.shared.allocator;
        const bindings = try session.materializeOptionalBindings();
        defer allocator.free(bindings);
        var wildcards = try Wildcards.init(
            allocator,
            env,
            registry,
            view.arg_infos,
            view.concl,
            bindings,
            .open_share_bags,
        );
        defer wildcards.deinit();
        if (wildcards.count() != 0) return try matchWithWildcards(session, &wildcards, conclusion);
    };
    return switch (conclusion) {
        .concrete => |line_expr| try matchConcreteViewConclusion(
            session,
            view,
            line_expr,
        ),
        .holey => |holey| try matchHoleyViewConclusion(
            session,
            view,
            holey,
            holey_bindings,
        ),
    };
}

/// Match `wildcards.template` in a session that has the wildcards too,
/// then hand the bindings back to `session`.
fn matchWithWildcards(
    session: *DefOps.RuleMatchSession,
    wildcards: *const Wildcards,
    conclusion: ViewConclusion,
) !bool {
    const allocator = session.shared.allocator;
    var state = try session.saveSeedState();
    defer state.deinit(allocator);
    try state.resizeBindings(allocator, wildcards.args.len);
    var wide = try DefOps.RuleMatchSession.initFromSeedState(
        session.shared,
        wildcards.args,
        &state,
    );
    defer wide.deinit();
    const matched = switch (conclusion) {
        .concrete => |expr| try wide.matchModuloRewrites(wildcards.template, expr),
        .holey => |expr| try matchHoley(&wide, wildcards.template, expr),
    };
    if (!matched) return false;
    var out = try wide.saveSeedState();
    defer out.deinit(allocator);
    try wildcards.narrow(allocator, session.shared.theorem, &out);
    try session.restoreFromSeedState(&out);
    return true;
}

fn matchViewAgainstConclusionDebug(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ?ViewConclusion,
    holey_bindings: ?[]?ExprId,
    ref_exprs: []const ExprId,
) !void {
    var initial_state: ?DefOps.MatchSeedState = null;
    defer if (initial_state) |*state| {
        state.deinit(session.shared.allocator);
    };
    if (conclusion != null and ref_exprs.len != 0) {
        initial_state = try session.saveSeedState();
    }

    if (conclusion) |actual_conclusion| {
        if (!try matchViewConclusionDebug(
            allocator,
            theorem,
            env,
            session,
            view,
            actual_conclusion,
            holey_bindings,
            ref_exprs,
        )) {
            const state = initial_state orelse {
                return error.ViewConclusionMismatch;
            };
            ViewTrace.printMessage(
                "conclusion match failed; retrying hypotheses first",
                .{},
            );
            try session.restoreFromSeedState(&state);
            {
                const restored_bindings =
                    try session.materializeOptionalBindings();
                defer allocator.free(restored_bindings);
                const restored_seeds = try session.resolveBindingSeeds();
                defer allocator.free(restored_seeds);
                try ViewTrace.printViewBindings(
                    allocator,
                    theorem,
                    env,
                    view.arg_names,
                    "after retry restore",
                    restored_bindings,
                    restored_seeds,
                );
            }
            if (try matchViewHypsBeforeConclusion(
                env,
                session,
                view,
                actual_conclusion,
                ref_exprs,
                true,
            )) return;
            return error.ViewConclusionMismatch;
        }
    } else {
        ViewTrace.printMessage(
            "view conclusion skipped for implicit application",
            .{},
        );
    }

    matchViewHypsAgainstConcreteExprsDebug(
        allocator,
        theorem,
        env,
        session,
        view,
        ref_exprs,
        "initial hypothesis match",
    ) catch |err| {
        if (err != error.ViewHypothesisMismatch) return err;
        const state = initial_state orelse return err;
        ViewTrace.printMessage(
            "hypothesis match failed; retrying hypotheses before conclusion",
            .{},
        );
        try session.restoreFromSeedState(&state);
        const actual_conclusion = conclusion orelse return err;
        if (try matchViewHypsBeforeConclusion(
            env,
            session,
            view,
            actual_conclusion,
            ref_exprs,
            true,
        )) return;
        return err;
    };
}

fn matchViewConclusionDebug(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    holey_bindings: ?[]?ExprId,
    ref_exprs: []const ExprId,
) !bool {
    const matched = try matchViewConclusion(env, session, view, conclusion, holey_bindings, ref_exprs);
    switch (conclusion) {
        .concrete => |line_expr| {
            const concl_text = try ViewTrace.formatExpr(allocator, theorem, env, line_expr);
            defer allocator.free(concl_text);
            if (matched) {
                ViewTrace.printMessage("view conclusion matched: {s}", .{concl_text});
            } else {
                ViewTrace.printMessage("view conclusion mismatch: {s}", .{concl_text});
            }
        },
        .holey => if (matched) {
            ViewTrace.printMessage("view conclusion matched holey assertion", .{});
        } else {
            ViewTrace.printMessage("view conclusion mismatch with holey assertion", .{});
        },
    }
    return matched;
}

fn matchConcreteViewConclusion(
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    line_expr: ExprId,
) !bool {
    return try session.matchModuloRewrites(view.concl, line_expr);
}

/// Match a view conclusion against a holey line, its line holes matching
/// anything. A bare view binder facing the line stays unbound: its holey
/// value goes to `holey_bindings` for @abstract.
fn matchHoleyViewConclusion(
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    holey: ExprId,
    holey_bindings: ?[]?ExprId,
) !bool {
    if (view.concl == .binder and session.shared.theorem.containsLineHole(holey)) {
        if (holey_bindings) |bindings| {
            bindings[view.concl.binder] = holey;
        }
        return true;
    }

    return try matchHoley(session, view.concl, holey);
}

/// Match `template` against `holey`, its line holes matching anything.
fn matchHoley(
    session: *DefOps.RuleMatchSession,
    template: TemplateExpr,
    holey: ExprId,
) !bool {
    const saved = session.shared.holes_match_anything;
    session.shared.holes_match_anything = true;
    defer session.shared.holes_match_anything = saved;
    var comparison = try session.beginNormalizedComparison(template, holey);
    defer comparison.deinit();
    return try comparison.finish(
        comparison.expected_expr,
        comparison.actual_expr,
    );
}

/// Whether `template` can meet `goal` with the binders `bindings` fixes
/// taking those values. An open binder matches whatever it faces, the same
/// thing at each occurrence, and a bag or @rewrite redex mentioning one
/// matches any part of the goal: only what is fixed is compared.
pub fn templateMeetsLeavingOpen(
    allocator: std.mem.Allocator,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    arg_infos: []const ArgInfo,
    template: TemplateExpr,
    bindings: []const ?ExprId,
    goal: ExprId,
) !bool {
    var wildcards = try Wildcards.init(allocator, env, registry, arg_infos, template, bindings, .open_parts);
    defer wildcards.deinit();
    const seeds = try allocator.alloc(DefOps.BindingSeed, wildcards.args.len);
    defer allocator.free(seeds);
    @memset(seeds, .none);
    for (bindings, seeds[0..bindings.len]) |binding, *seed| {
        if (binding) |expr| seed.* = .{ .exact = expr };
    }
    var def_ops = DefOps.Context.initWithRegistry(allocator, theorem, env, registry);
    defer def_ops.deinit();
    var session = try def_ops.beginRuleMatch(wildcards.args, seeds);
    defer session.deinit();
    if (theorem.containsLineHole(goal)) return try matchHoley(&session, wildcards.template, goal);
    return try session.matchModuloRewrites(wildcards.template, goal);
}

fn applyHoleyDerivedBindings(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    view: *const ViewDecl,
    holey_bindings: []const ?ExprId,
    view_bindings: []?ExprId,
) !void {
    for (view.derived_bindings) |binding| {
        const abstract = switch (binding) {
            .abstract => |value| value,
            .recover => |recover| {
                try recoverFromHoleySource(theorem, env, registry, recover, holey_bindings, view_bindings);
                continue;
            },
        };
        if (view_bindings[abstract.target_view_idx] != null) continue;
        const right_holey =
            holey_bindings[abstract.right_view_idx] orelse continue;
        const left_expr = view_bindings[abstract.left_view_idx] orelse {
            continue;
        };
        const hole_expr = view_bindings[abstract.hole_view_idx] orelse {
            continue;
        };
        var walk = (try DerivedBindings.PlugWalk.init(
            theorem,
            env,
            abstract,
            view_bindings,
            hole_expr,
        )) orelse continue;
        defer walk.deinit();
        const candidate = abstractContextHoley(
            &walk,
            env,
            left_expr,
            right_holey,
        ) catch |err| switch (err) {
            error.AbstractStructureMismatch => continue,
            else => return err,
        };
        if (!walk.found_plug) continue;
        _ = try walk.commit(view_bindings, candidate);
    }
}

/// The holey part of the line each binder of `template` faces, where the
/// two have the same shape down to it: what @recover and @abstract read a
/// target off when the view match left the binder unbound.
fn recordHoleyParts(
    theorem: *const TheoremContext,
    template: TemplateExpr,
    actual: ExprId,
    holey_bindings: []?ExprId,
) void {
    if (!theorem.containsLineHole(actual)) return;
    switch (template) {
        .binder => |idx| {
            if (holey_bindings[idx] == null) holey_bindings[idx] = actual;
        },
        .app => |app| {
            const actual_app = switch (theorem.interner.node(actual).*) {
                .app => |value| value,
                else => return,
            };
            if (actual_app.term_id != app.term_id or actual_app.args.len != app.args.len) return;
            for (app.args, actual_app.args) |arg, actual_arg| {
                recordHoleyParts(theorem, arg, actual_arg, holey_bindings);
            }
        },
    }
}

/// @recover from a source the line gives with holes: the target is read
/// off its visible parts only (`DerivedBindings.concreteRecoverCandidate`,
/// where a hole tells nothing). Bound only when that reading is hole-free;
/// otherwise the derived passes see the target unbound, as before.
fn recoverFromHoleySource(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    recover: RecoverDecl,
    holey_bindings: []const ?ExprId,
    view_bindings: []?ExprId,
) !void {
    if (view_bindings[recover.target_view_idx] != null) return;
    const source = holey_bindings[recover.source_view_idx] orelse return;
    const pattern = view_bindings[recover.pattern_view_idx] orelse return;
    const hole = view_bindings[recover.hole_view_idx] orelse return;
    const candidate = DerivedBindings.concreteRecoverCandidate(
        theorem,
        env,
        registry,
        source,
        pattern,
        hole,
        recover.target_sort_name,
        false,
    ) catch |err| {
        if (DerivedBindings.isDerivedBindingFailure(err)) return;
        return err;
    };
    switch (candidate) {
        .found => |value| if (!theorem.containsLineHole(value)) {
            view_bindings[recover.target_view_idx] = value;
        },
        .none, .vacuous => {},
    }
}

/// The @abstract context of `left_expr` against the holey right side: a
/// line hole matches a subterm of its sort, and a hole of the right plug's
/// sort may be a plug site.
fn abstractContextHoley(
    walk: *DerivedBindings.PlugWalk,
    env: *const GlobalEnv,
    left_expr: ExprId,
    right: ExprId,
) !ExprId {
    const theorem = walk.theorem;
    if (lineHoleSort(theorem, right) != null) {
        // A hole of the right plug's sort, at the sort the plugs meet the
        // hole, is a plug site for the bare form.
        if (walk.abstract.left_plug.bareBinder()) |left_idx| {
            if (walk.abstract.right_plug.bareBinder()) |right_idx| {
                const frame = walk.frame;
                if (DerivedBindings.peelLift(
                    theorem,
                    left_expr,
                    frame.left_lift,
                ) == walk.bindings[left_idx].? and
                    try holeyMatchesConcrete(
                        theorem,
                        env,
                        right,
                        try DerivedBindings.liftExpr(
                            theorem,
                            walk.bindings[right_idx].?,
                            frame.right_lift,
                        ),
                    ))
                {
                    walk.found_plug = true;
                    return frame.hole_expr;
                }
            }
        }
        if (!try holeyMatchesConcrete(theorem, env, right, left_expr)) {
            return error.AbstractStructureMismatch;
        }
        return left_expr;
    }

    if (!theorem.containsLineHole(right)) {
        if (walk.identityFirst() and left_expr == right) return left_expr;
        if (walk.trySite(left_expr, right)) return walk.frame.hole_expr;
    }

    const left_node = theorem.interner.node(left_expr);
    return switch (left_node.*) {
        .variable, .placeholder => blk: {
            if (!try holeyMatchesConcrete(theorem, env, right, left_expr)) {
                return error.AbstractStructureMismatch;
            }
            break :blk left_expr;
        },
        .app => |left_app| blk: {
            const right_app = switch (theorem.interner.node(right).*) {
                .app => |app| app,
                .variable, .placeholder => return error.AbstractStructureMismatch,
            };
            if (left_app.term_id != right_app.term_id) {
                return error.AbstractStructureMismatch;
            }
            if (left_app.args.len != right_app.args.len) {
                return error.AbstractStructureMismatch;
            }
            const args = try theorem.allocator.alloc(ExprId, left_app.args.len);
            errdefer theorem.allocator.free(args);
            for (left_app.args, right_app.args, 0..) |
                left_arg,
                right_arg,
                idx,
            | {
                args[idx] = try abstractContextHoley(
                    walk,
                    env,
                    left_arg,
                    right_arg,
                );
            }
            break :blk try theorem.interner.internAppOwned(
                left_app.term_id,
                args,
            );
        },
    };
}

/// The sort of `expr` when it is a line hole.
fn lineHoleSort(theorem: *const TheoremContext, expr: ExprId) ?[]const u8 {
    const idx = switch (theorem.interner.node(expr).*) {
        .placeholder => |idx| idx,
        .variable, .app => return null,
    };
    const info = theorem.placeholderInfo(idx) orelse return null;
    return if (info.line_hole) info.sort_name else null;
}

/// True when `holey` can stand for `expr_id`: a line hole of its sort, or
/// `expr_id` itself.
fn holeyMatchesConcrete(
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    holey: ExprId,
    expr_id: ExprId,
) !bool {
    if (lineHoleSort(theorem, holey)) |hole_sort| {
        const info = try BindingValidation.exprInfo(
            env,
            theorem,
            expr_id,
        );
        return std.mem.eql(u8, hole_sort, info.sort_name);
    }
    return holey == expr_id;
}

fn matchViewHypsAgainstConcreteExprs(
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    ref_exprs: []const ExprId,
) !void {
    for (view.hyps, ref_exprs) |hyp_template, ref_expr| {
        if (!try session.matchModuloRewrites(
            hyp_template,
            ref_expr,
        )) {
            return error.ViewHypothesisMismatch;
        }
    }
}

const AcuiBagPair = struct {
    template: TemplateExpr,
    actual: ExprId,
    acui: ResolvedStructuralCombiner,
};

/// Descend template and concrete expression in lockstep and return the
/// first @acui-headed template subtree with its concrete counterpart.
fn findAcuiBagPair(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    registry: *RewriteRegistry,
    template: TemplateExpr,
    actual: ExprId,
) anyerror!?AcuiBagPair {
    const app = switch (template) {
        .app => |app| app,
        .binder => return null,
    };
    if (try registry.resolveStructuralCombiner(env, app.term_id)) |acui| {
        return .{ .template = template, .actual = actual, .acui = acui };
    }
    const theorem = session.shared.theorem;
    const actual_app = switch (theorem.interner.node(actual).*) {
        .app => |value| value,
        else => return null,
    };
    if (actual_app.term_id != app.term_id or
        actual_app.args.len != app.args.len)
    {
        return null;
    }
    for (app.args, actual_app.args) |tmpl_arg, actual_arg| {
        if (try findAcuiBagPair(
            env,
            session,
            registry,
            tmpl_arg,
            actual_arg,
        )) |pair| {
            return pair;
        }
    }
    return null;
}

/// A recognized recover-source context split awaiting trial resolution:
/// the hypothesis bag's members are the already-bound binders, at most one
/// open rest binder, and exactly one open recover-source slot (a bare
/// binder or a single coercion around one).
const SplitPlan = struct {
    bag: AcuiBagPair,
    src_leaf: TemplateExpr,
    recover: RecoverDecl,
    rest_idx: ?usize,
    /// Concrete bag members minus one occurrence per bound member — the
    /// pool split between the source slot and the rest binder.
    pool: []ExprId,
    /// Pool members shaped to fill the source slot.
    candidates: []ExprId,

    fn deinit(self: *SplitPlan, allocator: std.mem.Allocator) void {
        allocator.free(self.pool);
        allocator.free(self.candidates);
    }
};

/// Recognize a recover-source context split in a view hypothesis.
///
/// A view hypothesis like `h , q ⊢ c` is matched positionally, but the
/// `@recover a q p x` annotation fixes what `q` means independent of
/// position, so the positional pairing is not a correct implementation of
/// the hypothesis' semantics. Returns the candidate pool for the source
/// slot, or null for any other bag shape — those stay with the ordinary
/// positional match.
fn planRecoverSourceSplit(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    hyp_template: TemplateExpr,
    ref_expr: ExprId,
) !?SplitPlan {
    const registry = session.shared.registry orelse return null;
    const theorem = session.shared.theorem;
    const allocator = session.shared.allocator;

    const bag = try findAcuiBagPair(
        env,
        session,
        registry,
        hyp_template,
        ref_expr,
    ) orelse return null;

    const bindings = try session.materializeOptionalBindings();
    defer allocator.free(bindings);

    var leaves: std.ArrayListUnmanaged(TemplateExpr) = .empty;
    defer leaves.deinit(allocator);
    try AcuiBag.Spine.raw(bag.acui.head_term_id).collectTemplate(allocator, bag.template, &leaves);

    var ground: std.ArrayListUnmanaged(ExprId) = .empty;
    defer ground.deinit(allocator);
    var rest_idx: ?usize = null;
    var source_leaf: ?TemplateExpr = null;
    var source_view_idx: ?usize = null;
    for (leaves.items) |leaf| switch (leaf) {
        .binder => |idx| {
            if (bindings[idx]) |expr_id| {
                try ground.append(allocator, expr_id);
            } else if (findRecoverDeclForSource(view, idx) != null) {
                if (source_leaf != null) return null;
                source_leaf = leaf;
                source_view_idx = idx;
            } else {
                if (rest_idx != null) return null;
                rest_idx = idx;
            }
        },
        .app => |app| {
            if (app.args.len != 1 or !env.isCoercionTerm(app.term_id)) {
                return null;
            }
            const inner = app.args[0];
            const idx = switch (inner) {
                .binder => |value| value,
                .app => return null,
            };
            if (bindings[idx] != null or
                findRecoverDeclForSource(view, idx) == null)
            {
                return null;
            }
            if (source_leaf != null) return null;
            source_leaf = leaf;
            source_view_idx = idx;
        },
    };
    const src_leaf = source_leaf orelse return null;
    const src_idx = source_view_idx orelse return null;
    const recover = findRecoverDeclForSource(view, src_idx) orelse return null;

    var support = AcuiSupport.Context.init(allocator, theorem, env, registry);
    defer support.deinit();

    var members: std.ArrayListUnmanaged(ExprId) = .empty;
    defer members.deinit(allocator);
    try support.collectConcreteSetItems(bag.actual, bag.acui, &members);

    var covered: std.ArrayListUnmanaged(ExprId) = .empty;
    defer covered.deinit(allocator);
    for (ground.items) |ground_expr| {
        try support.collectConcreteSetItems(ground_expr, bag.acui, &covered);
    }
    var pool = (try subtractMembers(
        allocator,
        theorem,
        members.items,
        covered.items,
        false,
        true,
    )) orelse return null;
    errdefer pool.deinit(allocator);

    var candidates: std.ArrayListUnmanaged(ExprId) = .empty;
    errdefer candidates.deinit(allocator);
    for (pool.items) |member| {
        if (sourceValueOfMember(theorem, src_leaf, member) != null) {
            try candidates.append(allocator, member);
        }
    }
    if (candidates.items.len == 0) {
        pool.deinit(allocator);
        candidates.deinit(allocator);
        return null;
    }
    const pool_slice = try pool.toOwnedSlice(allocator);
    errdefer allocator.free(pool_slice);
    const candidate_slice = try candidates.toOwnedSlice(allocator);
    return .{
        .bag = bag,
        .src_leaf = src_leaf,
        .recover = recover,
        .rest_idx = rest_idx,
        .pool = pool_slice,
        .candidates = candidate_slice,
    };
}

/// Resolve a recover-source split by trial: evaluate each candidate under
/// a saved match state — seed it, then run the remaining hypotheses, the
/// conclusion, and the recover-pattern acceptance check to completion —
/// and commit only a unique survivor. Several materially different
/// survivors, or none, leave the match state untouched (null) and the
/// caller falls back to the positional match. Returns the committed match
/// result otherwise.
fn trialSplitCandidates(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    ref_exprs: []const ExprId,
    hyp_idx: usize,
    plan: *const SplitPlan,
    trace: bool,
) anyerror!?bool {
    const allocator = session.shared.allocator;
    const theorem = session.shared.theorem;

    var state = try session.saveSeedState();
    defer state.deinit(allocator);

    var survivor: ?ExprId = null;
    for (plan.candidates) |member| {
        const ok = trialCandidate(
            env,
            session,
            view,
            conclusion,
            ref_exprs,
            hyp_idx,
            plan,
            member,
        ) catch |err| {
            // Operational errors abort the search, but the trial's partial
            // seeds must still not outlive it.
            try session.restoreFromSeedState(&state);
            return err;
        };
        try session.restoreFromSeedState(&state);
        if (!ok) continue;
        if (survivor) |previous| {
            if (AcuiSupport.compareExprIds(
                theorem,
                previous,
                member,
            ) != .eq) {
                if (trace) {
                    ViewTrace.printMessage(
                        "recover-source split ambiguous; " ++
                            "leaving to the positional match",
                        .{},
                    );
                }
                return null;
            }
            continue;
        }
        survivor = member;
    }
    const member = survivor orelse return null;
    if (trace) {
        ViewTrace.printMessage(
            "committing unique recover-source split candidate",
            .{},
        );
    }
    if (!try seedSplitCandidate(session, plan, member)) {
        // The survivor validated under this same state, so replay cannot
        // fail; restore anyway so a partial seed never escapes.
        try session.restoreFromSeedState(&state);
        return null;
    }
    if (!try matchHypRef(
        env,
        session,
        view.hyps[hyp_idx],
        ref_exprs[hyp_idx],
        hyp_idx,
        trace,
    )) {
        return false;
    }
    return try matchHypsThenConclusion(
        env,
        session,
        view,
        conclusion,
        ref_exprs,
        hyp_idx + 1,
        trace,
    );
}

fn trialCandidate(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    conclusion: ViewConclusion,
    ref_exprs: []const ExprId,
    hyp_idx: usize,
    plan: *const SplitPlan,
    member: ExprId,
) anyerror!bool {
    if (!try seedSplitCandidate(session, plan, member)) return false;
    if (!try matchHypRef(
        env,
        session,
        view.hyps[hyp_idx],
        ref_exprs[hyp_idx],
        hyp_idx,
        false,
    )) {
        return false;
    }
    if (!try matchHypsThenConclusion(
        env,
        session,
        view,
        conclusion,
        ref_exprs,
        hyp_idx + 1,
        false,
    )) {
        return false;
    }
    return try recoverAcceptsSource(env, session, plan, member);
}

/// Seed one candidate: the source slot takes `member`, and the rest binder
/// (when present) takes the remaining pool members in pool order. Callers
/// run this under a saved match state so a partial seed never outlives the
/// trial.
fn seedSplitCandidate(
    session: *DefOps.RuleMatchSession,
    plan: *const SplitPlan,
    member: ExprId,
) !bool {
    if (!try session.matchTransparent(plan.src_leaf, member)) return false;
    const rest_binder = plan.rest_idx orelse return true;
    const theorem = session.shared.theorem;
    const allocator = session.shared.allocator;
    var remaining = (try subtractMembers(
        allocator,
        theorem,
        plan.pool,
        &.{member},
        false,
        true,
    )) orelse return false;
    defer remaining.deinit(allocator);
    const combiner = AcuiBag.Combiner.fromResolved(plan.bag.acui);
    const rest_value = (try combiner.build(theorem, remaining.items)).?;
    return try session.matchTransparent(.{ .binder = rest_binder }, rest_value);
}

/// A trial candidate must also satisfy the recover declaration when its
/// pattern and hole are concretely determined after the trial match —
/// judged by the same concrete acceptance relation the derived-binding
/// pass applies after commit. An undetermined pattern or hole cannot veto.
fn recoverAcceptsSource(
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    plan: *const SplitPlan,
    member: ExprId,
) !bool {
    const registry = session.shared.registry orelse return true;
    const theorem = session.shared.theorem;
    const allocator = session.shared.allocator;
    const bindings = try session.materializeOptionalBindings();
    defer allocator.free(bindings);
    const pattern_expr = bindings[plan.recover.pattern_view_idx] orelse
        return true;
    const hole_expr = bindings[plan.recover.hole_view_idx] orelse return true;
    const source_value = sourceValueOfMember(
        theorem,
        plan.src_leaf,
        member,
    ) orelse return false;
    const accepted = DerivedBindings.concreteRecoverCandidate(
        theorem,
        env,
        registry,
        source_value,
        pattern_expr,
        hole_expr,
        plan.recover.target_sort_name,
        false,
    ) catch |err| switch (err) {
        // A conflict — the pattern maps one hole to two different values in
        // THIS member — is a property of the candidate, not of the whole
        // split: reject the candidate and keep trying the others.
        error.RecoverConflict => return false,
        else => return err,
    };
    return switch (accepted) {
        .none => false,
        .vacuous => true,
        // A target the conclusion or another premise already bound must be
        // what this member shows, as the final check demands
        // (`checkRecoverBinding`).
        .found => |candidate| {
            const target = bindings[plan.recover.target_view_idx] orelse return true;
            if (theorem.containsPlaceholder(target)) return true;
            return try DerivedBindings.recoverReadsBackAt(
                theorem,
                env,
                registry,
                candidate,
                target,
            );
        },
    };
}

fn findRecoverDeclForSource(
    view: *const ViewDecl,
    source_view_idx: usize,
) ?RecoverDecl {
    for (view.derived_bindings) |binding| {
        switch (binding) {
            .recover => |recover| {
                if (recover.source_view_idx == source_view_idx) {
                    return recover;
                }
            },
            .abstract => {},
        }
    }
    return null;
}

/// The recover-source value a concrete bag member would give the source
/// slot: the member itself for a bare-binder slot, or the coercion argument
/// when the slot is a single coercion around the binder (`hyp q`) and the
/// member carries the same coercion head. Null when the member cannot fill
/// the slot.
fn sourceValueOfMember(
    theorem: *const TheoremContext,
    source_leaf: TemplateExpr,
    member: ExprId,
) ?ExprId {
    switch (source_leaf) {
        .binder => return member,
        .app => |leaf_app| {
            const member_app = switch (theorem.interner.node(member).*) {
                .app => |value| value,
                else => return null,
            };
            if (member_app.term_id != leaf_app.term_id or
                member_app.args.len != 1)
            {
                return null;
            }
            return member_app.args[0];
        },
    }
}

fn matchViewHypsAgainstConcreteExprsDebug(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    env: *const GlobalEnv,
    session: *DefOps.RuleMatchSession,
    view: *const ViewDecl,
    ref_exprs: []const ExprId,
    phase: []const u8,
) !void {
    for (view.hyps, ref_exprs, 0..) |hyp_template, ref_expr, hyp_idx| {
        const ref_text = try ViewTrace.formatExpr(
            allocator,
            theorem,
            env,
            ref_expr,
        );
        defer allocator.free(ref_text);
        if (try session.matchModuloRewrites(hyp_template, ref_expr)) {
            ViewTrace.printMessage(
                "{s}: hyp {d} matched: {s}",
                .{ phase, hyp_idx, ref_text },
            );
            continue;
        }
        ViewTrace.printMessage(
            "{s}: hyp {d} mismatch: {s}",
            .{ phase, hyp_idx, ref_text },
        );
        return error.ViewHypothesisMismatch;
    }
}

fn parseViewSignature(
    allocator: std.mem.Allocator,
    parser: *const MM0Parser,
    text: []const u8,
) !ViewSignature {
    const trimmed = std.mem.trimEnd(u8, text, " \t\r\n;");
    const wrapped = try std.fmt.allocPrint(
        allocator,
        "axiom __view {s};",
        .{trimmed},
    );
    // The annotation sits in a comment, where a tab is legal MM0, but the
    // statement parser rejects one.
    std.mem.replaceScalar(u8, wrapped, '\t', ' ');
    std.mem.replaceScalar(u8, wrapped, '\r', ' ');

    var view_parser = MM0Parser.init(wrapped, allocator);
    cloneParserEnv(&view_parser, parser);

    const stmt = try view_parser.next() orelse return error.InvalidViewAnnotation;
    // Text after the statement other than comments is an error, not another
    // statement: parsing one would declare into the maps the view parser
    // shares with `parser`.
    var rest: []const u8 = wrapped[view_parser.core.pos..];
    while (true) {
        rest = std.mem.trimStart(u8, rest, " \n");
        if (!std.mem.startsWith(u8, rest, "--")) break;
        rest = rest[std.mem.indexOfScalar(u8, rest, '\n') orelse rest.len ..];
    }
    if (rest.len != 0) return error.InvalidViewAnnotation;

    const assertion = switch (stmt) {
        .assertion => |value| value,
        else => return error.InvalidViewAnnotation,
    };
    return .{
        .arg_names = assertion.arg_names,
        .arg_infos = assertion.args,
        .arg_exprs = assertion.arg_exprs,
        .hyps = assertion.hyps,
        .concl = assertion.concl,
    };
}

/// Parse the math text of an annotation (`$ … $` without the delimiters) in
/// the scope of a declaration's binders.
pub fn parseAnnotationMath(
    allocator: std.mem.Allocator,
    parser: *const MM0Parser,
    arg_names: []const ?[]const u8,
    arg_exprs: []const *const Expr,
    math: []const u8,
) !*const Expr {
    var vars = std.StringHashMap(*const Expr).init(allocator);
    defer vars.deinit();
    for (arg_names, arg_exprs) |maybe_name, expr| {
        if (maybe_name) |name| try vars.put(name, expr);
    }
    var math_parser = MM0Parser.init("", allocator);
    cloneParserEnv(&math_parser, parser);
    return math_parser.parseMathText(math, &vars);
}

fn cloneParserEnv(dst: *MM0Parser, src: *const MM0Parser) void {
    dst.core.sort_names = src.core.sort_names;
    dst.core.term_names = src.core.term_names;
    dst.core.sort_infos = src.core.sort_infos;
    dst.core.terms = src.core.terms;
    dst.core.prefix_notations = src.core.prefix_notations;
    dst.core.infix_notations = src.core.infix_notations;
    dst.core.formula_markers = src.core.formula_markers;
    dst.core.token_precs = src.core.token_precs;
    dst.core.infix_assoc = src.core.infix_assoc;
    dst.core.leading_tokens = src.core.leading_tokens;
    dst.core.infixy_tokens = src.core.infixy_tokens;
    dst.core.coercion_table = src.core.coercion_table;
    dst.core.left_delims = src.core.left_delims;
    dst.core.right_delims = src.core.right_delims;
}

fn parseRecoverAnnotation(
    text: []const u8,
    sig: ViewSignature,
    binder_map: []const ?usize,
    env: *const GlobalEnv,
) !RecoverDecl {
    var it = std.mem.tokenizeAny(
        u8,
        std.mem.trimEnd(u8, text, " \t\r\n;"),
        " \t\r\n",
    );
    const target_name = it.next() orelse return error.InvalidRecoverAnnotation;
    const source_name = it.next() orelse return error.InvalidRecoverAnnotation;
    const pattern_name = it.next() orelse return error.InvalidRecoverAnnotation;
    const hole_name = it.next() orelse return error.InvalidRecoverAnnotation;
    if (it.next() != null) return error.InvalidRecoverAnnotation;

    const target_view_idx = findViewBinderIndex(sig, target_name) orelse {
        return error.UnknownRecoverBinder;
    };
    const source_view_idx = findViewBinderIndex(sig, source_name) orelse {
        return error.UnknownRecoverBinder;
    };
    const pattern_view_idx = findViewBinderIndex(sig, pattern_name) orelse {
        return error.UnknownRecoverBinder;
    };
    const hole_view_idx = findViewBinderIndex(sig, hole_name) orelse {
        return error.UnknownRecoverBinder;
    };

    if (binder_map[target_view_idx] == null) {
        return error.RecoverTargetNotRuleBinder;
    }
    // Cross-sort recovery is allowed when the two sorts meet in the
    // coercion graph: the walk then treats a coercion chain around the
    // hole as the recovery site and re-sorts the source subtree.
    if (!env.sortsShareCoercionTarget(
        sig.arg_infos[target_view_idx].sort_name,
        sig.arg_infos[hole_view_idx].sort_name,
    )) {
        return error.RecoverSortMismatch;
    }

    return .{
        .target_view_idx = target_view_idx,
        .source_view_idx = source_view_idx,
        .pattern_view_idx = pattern_view_idx,
        .hole_view_idx = hole_view_idx,
        .target_sort_name = sig.arg_infos[target_view_idx].sort_name,
        .target_may_hold_hole = !sig.arg_infos[hole_view_idx].bound or
            (sig.arg_infos[target_view_idx].deps &
                sig.arg_infos[hole_view_idx].deps) != 0,
    };
}

fn parseAbstractAnnotation(
    allocator: std.mem.Allocator,
    parser: *const MM0Parser,
    text: []const u8,
    sig: ViewSignature,
    binder_map: []const ?usize,
    env: *const GlobalEnv,
) !AbstractDecl {
    var it = AbstractTokenizer{
        .text = std.mem.trimEnd(u8, text, " \t\r\n;"),
    };
    const target_name = it.next() orelse return error.InvalidAbstractAnnotation;
    const left_name = it.next() orelse return error.InvalidAbstractAnnotation;
    const right_name = it.next() orelse return error.InvalidAbstractAnnotation;
    const hole_name = it.next() orelse return error.InvalidAbstractAnnotation;
    const left_plug_token = it.next() orelse return error.InvalidAbstractAnnotation;
    const right_plug_token = it.next() orelse return error.InvalidAbstractAnnotation;
    if (it.next() != null) return error.InvalidAbstractAnnotation;
    for ([_][]const u8{ target_name, left_name, right_name, hole_name }) |name| {
        if (name[0] == '$') return error.InvalidAbstractAnnotation;
    }

    const target_view_idx = findViewBinderIndex(sig, target_name) orelse {
        return error.UnknownAbstractBinder;
    };
    const left_view_idx = findViewBinderIndex(sig, left_name) orelse {
        return error.UnknownAbstractBinder;
    };
    const right_view_idx = findViewBinderIndex(sig, right_name) orelse {
        return error.UnknownAbstractBinder;
    };
    const hole_view_idx = findViewBinderIndex(sig, hole_name) orelse {
        return error.UnknownAbstractBinder;
    };
    const left_plug = try parseAbstractPlug(
        allocator,
        parser,
        left_plug_token,
        sig,
        env,
    );
    const right_plug = try parseAbstractPlug(
        allocator,
        parser,
        right_plug_token,
        sig,
        env,
    );

    if (binder_map[target_view_idx] == null) {
        return error.AbstractTargetNotRuleBinder;
    }
    // Cross-sort plugs are allowed when the sorts meet in the coercion
    // graph: the walk then wraps the hole in the coercion route up to the
    // plugs' sort before substituting it at plug sites.
    if (!env.sortsShareCoercionTarget(
        sig.arg_infos[hole_view_idx].sort_name,
        left_plug.sort_name,
    ) or !env.sortsShareCoercionTarget(
        sig.arg_infos[hole_view_idx].sort_name,
        right_plug.sort_name,
    )) {
        return error.AbstractPlugSortMismatch;
    }

    return .{
        .target_view_idx = target_view_idx,
        .left_view_idx = left_view_idx,
        .right_view_idx = right_view_idx,
        .hole_view_idx = hole_view_idx,
        .left_plug = left_plug,
        .right_plug = right_plug,
    };
}

/// Splits an `@abstract` line into binder names and `$ … $` patterns.
const AbstractTokenizer = struct {
    text: []const u8,
    pos: usize = 0,

    fn next(self: *AbstractTokenizer) ?[]const u8 {
        while (self.pos < self.text.len and
            std.ascii.isWhitespace(self.text[self.pos])) self.pos += 1;
        if (self.pos >= self.text.len) return null;
        const start = self.pos;
        if (self.text[start] == '$') {
            const close = std.mem.indexOfScalarPos(
                u8,
                self.text,
                start + 1,
                '$',
            ) orelse self.text.len - 1;
            self.pos = close + 1;
            return self.text[start..self.pos];
        }
        while (self.pos < self.text.len and
            !std.ascii.isWhitespace(self.text[self.pos])) self.pos += 1;
        return self.text[start..self.pos];
    }
};

/// A plug slot: a bare view-binder name, or a `$ … $` pattern parsed in the
/// view signature's scope.
fn parseAbstractPlug(
    allocator: std.mem.Allocator,
    parser: *const MM0Parser,
    token: []const u8,
    sig: ViewSignature,
    env: *const GlobalEnv,
) !AbstractPlug {
    if (token[0] != '$') {
        const idx = findViewBinderIndex(sig, token) orelse {
            return error.UnknownAbstractBinder;
        };
        return .{
            .template = .{ .binder = idx },
            .pattern = false,
            .sort_name = sig.arg_infos[idx].sort_name,
        };
    }
    if (token.len < 2 or token[token.len - 1] != '$') {
        return error.InvalidAbstractAnnotation;
    }

    const expr = parseAnnotationMath(
        allocator,
        parser,
        sig.arg_names,
        sig.arg_exprs,
        token[1 .. token.len - 1],
    ) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.UnknownMathToken => return error.UnknownAbstractBinder,
        else => return error.InvalidAbstractAnnotation,
    };
    const template = TemplateExpr.fromExpr(
        allocator,
        expr,
        sig.arg_exprs,
    ) catch return error.InvalidAbstractAnnotation;
    return .{
        .template = template,
        .pattern = true,
        .sort_name = try surfaceSortName(env, sig, expr),
    };
}

fn surfaceSortName(
    env: *const GlobalEnv,
    sig: ViewSignature,
    expr: *const Expr,
) ![]const u8 {
    switch (expr.*) {
        .term => |term| {
            if (term.id >= env.terms.items.len) {
                return error.InvalidAbstractAnnotation;
            }
            return env.terms.items[term.id].ret_sort_name;
        },
        .variable => {
            for (sig.arg_exprs, 0..) |binder, idx| {
                if (binder == expr) return sig.arg_infos[idx].sort_name;
            }
            return error.UnknownAbstractBinder;
        },
        .hole => return error.InvalidAbstractAnnotation,
    }
}

fn findViewBinderIndex(sig: ViewSignature, name: []const u8) ?usize {
    for (sig.arg_names, 0..) |arg_name, idx| {
        if (arg_name) |actual_name| {
            if (std.mem.eql(u8, actual_name, name)) return idx;
        }
    }
    return null;
}
