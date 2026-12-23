const std = @import("std");
const ExprId = @import("../expr.zig").ExprId;
const ExprNode = @import("../expr.zig").ExprNode;
const TheoremContext = @import("../expr.zig").TheoremContext;
const TemplateExpr = @import("../rules.zig").TemplateExpr;
const GlobalEnv = @import("../env.zig").GlobalEnv;
const ArgInfo = @import("../parse_recovery.zig").ArgInfo;
const MirrorSupport = @import("./mirror_support.zig");
const Types = @import("./types.zig");
const MatchState = @import("./match_state.zig");
const SharedContext = @import("./shared_context.zig").SharedContext;
const SymbolicEngine = @import("./symbolic_engine.zig").SymbolicEngine;
const Containers = @import("../containers.zig");
const AcuiBag = @import("../acui_bag.zig");

const cloneMap = Containers.cloneMap;

const MirroredTheoremContext = MirrorSupport.MirroredTheoremContext;
const copyExprBetweenTheorems = MirrorSupport.copyExprBetweenTheorems;
const BoundValue = Types.BoundValue;
const BindingSeed = Types.BindingSeed;
const SymbolicDummyInfo = Types.SymbolicDummyInfo;
const SymbolicExpr = Types.SymbolicExpr;
const MatchSeedState = Types.MatchSeedState;
const UnresolvedDummyRoot = Types.UnresolvedDummyRoot;
const MaterializedDummyAssignment =
    Types.MaterializedDummyAssignment;
const MatchSession = MatchState.MatchSession;

pub const OptionalBindingSnapshot = struct {
    bindings: []?ExprId,
    seed_state: MatchSeedState,

    pub fn deinit(
        self: *OptionalBindingSnapshot,
        allocator: std.mem.Allocator,
    ) void {
        allocator.free(self.bindings);
        self.seed_state.deinit(allocator);
    }
};

const NormalizedPlaceholderTarget = union(enum) {
    binder: usize,
    symbolic_slot: usize,
    /// A meta under `holes_match_anything`: it matches anything and fixes
    /// nothing.
    hole: []const u8,
};

const ConcreteMemo = TheoremContext.DagMemo(?ExprId);

const NormalizedView = struct {
    mirror: MirroredTheoremContext,
    to_mirror: std.AutoHashMapUnmanaged(ExprId, ExprId) = .empty,
    from_mirror: std.AutoHashMapUnmanaged(ExprId, ExprId) = .empty,
    placeholder_targets: std.AutoHashMapUnmanaged(
        ExprId,
        NormalizedPlaceholderTarget,
    ) = .empty,
    mirror_binders: []ExprId,
    binder_status: []u8,
    symbolic_slot_values: []?ExprId,
    /// The source counterparts of mirror app nodes already converted
    /// (`RuleMatchSession.mirrorExprToConcrete`).
    concrete: ConcreteMemo = .{},
    holes_match_anything: bool,

    fn isPlaceholder(
        self: *const NormalizedView,
        expr_id: ExprId,
    ) bool {
        return switch (self.mirror.theorem.interner.node(expr_id).*) {
            .placeholder => true,
            .variable, .app => false,
        };
    }

    fn placeholderTarget(
        self: *const NormalizedView,
        expr_id: ExprId,
    ) ?NormalizedPlaceholderTarget {
        const idx = switch (self.mirror.theorem.interner.node(expr_id).*) {
            .placeholder => |idx| idx,
            .variable, .app => return null,
        };
        if (self.placeholder_targets.get(expr_id)) |target| return target;
        if (!self.holes_match_anything) return null;
        const info = self.mirror.theorem.placeholderInfo(idx) orelse return null;
        return if (info.class == .meta) .{ .hole = info.sort_name } else null;
    }

    fn sourceExprForMirror(
        self: *const NormalizedView,
        expr_id: ExprId,
    ) ?ExprId {
        return self.from_mirror.get(expr_id);
    }

    fn copyFromSource(
        self: *NormalizedView,
        session: *RuleMatchSession,
        source_expr: ExprId,
    ) anyerror!ExprId {
        return try copyExprBetweenTheorems(
            session.shared.allocator,
            session.shared.theorem,
            &self.mirror.theorem,
            source_expr,
            self.mirror.source_dummy_map,
            &self.to_mirror,
            &self.from_mirror,
        );
    }

    /// Construction only: allocates the mirror context and the binder
    /// arrays. Binder seeding (`seedMirrorBinders`) is deliberately NOT done
    /// here: it can fail with ordinary match errors, and a fallible step
    /// after the component errdefers would run both the component cleanups
    /// AND the caller's `view.deinit` on aliased by-value copies — a
    /// double-deinit (freed interner nodes re-walked in `deinit`'s switch).
    /// Callers must arm a single `errdefer view.deinit(...)` and then call
    /// `seedMirrorBinders`.
    fn init(session: *RuleMatchSession) !NormalizedView {
        var mirror = try MirroredTheoremContext.init(
            session.shared.allocator,
            session.shared.theorem,
        );
        errdefer mirror.deinit(session.shared.allocator);

        const mirror_binders = try session.shared.allocator.alloc(
            ExprId,
            session.state.bindings.len,
        );
        errdefer session.shared.allocator.free(mirror_binders);
        const binder_status = try session.shared.allocator.alloc(
            u8,
            session.state.bindings.len,
        );
        errdefer session.shared.allocator.free(binder_status);
        const symbolic_slot_values = try session.shared.allocator.alloc(
            ?ExprId,
            session.state.symbolic_dummy_infos.items.len,
        );

        @memset(binder_status, 0);
        @memset(symbolic_slot_values, null);

        return NormalizedView{
            .mirror = mirror,
            .mirror_binders = mirror_binders,
            .binder_status = binder_status,
            .symbolic_slot_values = symbolic_slot_values,
            .holes_match_anything = session.shared.holes_match_anything,
        };
    }

    /// Seed every rule binder into the mirror. Fallible (e.g.
    /// `error.MissingRepresentative` on an unresolvable concrete binding —
    /// an ordinary match reject); the caller's `errdefer view.deinit` is the
    /// single owner of cleanup at this point.
    fn seedMirrorBinders(
        self: *NormalizedView,
        session: *RuleMatchSession,
    ) !void {
        for (0..session.state.bindings.len) |idx| {
            _ = try self.ensureMirrorBinder(session, idx);
        }
    }

    fn deinit(
        self: *NormalizedView,
        allocator: std.mem.Allocator,
    ) void {
        self.to_mirror.deinit(allocator);
        self.from_mirror.deinit(allocator);
        self.placeholder_targets.deinit(allocator);
        self.concrete.deinit(allocator);
        allocator.free(self.mirror_binders);
        allocator.free(self.binder_status);
        allocator.free(self.symbolic_slot_values);
        self.mirror.deinit(allocator);
    }

    fn ensureMirrorBinder(
        self: *NormalizedView,
        session: *RuleMatchSession,
        idx: usize,
    ) anyerror!ExprId {
        if (idx >= self.mirror_binders.len or idx >= session.rule_args.len) {
            return error.TemplateBinderOutOfRange;
        }
        switch (self.binder_status[idx]) {
            2 => return self.mirror_binders[idx],
            1 => return error.CyclicSymbolicBinding,
            else => {},
        }

        self.binder_status[idx] = 1;
        errdefer self.binder_status[idx] = 0;

        const value = if (session.state.bindings[idx]) |bound| blk: {
            break :blk try session.boundValueToMirror(bound, self);
        } else blk: {
            // Mirror-only allocation: placeholder in temporary mirror context,
            // not the real theorem. Does not consume real dependency slots.
            // It carries the bits of the bound binders the rule lets it
            // depend on, so a rewrite that needs it free of one (`[x/t] p ⟺
            // p` for `p: fml x`) cannot fire and fix it before a later part
            // of the rule does.
            const placeholder = try self.mirror.theorem
                .addDependentPlaceholderResolved(
                session.rule_args[idx].sort_name,
                try self.mayDependDeps(session, idx),
            );
            try self.placeholder_targets.put(
                session.shared.allocator,
                placeholder,
                .{ .binder = idx },
            );
            break :blk placeholder;
        };
        self.mirror_binders[idx] = value;
        self.binder_status[idx] = 2;
        return value;
    }

    /// The mirror deps of the bound binders rule binder `idx` may depend on.
    fn mayDependDeps(
        self: *NormalizedView,
        session: *RuleMatchSession,
        idx: usize,
    ) anyerror!u55 {
        const arg = session.rule_args[idx];
        if (arg.bound or arg.deps == 0) return 0;
        var deps: u55 = 0;
        for (session.rule_args, 0..) |other, other_idx| {
            if (!other.bound or other.deps & arg.deps == 0) continue;
            deps |= try self.mirror.theorem.exprDeps(
                try self.ensureMirrorBinder(session, other_idx),
                .{},
            );
        }
        return deps;
    }

    fn ensureMirrorSymbolicSlot(
        self: *NormalizedView,
        session: *RuleMatchSession,
        slot: usize,
    ) anyerror!ExprId {
        if (slot >= self.symbolic_slot_values.len) {
            return error.UnknownDummyVar;
        }
        if (self.symbolic_slot_values[slot]) |existing| return existing;

        if (SymbolicEngine.currentWitnessExpr(slot, &session.state)) |witness| {
            if (!SymbolicEngine.isProvisionalWitnessExpr(
                witness,
                &session.state,
            )) {
                const copied = try self.copyFromSource(
                    session,
                    witness,
                );
                self.symbolic_slot_values[slot] = copied;
                return copied;
            }
        }

        const info = session.state.symbolic_dummy_infos.items[slot];
        // Mirror-only allocation: placeholder for a symbolic witness slot in
        // a temporary mirror context, not the real theorem. Does not consume
        // real dependency slots.
        const placeholder = try self.mirror.theorem
            .addPlaceholderResolved(
            info.sort_name,
        );
        try self.placeholder_targets.put(
            session.shared.allocator,
            placeholder,
            .{ .symbolic_slot = slot },
        );
        self.symbolic_slot_values[slot] = placeholder;
        return placeholder;
    }
};

pub const RuleMatchSession = struct {
    shared: *SharedContext,
    rule_args: []const ArgInfo,
    state: MatchSession,

    pub fn init(
        shared: *SharedContext,
        rule_args: []const ArgInfo,
        seeds: []const BindingSeed,
    ) anyerror!RuleMatchSession {
        return try initWithMetadata(shared, rule_args, seeds, null);
    }

    pub fn initFromSeedState(
        shared: *SharedContext,
        rule_args: []const ArgInfo,
        seed_state: *const MatchSeedState,
    ) anyerror!RuleMatchSession {
        return try initWithMetadata(
            shared,
            rule_args,
            seed_state.bindings,
            seed_state,
        );
    }

    fn initWithMetadata(
        shared: *SharedContext,
        rule_args: []const ArgInfo,
        seeds: []const BindingSeed,
        seed_state: ?*const MatchSeedState,
    ) anyerror!RuleMatchSession {
        var symbolic_engine = SymbolicEngine{ .shared = shared };
        var state = try MatchSession.init(
            shared.allocator,
            seeds.len,
        );
        errdefer state.deinit(shared.allocator);

        if (seed_state) |saved| {
            try state.symbolic_dummy_infos.appendSlice(
                shared.allocator,
                saved.symbolic_dummy_infos,
            );
            state.witnesses = try cloneMap(
                shared.allocator,
                saved.witnesses,
            );
            state.materialized_witnesses = try cloneMap(
                shared.allocator,
                saved.materialized_witnesses,
            );
            state.materialized_witness_slots = try cloneMap(
                shared.allocator,
                saved.materialized_witness_slots,
            );
            state.dummy_aliases = try cloneMap(
                shared.allocator,
                saved.dummy_aliases,
            );
            state.provisional_witness_infos =
                try cloneMap(
                    shared.allocator,
                    saved.provisional_witness_infos,
                );
            state.materialized_witness_infos =
                try cloneMap(
                    shared.allocator,
                    saved.materialized_witness_infos,
                );
        }

        var witness_slots: std.AutoHashMapUnmanaged(ExprId, usize) = .empty;
        defer witness_slots.deinit(shared.allocator);
        var wit_iter = state.witnesses.iterator();
        while (wit_iter.next()) |entry| {
            try witness_slots.put(
                shared.allocator,
                entry.value_ptr.*,
                entry.key_ptr.*,
            );
        }
        var mat_iter = state.materialized_witnesses.iterator();
        while (mat_iter.next()) |entry| {
            try witness_slots.put(
                shared.allocator,
                entry.value_ptr.*,
                entry.key_ptr.*,
            );
        }

        for (seeds, 0..) |seed, idx| {
            state.seedBinding(idx, try symbolic_engine.boundValueFromSeed(
                seed,
                &state,
                &witness_slots,
            ));
        }

        return .{
            .shared = shared,
            .rule_args = rule_args,
            .state = state,
        };
    }

    fn engine(self: *RuleMatchSession) SymbolicEngine {
        return .{ .shared = self.shared };
    }

    pub fn deinit(self: *RuleMatchSession) void {
        self.state.deinit(self.shared.allocator);
    }

    pub fn restoreFromSeedState(
        self: *RuleMatchSession,
        seed_state: *const MatchSeedState,
    ) anyerror!void {
        const restored = try RuleMatchSession.initFromSeedState(
            self.shared,
            self.rule_args,
            seed_state,
        );
        self.state.deinit(self.shared.allocator);
        self.state = restored.state;
    }

    pub fn matchTransparent(
        self: *RuleMatchSession,
        template: TemplateExpr,
        actual: ExprId,
    ) anyerror!bool {
        var symbolic_engine = self.engine();
        return try symbolic_engine.tryMatchTemplateStateDirect(
            template,
            actual,
            &self.state,
        );
    }

    /// Bind what `template` forces outside its subterms with `@rewrite`
    /// heads that do not match literally, which stay unmatched; see
    /// `tryMatchTemplateUnsettledState`.
    pub fn matchOutsideRewrites(
        self: *RuleMatchSession,
        template: TemplateExpr,
        actual: ExprId,
    ) anyerror!bool {
        var symbolic_engine = self.engine();
        return try symbolic_engine.tryMatchTemplateUnsettledState(
            template,
            actual,
            &self.state,
        );
    }

    /// `matchTransparent` modulo `@rewrite` normal forms
    /// (`MatchSession.rewrites`).
    pub fn matchModuloRewrites(
        self: *RuleMatchSession,
        template: TemplateExpr,
        actual: ExprId,
    ) anyerror!bool {
        var symbolic_engine = self.engine();
        return try symbolic_engine.matchTemplateModuloRewrites(
            template,
            actual,
            &self.state,
        );
    }

    pub fn beginNormalizedComparison(
        self: *RuleMatchSession,
        template: TemplateExpr,
        actual: ExprId,
    ) anyerror!NormalizedComparison {
        var view = try NormalizedView.init(self);
        errdefer view.deinit(self.shared.allocator);
        try view.seedMirrorBinders(self);

        const expected_expr = try view.mirror.theorem.instantiateTemplate(
            template,
            view.mirror_binders,
        );
        const actual_expr = try view.copyFromSource(
            self,
            actual,
        );
        return .{
            .session = self,
            .view = view,
            .expected_expr = expected_expr,
            .actual_expr = actual_expr,
        };
    }

    /// Materialize the concrete expressions justified by the current match
    /// state without applying representative selection.
    pub fn materializeOptionalBindings(self: *RuleMatchSession) ![]?ExprId {
        var symbolic_engine = self.engine();
        const bindings = try self.shared.allocator.alloc(
            ?ExprId,
            self.state.bindings.len,
        );
        for (self.state.bindings, 0..) |binding, idx| {
            bindings[idx] = if (binding) |bound|
                try symbolic_engine.materializeResolvedBoundValue(
                    bound,
                    &self.state,
                )
            else
                null;
        }
        return bindings;
    }

    /// Project materialized bindings through each binding's representative
    /// selection mode.
    pub fn representOptionalBindings(
        self: *RuleMatchSession,
        materialized_bindings: []const ?ExprId,
    ) ![]?ExprId {
        std.debug.assert(materialized_bindings.len == self.state.bindings.len);

        const selected = try self.shared.allocator.alloc(
            bool,
            self.state.bindings.len,
        );
        defer self.shared.allocator.free(selected);
        @memset(selected, true);
        return try self.representSelectedOptionalBindings(
            materialized_bindings,
            selected,
        );
    }

    /// Project only selected materialized bindings through each selected
    /// binding's representative-selection mode.
    pub fn representSelectedOptionalBindings(
        self: *RuleMatchSession,
        materialized_bindings: []const ?ExprId,
        selected: []const bool,
    ) ![]?ExprId {
        std.debug.assert(materialized_bindings.len == self.state.bindings.len);
        std.debug.assert(selected.len == self.state.bindings.len);

        var symbolic_engine = self.engine();
        const bindings = try self.shared.allocator.alloc(
            ?ExprId,
            self.state.bindings.len,
        );
        errdefer self.shared.allocator.free(bindings);
        for (self.state.bindings, materialized_bindings, selected, 0..) |
            binding,
            materialized,
            should_project,
            idx,
        | {
            if (!should_project) {
                bindings[idx] = null;
                continue;
            }
            bindings[idx] = if (binding) |bound|
                try symbolic_engine.projectMaterializedExpr(
                    materialized,
                    boundValueMode(bound),
                )
            else
                null;
        }
        return bindings;
    }

    /// Project selected bindings, but preserve a raw materialized binding
    /// when representative selection cannot produce a concrete expression.
    pub fn representSelectedOptionalBindingsOrRaw(
        self: *RuleMatchSession,
        materialized_bindings: []const ?ExprId,
        selected: []const bool,
    ) ![]?ExprId {
        std.debug.assert(materialized_bindings.len == self.state.bindings.len);
        std.debug.assert(selected.len == self.state.bindings.len);

        var symbolic_engine = self.engine();
        const bindings = try self.shared.allocator.alloc(
            ?ExprId,
            self.state.bindings.len,
        );
        errdefer self.shared.allocator.free(bindings);
        for (self.state.bindings, materialized_bindings, selected, 0..) |
            binding,
            materialized,
            should_project,
            idx,
        | {
            if (!should_project) {
                bindings[idx] = null;
                continue;
            }
            bindings[idx] = if (binding) |bound|
                symbolic_engine.projectMaterializedExpr(
                    materialized,
                    boundValueMode(bound),
                ) catch |err| switch (err) {
                    error.MissingRepresentative,
                    error.UnresolvedDummyWitness,
                    => materialized,
                    else => return err,
                }
            else
                null;
        }
        return bindings;
    }

    /// Snapshot binding state without collapsing symbolic BoundValues to
    /// concrete ExprIds. Concrete bindings become .exact seeds; symbolic
    /// bindings become .bound seeds carrying the full BoundValue.
    pub fn resolveBindingSeeds(self: *RuleMatchSession) ![]BindingSeed {
        var symbolic_engine = self.engine();
        const seeds = try self.shared.allocator.alloc(
            BindingSeed,
            self.state.bindings.len,
        );
        for (self.state.bindings, 0..) |binding, idx| {
            seeds[idx] = if (binding) |bound| switch (bound) {
                .concrete => |concrete| blk: {
                    const expr_id = (try symbolic_engine.concreteBindingMatchExpr(
                        concrete,
                        &self.state,
                    )) orelse break :blk BindingSeed{ .bound = bound };
                    break :blk BindingSeed{ .exact = expr_id };
                },
                .symbolic => BindingSeed{ .bound = bound },
            } else .none;
        }
        return seeds;
    }

    pub fn exportOptionalBindingSnapshot(
        self: *RuleMatchSession,
    ) !OptionalBindingSnapshot {
        const bindings = try self.materializeOptionalBindings();
        errdefer self.shared.allocator.free(bindings);

        const seeds = try self.resolveBindingSeeds();
        errdefer self.shared.allocator.free(seeds);

        return .{
            .bindings = bindings,
            .seed_state = try self.exportMatchSeedState(seeds),
        };
    }

    /// Snapshot the session's current bindings as a seed state, for
    /// `restoreFromSeedState` to roll back to. Caller deinits it.
    pub fn saveSeedState(self: *RuleMatchSession) !MatchSeedState {
        const seeds = try self.resolveBindingSeeds();
        errdefer self.shared.allocator.free(seeds);
        return try self.exportMatchSeedState(seeds);
    }

    pub fn exportMatchSeedState(
        self: *RuleMatchSession,
        bindings: []BindingSeed,
    ) !MatchSeedState {
        // Take ownership of `bindings`: any `.bound` seed still points into
        // this session's scratch arena, which dies with the def_ops context,
        // while the exported state may outlive it (e.g. a view's seed state
        // replayed by a later rule-match session). Deep-clone those trees
        // with the caller-owned allocator; `MatchSeedState.deinit` frees them.
        for (bindings) |*seed| {
            switch (seed.*) {
                .bound => |bound| {
                    seed.* = .{ .bound = try Types.cloneBoundValue(
                        self.shared.allocator,
                        bound,
                    ) };
                },
                .none, .exact, .semantic => {},
            }
        }
        return .{
            .bindings = bindings,
            .symbolic_dummy_infos = try self.shared.allocator.dupe(
                SymbolicDummyInfo,
                self.state.symbolic_dummy_infos.items,
            ),
            .witnesses = try cloneMap(
                self.shared.allocator,
                self.state.witnesses,
            ),
            .materialized_witnesses = try cloneMap(
                self.shared.allocator,
                self.state.materialized_witnesses,
            ),
            .materialized_witness_slots = try cloneMap(
                self.shared.allocator,
                self.state.materialized_witness_slots,
            ),
            .dummy_aliases = try cloneMap(
                self.shared.allocator,
                self.state.dummy_aliases,
            ),
            .provisional_witness_infos = try cloneMap(
                self.shared.allocator,
                self.state.provisional_witness_infos,
            ),
            .materialized_witness_infos = try cloneMap(
                self.shared.allocator,
                self.state.materialized_witness_infos,
            ),
        };
    }

    /// Snapshot the current resolved witness, if any, for each symbolic
    /// dummy slot in this session. This lets callers inspect live hidden
    /// binder assignments without depending on the mutable match session.
    pub fn materializeDummyWitnesses(self: *RuleMatchSession) ![]?ExprId {
        const witnesses = try self.shared.allocator.alloc(
            ?ExprId,
            self.state.symbolic_dummy_infos.items.len,
        );
        for (witnesses, 0..) |*witness, slot| {
            witness.* = SymbolicEngine.currentWitnessExpr(slot, &self.state);
        }
        return witnesses;
    }

    pub fn collectUnresolvedFinalizationRoots(
        self: *RuleMatchSession,
    ) ![]UnresolvedDummyRoot {
        var symbolic_engine = self.engine();
        var roots = std.ArrayListUnmanaged(UnresolvedDummyRoot).empty;
        errdefer roots.deinit(self.shared.allocator);
        var seen_roots: std.AutoHashMapUnmanaged(usize, void) = .empty;
        defer seen_roots.deinit(self.shared.allocator);
        var seen_binders: std.AutoHashMapUnmanaged(usize, void) = .empty;
        defer seen_binders.deinit(self.shared.allocator);

        for (self.state.bindings) |binding| {
            const bound = binding orelse return error.MissingBinderAssignment;
            try symbolic_engine.collectUnresolvedRootsInBoundValue(
                bound,
                &self.state,
                &roots,
                &seen_roots,
                &seen_binders,
            );
        }
        return try roots.toOwnedSlice(self.shared.allocator);
    }

    pub fn applyMaterializedDummyAssignments(
        self: *RuleMatchSession,
        assignments: []const MaterializedDummyAssignment,
    ) !void {
        var symbolic_engine = self.engine();
        try symbolic_engine.applyMaterializedDummyAssignments(
            &self.state,
            assignments,
        );
    }

    pub fn collectConcreteDepsForPendingFinalization(
        self: *RuleMatchSession,
    ) !u55 {
        var symbolic_engine = self.engine();
        var deps: u55 = 0;
        var seen_binders: std.AutoHashMapUnmanaged(usize, void) = .empty;
        defer seen_binders.deinit(self.shared.allocator);

        for (self.state.bindings) |binding| {
            const bound = binding orelse return error.MissingBinderAssignment;
            try symbolic_engine.collectConcreteDepsInBoundValue(
                bound,
                &self.state,
                &deps,
                &seen_binders,
            );
        }
        return deps;
    }

    fn replaceHoleWitnessesInSymbolic(
        self: *RuleMatchSession,
        symbolic_engine: *SymbolicEngine,
        symbolic: *const SymbolicExpr,
        hole_expr: ExprId,
        replacement: *const SymbolicExpr,
    ) anyerror!*const SymbolicExpr {
        return switch (symbolic.*) {
            .binder => |idx| blk: {
                if (idx < self.state.bindings.len) {
                    if (self.state.bindings[idx]) |bound| {
                        const materialized = try symbolic_engine
                            .materializeResolvedBoundValue(
                            bound,
                            &self.state,
                        );
                        if (materialized == hole_expr) break :blk replacement;
                    }
                }
                break :blk symbolic;
            },
            .fixed => symbolic,
            .dummy => |slot| blk: {
                if (SymbolicEngine.currentWitnessExpr(
                    slot,
                    &self.state,
                ) == hole_expr) {
                    break :blk replacement;
                }
                break :blk symbolic;
            },
            .app => |app| blk: {
                const args = try self.shared.allocator.alloc(
                    *const SymbolicExpr,
                    app.args.len,
                );
                errdefer self.shared.allocator.free(args);
                var changed = false;
                for (app.args, 0..) |arg, idx| {
                    args[idx] = try self.replaceHoleWitnessesInSymbolic(
                        symbolic_engine,
                        arg,
                        hole_expr,
                        replacement,
                    );
                    changed = changed or args[idx] != arg;
                }
                if (!changed) {
                    self.shared.allocator.free(args);
                    break :blk symbolic;
                }
                break :blk try symbolic_engine.allocSymbolic(.{ .app = .{
                    .term_id = app.term_id,
                    .args = args,
                } });
            },
        };
    }

    pub fn guideBindingTowardExprReplacingHole(
        self: *RuleMatchSession,
        pattern_idx: usize,
        actual: ExprId,
        hole_idx: usize,
        target_idx: usize,
    ) !bool {
        if (pattern_idx >= self.state.bindings.len or
            hole_idx >= self.state.bindings.len or
            target_idx >= self.state.bindings.len)
        {
            return error.TemplateBinderOutOfRange;
        }
        const pattern = self.state.bindings[pattern_idx] orelse return false;
        const target = self.state.bindings[target_idx] orelse return false;
        const hole = self.state.bindings[hole_idx] orelse return false;

        var symbolic_engine = self.engine();
        const hole_expr = try symbolic_engine.materializeResolvedBoundValue(
            hole,
            &self.state,
        ) orelse return false;
        const target_expr = try symbolic_engine.materializeResolvedBoundValue(
            target,
            &self.state,
        ) orelse return false;
        const replacement = try symbolic_engine.allocSymbolic(.{
            .fixed = target_expr,
        });

        const pattern_symbolic = switch (pattern) {
            .concrete => |concrete| blk: {
                const expr_id = (try symbolic_engine.concreteBindingMatchExpr(
                    concrete,
                    &self.state,
                )) orelse break :blk null;
                break :blk try symbolic_engine.allocSymbolic(.{
                    .fixed = expr_id,
                });
            },
            .symbolic => |symbolic| symbolic.expr,
        } orelse return false;

        const guided = try self.replaceHoleWitnessesInSymbolic(
            &symbolic_engine,
            pattern_symbolic,
            hole_expr,
            replacement,
        );
        return try symbolic_engine.matchSymbolicToExprModuloRewrites(
            guided,
            actual,
            &self.state,
        );
    }

    pub fn guideBindingTowardExpr(
        self: *RuleMatchSession,
        idx: usize,
        actual: ExprId,
    ) !bool {
        if (idx >= self.state.bindings.len) {
            return error.TemplateBinderOutOfRange;
        }
        const bound = self.state.bindings[idx] orelse return false;

        var symbolic_engine = self.engine();
        return switch (bound) {
            .concrete => |concrete| blk: {
                const expr_id = (try symbolic_engine.concreteBindingMatchExpr(
                    concrete,
                    &self.state,
                )) orelse break :blk false;
                const symbolic = try symbolic_engine.allocSymbolic(.{
                    .fixed = expr_id,
                });
                break :blk try symbolic_engine.matchSymbolicToExprModuloRewrites(
                    symbolic,
                    actual,
                    &self.state,
                );
            },
            .symbolic => |symbolic| try symbolic_engine.matchSymbolicToExprModuloRewrites(
                symbolic.expr,
                actual,
                &self.state,
            ),
        };
    }

    /// Finalize all bindings to concrete ExprIds. Returns
    /// error.UnresolvedDummyWitness if any hidden-dummy slot lacks a
    /// witness — the user must provide explicit bindings that cover the
    /// hidden def structure.
    pub fn finalizeConcreteBindings(self: *RuleMatchSession) ![]ExprId {
        var symbolic_engine = self.engine();
        const bindings = try self.shared.allocator.alloc(
            ExprId,
            self.state.bindings.len,
        );
        errdefer self.shared.allocator.free(bindings);
        for (self.state.bindings, 0..) |binding, idx| {
            const bound = binding orelse return error.MissingBinderAssignment;
            bindings[idx] = try symbolic_engine.finalizeBoundValue(
                bound,
                &self.state,
            );
        }
        return bindings;
    }

    fn boundValueToMirror(
        self: *RuleMatchSession,
        bound: BoundValue,
        view: *NormalizedView,
    ) anyerror!ExprId {
        var symbolic_engine = self.engine();
        return switch (bound) {
            .concrete => |concrete| try view.copyFromSource(
                self,
                (try symbolic_engine.concreteBindingMatchExpr(
                    concrete,
                    &self.state,
                )) orelse return error.MissingRepresentative,
            ),
            .symbolic => |symbolic| try self.symbolicToMirror(
                symbolic.expr,
                view,
            ),
        };
    }

    fn symbolicToMirror(
        self: *RuleMatchSession,
        symbolic: *const SymbolicExpr,
        view: *NormalizedView,
    ) anyerror!ExprId {
        return switch (symbolic.*) {
            .binder => |idx| try view.ensureMirrorBinder(self, idx),
            .fixed => |expr_id| try view.copyFromSource(
                self,
                expr_id,
            ),
            .dummy => |slot| try view.ensureMirrorSymbolicSlot(self, slot),
            .app => |app| blk: {
                const args = try self.shared.allocator.alloc(
                    ExprId,
                    app.args.len,
                );
                errdefer self.shared.allocator.free(args);
                for (app.args, 0..) |arg, idx| {
                    args[idx] = try self.symbolicToMirror(arg, view);
                }
                break :blk try view.mirror.theorem.interner.internAppOwned(
                    app.term_id,
                    args,
                );
            },
        };
    }

    /// A commutative `@acui` pattern bag whose members are known except for
    /// one bare binder, as `ga ; de` is once `ga` is bound: the binder takes
    /// what the actual bag holds besides the known members, the unit when
    /// that is nothing. The walk below compares normal forms position by
    /// position, which pairs such a binder with one member only when the
    /// two bags happen to line up. Null when the pattern is not such a bag,
    /// or a known member is missing from the actual one; the walk then
    /// decides. False when the binder cannot take the rest (its dependency
    /// restrictions), which no other pairing would change.
    fn matchNormalizedRestMember(
        self: *RuleMatchSession,
        view: *NormalizedView,
        pattern_expr: ExprId,
        actual_expr: ExprId,
    ) anyerror!?bool {
        const registry = self.shared.registry orelse return null;
        const theorem = &view.mirror.theorem;
        const head = switch (theorem.interner.node(pattern_expr).*) {
            .app => |app| app.term_id,
            .variable, .placeholder => return null,
        };
        // Read the bags as the normal forms hold them: without a unit law,
        // the unit is a member and no bag is empty.
        const combiner = AcuiBag.Combiner.provable(registry, self.shared.env, head) orelse
            return null;
        if (!combiner.law.isCommutative()) return null;
        if ((try self.mirrorExprToConcrete(actual_expr, view)) == null) return null;
        const pattern_bag = combiner.flatten(theorem, pattern_expr) orelse return null;
        var rest = combiner.flatten(theorem, actual_expr) orelse return null;

        var target: ?NormalizedPlaceholderTarget = null;
        for (pattern_bag.slice()) |member| {
            if (view.placeholderTarget(member)) |member_target| {
                if (member_target == .hole or target != null) return null;
                target = member_target;
                continue;
            }
            if ((try self.mirrorExprToConcrete(member, view)) == null) return null;
            // Normal forms are interned in one mirror, so equal members are
            // one expression.
            const idx = std.mem.indexOfScalar(ExprId, rest.slice(), member) orelse
                return null;
            std.mem.copyForwards(
                ExprId,
                rest.items[idx .. rest.len - 1],
                rest.items[idx + 1 .. rest.len],
            );
            rest.len -= 1;
        }
        const rest_target = target orelse return null;
        const rest_expr = try combiner.build(theorem, rest.slice()) orelse return null;
        return try self.assignNormalizedTarget(rest_target, rest_expr, view);
    }

    fn matchNormalizedPattern(
        self: *RuleMatchSession,
        view: *NormalizedView,
        pattern_expr: ExprId,
        actual_expr: ExprId,
    ) anyerror!bool {
        if (view.placeholderTarget(pattern_expr)) |target| {
            if (target == .hole) return true;
            return try self.assignNormalizedTarget(target, actual_expr, view);
        }
        if (view.placeholderTarget(actual_expr)) |target| {
            if (target == .hole) return true;
        }
        if (try self.matchNormalizedRestMember(view, pattern_expr, actual_expr)) |matched| {
            return matched;
        }

        var symbolic_engine = self.engine();
        if (!view.isPlaceholder(actual_expr)) {
            const pattern_concrete =
                try self.mirrorExprToConcrete(pattern_expr, view);
            const actual_concrete =
                try self.mirrorExprToConcrete(actual_expr, view);
            if (pattern_concrete != null and actual_concrete != null) {
                if (try symbolic_engine.concreteExprsMatchMode(
                    pattern_concrete.?,
                    actual_concrete.?,
                    &self.state,
                    .normalized,
                )) {
                    return true;
                }
            }
        }

        const pattern_node = view.mirror.theorem.interner.node(pattern_expr);
        const actual_node = view.mirror.theorem.interner.node(actual_expr);
        return switch (pattern_node.*) {
            .variable => switch (actual_node.*) {
                .variable => pattern_expr == actual_expr,
                .placeholder, .app => false,
            },
            .placeholder => switch (actual_node.*) {
                .placeholder => pattern_expr == actual_expr,
                .variable, .app => false,
            },
            .app => |pattern_app| switch (actual_node.*) {
                .variable => false,
                .placeholder => false,
                .app => |actual_app| blk: {
                    if (pattern_app.term_id != actual_app.term_id or
                        pattern_app.args.len != actual_app.args.len)
                    {
                        break :blk try self.matchConcreteToHoley(
                            view,
                            pattern_app,
                            pattern_expr,
                            actual_expr,
                        );
                    }
                    // The members of an ACUI combination line up with the
                    // pattern's only modulo order, so with a hole among them
                    // a position fixes nothing (`g , a` against `⊥ , ¬ ?h`
                    // is not `g := ⊥`); the holey line's final check
                    // compares the members.
                    if (view.holes_match_anything) if (self.shared.registry) |registry| {
                        if (registry.hasStructuralCombiner(pattern_app.term_id) and
                            view.mirror.theorem.containsMetaLeaf(actual_expr)) break :blk true;
                    };
                    for (pattern_app.args, actual_app.args) |pattern_arg, actual_arg| {
                        if (!try self.matchNormalizedPattern(
                            view,
                            pattern_arg,
                            actual_arg,
                        )) {
                            break :blk false;
                        }
                    }
                    break :blk true;
                },
            },
        };
    }

    /// A concrete pattern facing an actual with another head that holds a
    /// hole: the walk above cannot open a def, so the transparent matcher
    /// compares them, opening the later def, with the actual's holes
    /// matching anything (`holeyActual`). The pattern goes in as an
    /// application, so its head is compared rather than accepted whole as
    /// a fixed subterm facing a holey actual. False when the pattern holds
    /// a binder or the actual holds anything but holes.
    fn matchConcreteToHoley(
        self: *RuleMatchSession,
        view: *NormalizedView,
        pattern_app: ExprNode.App,
        pattern_expr: ExprId,
        actual_expr: ExprId,
    ) anyerror!bool {
        if (!view.holes_match_anything) return false;
        if (!view.mirror.theorem.containsMetaLeaf(actual_expr)) return false;
        if ((try self.mirrorExprToConcrete(pattern_expr, view)) == null) return false;
        const actual = (try self.mirrorExprToSource(actual_expr, view, true)) orelse
            return false;
        var symbolic_engine = self.engine();
        const args = try self.shared.allocator.alloc(*const SymbolicExpr, pattern_app.args.len);
        errdefer self.shared.allocator.free(args);
        for (pattern_app.args, args) |arg, *out| {
            out.* = try symbolic_engine.allocSymbolic(.{
                .fixed = (try self.mirrorExprToConcrete(arg, view)).?,
            });
        }
        const pattern = try symbolic_engine.allocSymbolic(.{ .app = .{
            .term_id = pattern_app.term_id,
            .args = args,
        } });
        return try symbolic_engine.matchSymbolicToExprModuloRewrites(
            pattern,
            actual,
            &self.state,
        );
    }

    fn assignNormalizedTarget(
        self: *RuleMatchSession,
        target: NormalizedPlaceholderTarget,
        actual_expr: ExprId,
        view: *NormalizedView,
    ) anyerror!bool {
        if (view.placeholderTarget(actual_expr)) |actual_target| {
            if (samePlaceholderTarget(target, actual_target)) return true;
        }
        // An actual holding a meta, at its root or deeper, is only partly
        // known, so it fixes nothing; a holey line's final check compares it
        // with the instantiated rule (as in transparent_match.holeyActual).
        if (view.holes_match_anything and
            view.mirror.theorem.containsMetaLeaf(actual_expr)) return true;

        var symbolic_engine = self.engine();
        const translated = try self.mirrorExprToBoundValue(actual_expr, view);
        return switch (target) {
            .hole => true,
            .binder => |idx| blk: {
                if (translated == .symbolic and
                    self.symbolicContainsBinder(translated.symbolic.expr, idx))
                {
                    break :blk false;
                }
                break :blk try symbolic_engine.assignBinderValue(
                    idx,
                    translated,
                    &self.state,
                );
            },
            .symbolic_slot => |slot| blk: {
                if (translated == .symbolic and
                    self.symbolicContainsDummy(translated.symbolic.expr, slot))
                {
                    break :blk false;
                }
                const info = self.state.symbolic_dummy_infos.items[slot];
                break :blk switch (translated) {
                    .concrete => |concrete| blk_inner: {
                        const actual = (try symbolic_engine.concreteBindingMatchExpr(
                            concrete,
                            &self.state,
                        )) orelse break :blk_inner false;
                        break :blk_inner try symbolic_engine.matchSymbolicDummyState(
                            slot,
                            info,
                            actual,
                            &self.state,
                        );
                    },
                    .symbolic => |symbolic| try symbolic_engine.matchDummyToSymbolic(
                        slot,
                        symbolic.expr,
                        &self.state,
                    ),
                };
            },
        };
    }

    fn mirrorExprToBoundValue(
        self: *RuleMatchSession,
        expr_id: ExprId,
        view: *NormalizedView,
    ) anyerror!BoundValue {
        var symbolic_engine = self.engine();
        if (try self.mirrorExprToConcrete(expr_id, view)) |concrete| {
            return try symbolic_engine.makeConcreteBoundValue(
                concrete,
                &self.state,
                .normalized,
            );
        }
        return SymbolicEngine.makeSymbolicBoundValue(
            try self.mirrorExprToSymbolic(expr_id, view),
            .normalized,
        );
    }

    /// The concrete counterpart of mirror expression `expr_id`, or null when
    /// it holds a placeholder. Normalization can build a mirror value of
    /// linear DAG size and exponential tree size, and the walk over two
    /// normal forms asks this of every node, so each app node is converted
    /// once per comparison.
    fn mirrorExprToConcrete(
        self: *RuleMatchSession,
        expr_id: ExprId,
        view: *NormalizedView,
    ) anyerror!?ExprId {
        if (view.mirror.theorem.containsPlaceholder(expr_id)) return null;
        return try self.mirrorExprToConcreteMemo(&view.concrete, expr_id, view, false);
    }

    /// The source counterpart of mirror expression `expr_id`; with
    /// `keep_holes`, a hole (`NormalizedPlaceholderTarget.hole`) copied from
    /// the source maps back to its source meta. Null when it holds any other
    /// placeholder.
    fn mirrorExprToSource(
        self: *RuleMatchSession,
        expr_id: ExprId,
        view: *const NormalizedView,
        keep_holes: bool,
    ) anyerror!?ExprId {
        var memo: ConcreteMemo = .{};
        defer memo.deinit(self.shared.allocator);
        return self.mirrorExprToConcreteMemo(&memo, expr_id, view, keep_holes);
    }

    fn mirrorExprToConcreteMemo(
        self: *RuleMatchSession,
        memo: *ConcreteMemo,
        expr_id: ExprId,
        view: *const NormalizedView,
        keep_holes: bool,
    ) anyerror!?ExprId {
        return switch (view.mirror.theorem.interner.node(expr_id).*) {
            .variable => |var_id| switch (var_id) {
                .theorem_var => |idx| blk: {
                    if (idx >= self.shared.theorem.theorem_vars.items.len) {
                        return error.UnknownTheoremVariable;
                    }
                    break :blk self.shared.theorem.theorem_vars.items[idx];
                },
                .dummy_var => |idx| blk: {
                    if (idx >= view.mirror.mirror_dummy_map.len) {
                        return error.UnknownDummyVar;
                    }
                    break :blk view.mirror.mirror_dummy_map[idx];
                },
            },
            .placeholder => blk: {
                if (!keep_holes) break :blk null;
                const target = view.placeholderTarget(expr_id) orelse break :blk null;
                break :blk if (target == .hole) view.sourceExprForMirror(expr_id) else null;
            },
            .app => |app| blk: {
                // What was copied from the source maps back to it.
                if (!view.mirror.theorem.containsPlaceholder(expr_id)) {
                    if (view.sourceExprForMirror(expr_id)) |source_expr| break :blk source_expr;
                }
                if (memo.get(expr_id)) |concrete| break :blk concrete;
                const concrete = try self.mirrorAppToConcrete(memo, app, view, keep_holes);
                try memo.put(self.shared.allocator, expr_id, concrete);
                break :blk concrete;
            },
        };
    }

    fn mirrorAppToConcrete(
        self: *RuleMatchSession,
        memo: *ConcreteMemo,
        app: ExprNode.App,
        view: *const NormalizedView,
        keep_holes: bool,
    ) anyerror!?ExprId {
        const args = try self.shared.allocator.alloc(ExprId, app.args.len);
        errdefer self.shared.allocator.free(args);
        for (app.args, 0..) |arg, idx| {
            args[idx] = (try self.mirrorExprToConcreteMemo(memo, arg, view, keep_holes)) orelse {
                self.shared.allocator.free(args);
                return null;
            };
        }
        return try self.shared.theorem.interner.internAppOwned(app.term_id, args);
    }

    fn mirrorExprToSymbolic(
        self: *RuleMatchSession,
        expr_id: ExprId,
        view: *const NormalizedView,
    ) anyerror!*const SymbolicExpr {
        var symbolic_engine = self.engine();
        return switch (view.mirror.theorem.interner.node(expr_id).*) {
            .variable => |var_id| switch (var_id) {
                .theorem_var => |idx| blk: {
                    if (idx >= self.shared.theorem.theorem_vars.items.len) {
                        return error.UnknownTheoremVariable;
                    }
                    break :blk try symbolic_engine.allocSymbolic(.{
                        .fixed = self.shared.theorem.theorem_vars.items[idx],
                    });
                },
                .dummy_var => |idx| blk: {
                    if (idx >= view.mirror.mirror_dummy_map.len) {
                        return error.UnknownDummyVar;
                    }
                    break :blk try symbolic_engine.allocSymbolic(.{
                        .fixed = view.mirror.mirror_dummy_map[idx],
                    });
                },
            },
            .placeholder => if (view.placeholderTarget(expr_id)) |target|
                switch (target) {
                    .binder => |idx| try symbolic_engine.allocSymbolic(
                        .{ .binder = idx },
                    ),
                    .symbolic_slot => |slot| try symbolic_engine.allocSymbolic(
                        .{ .dummy = slot },
                    ),
                    .hole => return error.HoleNotSymbolic,
                }
            else if (view.sourceExprForMirror(expr_id)) |source_expr|
                try symbolic_engine.allocSymbolic(.{ .fixed = source_expr })
            else
                return error.MissingMirrorSourceMapping,
            .app => |app| blk: {
                const args = try self.shared.allocator.alloc(
                    *const SymbolicExpr,
                    app.args.len,
                );
                errdefer self.shared.allocator.free(args);
                for (app.args, 0..) |arg, idx| {
                    args[idx] = try self.mirrorExprToSymbolic(arg, view);
                }
                break :blk try symbolic_engine.allocSymbolic(.{ .app = .{
                    .term_id = app.term_id,
                    .args = args,
                } });
            },
        };
    }

    fn symbolicContainsBinder(
        self: *RuleMatchSession,
        symbolic: *const SymbolicExpr,
        target: usize,
    ) bool {
        return switch (symbolic.*) {
            .binder => |idx| idx == target,
            .fixed => false,
            .dummy => false,
            .app => |app| blk: {
                for (app.args) |arg| {
                    if (self.symbolicContainsBinder(arg, target)) {
                        break :blk true;
                    }
                }
                break :blk false;
            },
        };
    }

    fn symbolicContainsDummy(
        self: *RuleMatchSession,
        symbolic: *const SymbolicExpr,
        target: usize,
    ) bool {
        return switch (symbolic.*) {
            .binder => false,
            .fixed => false,
            .dummy => |slot| slot == target,
            .app => |app| blk: {
                for (app.args) |arg| {
                    if (self.symbolicContainsDummy(arg, target)) {
                        break :blk true;
                    }
                }
                break :blk false;
            },
        };
    }
};

pub const NormalizedComparison = struct {
    session: *RuleMatchSession,
    view: NormalizedView,
    expected_expr: ExprId,
    actual_expr: ExprId,

    pub fn deinit(self: *NormalizedComparison) void {
        self.view.deinit(self.session.shared.allocator);
    }

    pub fn mirrorTheorem(self: *NormalizedComparison) *TheoremContext {
        return &self.view.mirror.theorem;
    }

    pub fn finish(
        self: *NormalizedComparison,
        normalized_expected: ExprId,
        normalized_actual: ExprId,
    ) anyerror!bool {
        return try self.session.matchNormalizedPattern(
            &self.view,
            normalized_expected,
            normalized_actual,
        );
    }
};

fn boundValueMode(bound: BoundValue) Types.BindingMode {
    return switch (bound) {
        .concrete => |concrete| concrete.mode,
        .symbolic => |symbolic| symbolic.mode,
    };
}

fn samePlaceholderTarget(
    lhs: NormalizedPlaceholderTarget,
    rhs: NormalizedPlaceholderTarget,
) bool {
    return switch (lhs) {
        .binder => |idx| switch (rhs) {
            .binder => |rhs_idx| idx == rhs_idx,
            .symbolic_slot, .hole => false,
        },
        .symbolic_slot => |idx| switch (rhs) {
            .binder, .hole => false,
            .symbolic_slot => |rhs_idx| idx == rhs_idx,
        },
        .hole => |sort_name| switch (rhs) {
            .binder, .symbolic_slot => false,
            .hole => |rhs_sort| std.mem.eql(
                u8,
                sort_name,
                rhs_sort,
            ),
        },
    };
}
