//! Explanation extraction for the `conversion?` egraph: renders the
//! union-forest path between two resolved terms as a sequence of
//! single-rule rewrite `Step`s. `EGraph.explain` (in `egraph.zig`) is the
//! entry point; it builds an `ExplainCtx` over the saturated graph and the
//! rule slice. The step vocabulary defined here (`Term`, `Step`,
//! `BindingValue`, `ExplainOptions`) is re-exported by `egraph.zig`, so
//! drivers keep a single egraph import.

const std = @import("std");
const TemplateExpr = @import("../../../rules.zig").TemplateExpr;

const eg_mod = @import("../egraph.zig");
const EGraph = eg_mod.EGraph;
const EClassId = eg_mod.EClassId;
const ENodeId = eg_mod.ENodeId;
const LeafId = eg_mod.LeafId;
const Child = eg_mod.Child;
const ENode = eg_mod.ENode;
const Rule = eg_mod.Rule;
const Restriction = eg_mod.Restriction;
const BlockedLift = eg_mod.BlockedLift;
const Justification = eg_mod.Justification;
const SpliceJust = eg_mod.SpliceJust;
const SpliceExpansion = eg_mod.SpliceExpansion;
const ExplEdge = eg_mod.ExplEdge;
const PremiseJust = eg_mod.PremiseJust;
const justEndpoints = eg_mod.justEndpoints;

/// A resolved term: a concrete tree of graph nodes, one representative per
/// e-class hole. `children` parallels the node's children; entries are null
/// at bound positions (the atom is part of the node identity). For a bag
/// node, `children` parallels the node's sorted members (all non-null) and
/// the term denotes the right-nested comb over them in that order.
pub const Term = struct {
    node: ENodeId,
    children: []const ?*const Term,
};

/// Stands in a pattern target where the rule has a variable: whatever
/// member of the class the chain shows there will do. Never read as a
/// term; `alignChildren` and `concretize` replace it.
const free_slot_storage: Term = .{
    .node = std.math.maxInt(ENodeId),
    .children = &.{},
};
const free_slot: *const Term = &free_slot_storage;

/// `step` read the other way round.
fn flipStep(step: Step) Step {
    return .{
        .source = step.source,
        .needs_symm = !step.needs_symm,
        .position = step.position,
        .before = step.after,
        .after = step.before,
        .bindings = step.bindings,
        .bag = if (step.bag) |bag| .{
            .matched_before = bag.matched_after,
            .matched_after = bag.matched_before,
        } else null,
        .premises = step.premises,
    };
}

/// Structural term equality. Anchor node ids are NOT compared: duplicate
/// stored nodes with one canonical shape (the residue of congruence
/// rebuilds) denote the same term.
pub fn termEql(eg: *const EGraph, a: *const Term, b: *const Term) bool {
    // Terms share their parts: one part may stand in very many places.
    if (a == b) return true;
    const na = eg.nodes.items[a.node].node;
    const nb = eg.nodes.items[b.node].node;
    switch (na) {
        .leaf => |leaf| return nb == .leaf and nb.leaf == leaf,
        .bag => |ab| {
            if (nb != .bag) return false;
            if (ab.term_id != nb.bag.term_id) return false;
            if (a.children.len != b.children.len) return false;
            for (a.children, b.children) |ca, cb| {
                if (!termEql(eg, ca.?, cb.?)) return false;
            }
            return true;
        },
        .app => |aa| {
            if (nb != .app) return false;
            const ba = nb.app;
            if (aa.term_id != ba.term_id) return false;
            if (aa.children.len != ba.children.len) return false;
            for (aa.children, ba.children, a.children, b.children) |
                ca,
                cb,
                ta,
                tb,
            | {
                switch (ca) {
                    .bound => |leaf| {
                        if (cb != .bound or cb.bound != leaf) return false;
                    },
                    .class => {
                        if (cb != .class) return false;
                        if (!termEql(eg, ta.?, tb.?)) return false;
                    },
                }
            }
            return true;
        },
    }
}

/// Same head, same bound atoms, same child classes: the two nodes denote
/// the same e-node shape (possibly as duplicate stored entries).
fn nodeShapeEql(eg: *const EGraph, n1: ENodeId, n2: ENodeId) bool {
    if (n1 == n2) return true;
    const a = eg.nodes.items[n1].node;
    const b = eg.nodes.items[n2].node;
    switch (a) {
        .leaf => |leaf| return b == .leaf and b.leaf == leaf,
        .bag => |ab| {
            if (b != .bag) return false;
            const bb = b.bag;
            if (ab.term_id != bb.term_id) return false;
            if (ab.members.len != bb.members.len) return false;
            for (ab.members, bb.members) |ma, mb| {
                if (eg.find(ma) != eg.find(mb)) return false;
            }
            return true;
        },
        .app => |aa| {
            if (b != .app) return false;
            const ba = b.app;
            if (aa.term_id != ba.term_id) return false;
            if (aa.children.len != ba.children.len) return false;
            for (aa.children, ba.children) |ca, cb| {
                switch (ca) {
                    .bound => |leaf| {
                        if (cb != .bound or cb.bound != leaf) return false;
                    },
                    .class => |c| {
                        if (cb != .class) return false;
                        if (eg.find(c) != eg.find(cb.class)) return false;
                    },
                }
            }
            return true;
        },
    }
}

/// A rendered rule-binder assignment for one extracted step.
pub const BindingValue = union(enum) {
    term: *const Term,
    bound: LeafId,
};

/// One extracted rewrite at `position`, turning the redex `before` into
/// `after`. A `.rule` step applies the `@conversion` theorem (right-to-left
/// when `needs_symm`) with `bindings`; a `.pool_equation` step is the
/// reference-pool entry's own `rel(lhs, rhs)` fact, cited directly
/// (through `symm` when `needs_symm`).
pub const Step = struct {
    pub const Source = union(enum) {
        /// The `@conversion` theorem's rule id (caller tag, opaque here).
        rule: u32,
        /// Index into the driver's reference pool.
        pool_equation: u32,
        /// A splice-edge re-tree: `before` and `after` are the same member
        /// multiset grouped differently; the lowering is a pure AC
        /// alignment (no theorem cited).
        ac_flatten,
        /// `before` and `after` are related because their images under
        /// an `EGraph.image_heads` term are: the one premise proves the
        /// images related, and its line is the step's (the relation of
        /// `before` and `after` is defined as that statement).
        image,
    };

    /// Present when an endpoint of a `.rule` step is a bag: the member
    /// indices of that endpoint's children the rule instance covers. The
    /// complement (identical on both sides) is the extension the lowering
    /// re-trees around the instance. Empty for a non-bag endpoint (the
    /// whole term is the instance).
    pub const BagInfo = struct {
        matched_before: []const u32,
        matched_after: []const u32,
    };

    source: Source,
    needs_symm: bool,
    /// Argument-index path from the formula root to the redex (for a bag
    /// term, a component is a member index of the canonical comb).
    position: []const u32,
    before: *const Term,
    after: *const Term,
    /// Indexed by rule binder; entries the rule never bound are null.
    bindings: []const ?BindingValue,
    bag: ?BagInfo = null,
    /// For a `.rule` step of a conditional rule: one proof per premise,
    /// in the rule's hypothesis order. Empty for an unconditional rule.
    premises: []const PremiseProof = &.{},

    /// How one premise of a conditional-rule step is established. A
    /// `.fact` premise is proven by the pool entry at `pool_index`:
    /// `steps` convert the entry's written formula (`from`) into the
    /// premise instance (`to`), and the lowering carries the fact across
    /// with the sort's transport (an empty chain with identical
    /// endpoints cites the entry directly). An `.equation` premise
    /// `rel(from, to)` is proven by `steps` alone (an empty chain is a
    /// `refl`).
    pub const PremiseProof = struct {
        kind: Rule.Premise.Kind,
        pool_index: u32,
        from: *const Term,
        to: *const Term,
        steps: []const Step,
    };
};

pub const ExplainOptions = struct {
    /// Give up (clean miss) beyond this many extracted steps.
    max_steps: usize = 512,
    /// Recursion cap over forest stitching + congruence descent.
    max_depth: usize = 64,
    /// Total route attempts across the extraction. Failed routes roll
    /// their steps back (so `max_steps` does not bound cumulative work),
    /// and each failing pair retries up to two detours — an adversarial
    /// nest of failing pairs could otherwise branch exponentially. Far
    /// above any legitimate chain (which needs about one attempt per
    /// alignment).
    max_routes: usize = 4096,
};

const Traversed = struct {
    just: Justification,
    /// True when the traversal runs the justification's semantic direction
    /// (endpoint a -> endpoint b).
    forward: bool,
};

const AlignKey = struct {
    from: ENodeId,
    to: ENodeId,
};

pub const ExplainCtx = struct {
    eg: *EGraph,
    rules: []const Rule,
    opts: ExplainOptions,
    /// Set for a premise sub-explanation: only union edges of age below
    /// this (recorded before the conditional rule fired) may be
    /// traversed, so a premise is never proven through the union it
    /// licensed or anything later. Null = the whole forest.
    age_bound: ?u32 = null,
    steps: std.ArrayListUnmanaged(Step) = .empty,
    depth: usize = 0,
    /// Route attempts consumed (successful and rolled-back alike); see
    /// `ExplainOptions.max_routes`.
    routes: usize = 0,
    /// (from node, to node) alignment subgoals currently active on the
    /// recursion stack. Re-entering the same node-pair means the forest-path /
    /// re-anchoring is circling a cyclic e-class (idempotence / absorption
    /// unions merge a class into a same-head compound containing itself);
    /// cutting the re-entry keeps extraction well-founded.
    active: std.AutoHashMapUnmanaged(AlignKey, void) = .{},
    /// Pattern targets that still hold a free slot somewhere at their own
    /// level (see `patternTarget`).
    partials: std.AutoHashMapUnmanaged(*const Term, void) = .{},
    /// Atoms no step at the current position may mention on either side:
    /// the bound variables of every enclosing node whose `@congr` rule
    /// keeps the descended child apart from them (see `alignChildren`).
    lift_avoid: std.ArrayListUnmanaged(LeafId) = .empty,
    /// Parallel to `lift_avoid`: the node restriction that pushed each
    /// atom, for the miss report (`EGraph.explain_blocked`).
    lift_avoid_origin: std.ArrayListUnmanaged(BlockedLift) = .empty,
    /// The variables bound above the current position that a part of
    /// the statement's surroundings must avoid there (see
    /// `EGraph.scoped_slots`): a fact resting on that part where it
    /// mentions one cannot be cited (see `factInScope`).
    scope: std.ArrayListUnmanaged(ScopeEntry) = .empty,
    /// Interned avoid-masks: sorted atom lists a representative's subtree
    /// must not mention. Index 0 is always the empty mask.
    mask_atoms: std.ArrayListUnmanaged([]const LeafId) = .empty,
    /// Masks whose extraction fixpoint has run.
    masks_computed: std.AutoArrayHashMapUnmanaged(u32, void) = .{},
    /// Extraction state: minimal-size representative per (class root,
    /// avoid-mask). Restricted rule binders extract under a nonzero mask
    /// so the cited term satisfies the instance's disjointness
    /// conditions; everything else uses mask 0.
    class_cost: std.AutoArrayHashMapUnmanaged(u64, usize) = .{},
    class_best: std.AutoArrayHashMapUnmanaged(u64, ENodeId) = .{},
    class_term: std.AutoArrayHashMapUnmanaged(u64, *const Term) = .{},
    /// Per-binder term overrides for the rule edge currently rendering
    /// its endpoints (null outside `renderRuleEndpoints`). A residual
    /// binder claimed member-wise as a same-head sub-bag must render as
    /// that exact bag term EVERYWHERE in the edge — endpoint children,
    /// the opposite endpoint's pattern rendering, and the step bindings —
    /// or the lowering's rule-instance seam cannot align (the class's
    /// minimal representative may not even share the bag's head).
    rule_binder_terms: ?[]?*const Term = null,
    /// The unions under explanation: for each alignment in flight between
    /// two distinct nodes, the union that first made them one class (its
    /// place in the union log). Classes are read as they stand at the
    /// end, but an equation that only holds through one of these unions
    /// may not be taken as known while that union is being explained —
    /// `x` may not stand in for `y` in a step towards `x = y`. Consulted
    /// wherever rendering asks whether two nodes are one class
    /// (`knownJoined`).
    in_flight: std.ArrayListUnmanaged(u32) = .empty,
    /// `birthTerm` results by node.
    birth_terms: std.AutoHashMapUnmanaged(ENodeId, *const Term) = .{},
    /// Second-pass extraction (see `EGraph.explain`): the destination of
    /// the alignment in flight stands in for every member of a
    /// self-containing class rendered under it (`memberTerm`). Off in
    /// the first pass, so every chain the default representatives can
    /// extract stays identical.
    destination_mode: bool = false,
    /// Rule edges first try bindings that keep their endpoints liftable
    /// (`liftableMasks`). The preference is per edge, so a chain whose
    /// endpoint itself holds a node no step may enter can need the plain
    /// rendering instead; `EGraph.explain` retries with this off.
    prefer_liftable: bool = true,
    /// Destination term of the alignment in flight on a self-containing
    /// class, by class root; see `memberTerm`.
    route_targets: std.AutoHashMapUnmanaged(EClassId, *const Term) = .{},
    /// Memo for `classSelfContaining`, by class root.
    self_containing: std.AutoHashMapUnmanaged(EClassId, bool) = .{},
    /// Lazily built child-class adjacency (root -> roots of every member
    /// node's children), for `classSelfContaining`.
    class_children: ?std.AutoHashMapUnmanaged(
        EClassId,
        std.ArrayListUnmanaged(EClassId),
    ) = null,
    /// Set when a rendering took a route target: such a term is not the
    /// class representative and must not be memoized as one.
    route_target_used: bool = false,
    /// Lazily built undirected adjacency over forest + alternate edges;
    /// see `routeAdj`.
    route_adj: ?[]std.ArrayListUnmanaged(RouteEdge) = null,
    /// Lazily computed per-rule-slot single-orientation flags; see
    /// `ruleDirected`.
    rule_directed: ?[]const bool = null,
    /// Reused `weightedPath` scratch (one distance/backlink slot per
    /// node); allocated once, wiped per call — the weighted search runs
    /// on every alignment.
    dijkstra: ?struct {
        dist: []usize,
        prev: []?WeightedPrev,
    } = null,

    fn allocator(self: *ExplainCtx) std.mem.Allocator {
        return self.eg.allocator;
    }

    fn maskedKey(root: EClassId, mask_id: u32) u64 {
        return (@as(u64, mask_id) << 32) | root;
    }

    fn maskContains(atoms: []const LeafId, leaf: LeafId) bool {
        return std.mem.indexOfScalar(LeafId, atoms, leaf) != null;
    }

    /// Intern a sorted, deduplicated atom list. Linear scan: distinct
    /// masks per explanation are few (one per restricted atom set).
    fn internMask(self: *ExplainCtx, atoms: []const LeafId) !u32 {
        if (self.mask_atoms.items.len == 0) {
            try self.mask_atoms.append(self.allocator(), &.{});
        }
        for (self.mask_atoms.items, 0..) |existing, idx| {
            if (std.mem.eql(LeafId, existing, atoms)) return @intCast(idx);
        }
        try self.mask_atoms.append(
            self.allocator(),
            try self.allocator().dupe(LeafId, atoms),
        );
        return @intCast(self.mask_atoms.items.len - 1);
    }

    fn maskAtoms(self: *const ExplainCtx, mask_id: u32) []const LeafId {
        if (mask_id == 0) return &.{};
        return self.mask_atoms.items[mask_id];
    }

    /// Fixpoint pass computing, per class root, the minimal-size member
    /// node (ties broken by first node id) whose subtree avoids the
    /// mask's atoms. Well-founded by construction: a best node's children
    /// always have strictly smaller cost. Classes with no avoiding
    /// member simply get no entry (`classTerm` then returns null).
    fn ensureExtraction(self: *ExplainCtx, mask_id: u32) !void {
        const gop = try self.masks_computed.getOrPut(
            self.allocator(),
            mask_id,
        );
        if (gop.found_existing) return;
        const atoms = self.maskAtoms(mask_id);
        while (true) {
            var changed = false;
            node_loop: for (self.eg.nodes.items, 0..) |stored, node_id| {
                var cost: usize = 1;
                switch (stored.node) {
                    // Mirrors the dep gate's `leafAvoids`: a leaf is
                    // masked out when it IS a masked atom or its declared
                    // deps include one (a `(m: tm y)` theorem variable
                    // never renders where y must be avoided).
                    .leaf => |leaf| for (atoms) |atom| {
                        if (!self.eg.leafAvoids(leaf, atom)) {
                            continue :node_loop;
                        }
                    },
                    .app => |app| for (app.children) |child| {
                        switch (child) {
                            .bound => |leaf| if (maskContains(atoms, leaf)) {
                                continue :node_loop;
                            },
                            .class => |c| {
                                const child_cost = self.class_cost.get(
                                    maskedKey(self.eg.find(c), mask_id),
                                ) orelse continue :node_loop;
                                cost += child_cost;
                            },
                        }
                    },
                    .bag => |bag| for (bag.members) |member| {
                        const child_cost = self.class_cost.get(
                            maskedKey(self.eg.find(member), mask_id),
                        ) orelse continue :node_loop;
                        cost += child_cost;
                    },
                }
                const root = self.eg.find(stored.class);
                const key = maskedKey(root, mask_id);
                const cost_gop = try self.class_cost.getOrPut(
                    self.allocator(),
                    key,
                );
                if (!cost_gop.found_existing or cost < cost_gop.value_ptr.*) {
                    cost_gop.value_ptr.* = cost;
                    try self.class_best.put(
                        self.allocator(),
                        key,
                        @intCast(node_id),
                    );
                    changed = true;
                }
            }
            if (!changed) break;
        }
    }

    /// The extracted representative term of a class under an avoid-mask
    /// (memoized per root and mask). Null when the class has no member
    /// avoiding the masked atoms.
    fn classTerm(
        self: *ExplainCtx,
        class: EClassId,
        mask_id: u32,
    ) error{OutOfMemory}!?*const Term {
        try self.ensureExtraction(mask_id);
        const key = maskedKey(self.eg.find(class), mask_id);
        if (self.class_term.get(key)) |term| return term;
        const best = self.class_best.get(key) orelse return null;
        const outer_used = self.route_target_used;
        self.route_target_used = false;
        const term = (try self.termForNode(best, mask_id)) orelse return null;
        const used = self.route_target_used;
        self.route_target_used = outer_used or used;
        if (!used) try self.class_term.put(self.allocator(), key, term);
        return term;
    }

    /// The rendering of a class in a member position: the destination of
    /// the alignment in flight on that class when one is registered (a
    /// self-containing class, see `explainTerms`), else the class
    /// representative. The representative of a self-containing class is
    /// the chain's own source; rendering it inside a route endpoint
    /// re-poses the alignment one position deeper, which the active
    /// guard then kills. The destination is where the chain ends anyway,
    /// so the residual obligation at that position is trivial.
    fn memberTerm(
        self: *ExplainCtx,
        class: EClassId,
        mask_id: u32,
    ) error{OutOfMemory}!?*const Term {
        if (self.route_targets.get(self.eg.find(class))) |target| {
            if (self.termAvoidsAtoms(target, self.maskAtoms(mask_id))) {
                self.route_target_used = true;
                return target;
            }
        }
        return try self.classTerm(class, mask_id);
    }

    /// Whether a member node's subtree reaches the class itself
    /// (`-(p/3)³ = (q/2)² + -(q/2)² + -(p/3)³` after a cancellation).
    /// Memoized per root over a lazily built child-class adjacency; the
    /// graph is fixed during extraction.
    fn classSelfContaining(
        self: *ExplainCtx,
        root: EClassId,
    ) error{OutOfMemory}!bool {
        if (self.self_containing.get(root)) |known| return known;
        const adj = try self.classChildren();
        const alloc = self.allocator();
        var seen: std.AutoHashMapUnmanaged(EClassId, void) = .{};
        defer seen.deinit(alloc);
        var stack: std.ArrayListUnmanaged(EClassId) = .empty;
        defer stack.deinit(alloc);
        if (adj.get(root)) |children| {
            try stack.appendSlice(alloc, children.items);
        }
        var found = false;
        while (stack.pop()) |class| {
            if (class == root) {
                found = true;
                break;
            }
            if ((try seen.getOrPut(alloc, class)).found_existing) continue;
            if (adj.get(class)) |children| {
                try stack.appendSlice(alloc, children.items);
            }
        }
        try self.self_containing.put(alloc, root, found);
        return found;
    }

    fn classChildren(
        self: *ExplainCtx,
    ) error{OutOfMemory}!*std.AutoHashMapUnmanaged(
        EClassId,
        std.ArrayListUnmanaged(EClassId),
    ) {
        if (self.class_children == null) {
            const alloc = self.allocator();
            var adj: std.AutoHashMapUnmanaged(
                EClassId,
                std.ArrayListUnmanaged(EClassId),
            ) = .{};
            for (self.eg.nodes.items) |stored| {
                const root = self.eg.find(stored.class);
                const gop = try adj.getOrPut(alloc, root);
                if (!gop.found_existing) gop.value_ptr.* = .empty;
                switch (stored.node) {
                    .leaf => {},
                    .app => |app| for (app.children) |child| switch (child) {
                        .bound => {},
                        .class => |c| try gop.value_ptr.append(
                            alloc,
                            self.eg.find(c),
                        ),
                    },
                    .bag => |bag| for (bag.members) |member| {
                        try gop.value_ptr.append(alloc, self.eg.find(member));
                    },
                }
            }
            self.class_children = adj;
        }
        return &self.class_children.?;
    }

    /// A resolved term with `node` at the top and extracted representatives
    /// below, all avoiding the mask's atoms.
    fn termForNode(
        self: *ExplainCtx,
        node_id: ENodeId,
        mask_id: u32,
    ) error{OutOfMemory}!?*const Term {
        const node = self.eg.nodes.items[node_id].node;
        const children: []?*const Term = switch (node) {
            .leaf => &.{},
            .bag => |bag| blk: {
                const children = try self.allocator().alloc(
                    ?*const Term,
                    bag.members.len,
                );
                for (bag.members, 0..) |member, idx| {
                    children[idx] = (try self.memberTerm(
                        member,
                        mask_id,
                    )) orelse return null;
                }
                break :blk children;
            },
            .app => |app| blk: {
                const children = try self.allocator().alloc(
                    ?*const Term,
                    app.children.len,
                );
                for (app.children, 0..) |child, idx| {
                    children[idx] = switch (child) {
                        .bound => null,
                        .class => |c| (try self.memberTerm(c, mask_id)) orelse {
                            return null;
                        },
                    };
                }
                break :blk children;
            },
        };
        const term = try self.allocator().create(Term);
        term.* = .{ .node = node_id, .children = children };
        return term;
    }

    /// Path between two same-class nodes in the explanation forest, as
    /// justifications tagged with traversal direction.
    fn forestPath(
        self: *ExplainCtx,
        n1: ENodeId,
        n2: ENodeId,
    ) !?[]const Traversed {
        const alloc = self.allocator();
        // Ancestor chain of n1 with positions for LCA lookup.
        var chain1_nodes: std.ArrayListUnmanaged(ENodeId) = .empty;
        var chain1_edges: std.ArrayListUnmanaged(ExplEdge) = .empty;
        var positions: std.AutoArrayHashMapUnmanaged(ENodeId, usize) = .{};
        var current = n1;
        while (true) {
            try positions.put(alloc, current, chain1_nodes.items.len);
            try chain1_nodes.append(alloc, current);
            const edge = self.eg.expl_parent.items[current] orelse break;
            // An over-age edge ends the usable ancestor chain: whatever
            // lies above it was joined too late for this explanation.
            if (!self.edgeInAge(edge.age)) break;
            try chain1_edges.append(alloc, edge);
            current = edge.to;
        }
        // Walk up from n2 until the chains meet.
        var chain2_edges: std.ArrayListUnmanaged(ExplEdge) = .empty;
        var lca_pos: usize = undefined;
        current = n2;
        while (true) {
            if (positions.get(current)) |pos| {
                lca_pos = pos;
                break;
            }
            const edge = self.eg.expl_parent.items[current] orelse {
                return null;
            };
            if (!self.edgeInAge(edge.age)) return null;
            try chain2_edges.append(alloc, edge);
            current = edge.to;
        }

        var path: std.ArrayListUnmanaged(Traversed) = .empty;
        for (chain1_edges.items[0..lca_pos]) |edge| {
            // Traversed child -> parent: as stored.
            try path.append(alloc, .{
                .just = edge.just,
                .forward = edge.forward,
            });
        }
        var idx = chain2_edges.items.len;
        while (idx > 0) {
            idx -= 1;
            // Traversed parent -> child: reversed.
            const edge = chain2_edges.items[idx];
            try path.append(alloc, .{
                .just = edge.just,
                .forward = !edge.forward,
            });
        }
        return path.items;
    }

    fn pushPos(
        self: *ExplainCtx,
        pos: []const u32,
        idx: u32,
    ) ![]const u32 {
        const extended = try self.allocator().alloc(u32, pos.len + 1);
        @memcpy(extended[0..pos.len], pos);
        extended[pos.len] = idx;
        return extended;
    }

    /// Emit the steps rewriting `from` into exactly `to` at `pos`. Returns
    /// false to give up (caps or an unexplainable gap) — the caller treats
    /// the whole extraction as a miss.
    /// Re-pair a seed-time term's children with its nodes' current member
    /// order. Bag members re-sort in place as unions land, so a Term built
    /// before saturation may no longer parallel its node. Children are
    /// reused verbatim (they pin the written formula's representatives) —
    /// only the bag-level pairing moves. Null when no pairing exists: a
    /// splice changed the member count, or a member's class drifted away
    /// from every child (the caller treats the edge as unexplainable).
    pub fn refreshSeedTerm(
        self: *ExplainCtx,
        term: *const Term,
    ) error{OutOfMemory}!?*const Term {
        if (self.eg.ac_heads.count() == 0) return term;
        switch (self.eg.nodes.items[term.node].node) {
            .leaf => return term,
            .app => {
                var children: ?[]?*const Term = null;
                for (term.children, 0..) |maybe_child, idx| {
                    const child = maybe_child orelse continue;
                    const fixed = (try self.refreshSeedTerm(child)) orelse {
                        return null;
                    };
                    if (fixed == child) continue;
                    if (children == null) {
                        children = try self.allocator().dupe(
                            ?*const Term,
                            term.children,
                        );
                    }
                    children.?[idx] = fixed;
                }
                const updated = children orelse return term;
                const copy = try self.allocator().create(Term);
                copy.* = .{ .node = term.node, .children = updated };
                return copy;
            },
            .bag => |bag| {
                if (term.children.len != bag.members.len) return null;
                const children = try self.allocator().alloc(
                    ?*const Term,
                    bag.members.len,
                );
                @memset(children, null);
                for (term.children) |maybe_child| {
                    const child = maybe_child orelse return null;
                    const fixed = (try self.refreshSeedTerm(child)) orelse {
                        return null;
                    };
                    const root = self.eg.find(
                        self.eg.nodes.items[fixed.node].class,
                    );
                    var placed = false;
                    for (bag.members, 0..) |member, idx| {
                        if (children[idx] != null) continue;
                        if (self.eg.find(member) != root) continue;
                        children[idx] = fixed;
                        placed = true;
                        break;
                    }
                    if (!placed) return null;
                }
                const copy = try self.allocator().create(Term);
                copy.* = .{ .node = term.node, .children = children };
                return copy;
            },
        }
    }

    pub fn explainTerms(
        self: *ExplainCtx,
        from: *const Term,
        to: *const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        if (self.steps.items.len > self.opts.max_steps) return false;
        if (self.depth >= self.opts.max_depth) return false;
        self.depth += 1;
        defer self.depth -= 1;

        // The two nodes became one class at some union: nothing that
        // rests on that union may be taken as known while it is being
        // explained (see `in_flight`).
        const flight_mark = self.in_flight.items.len;
        defer self.in_flight.shrinkRetainingCapacity(flight_mark);
        if (from.node != to.node) {
            if (self.joinAge(from.node, to.node)) |joined| {
                try self.in_flight.append(self.allocator(), joined);
            }
        }

        if (nodeShapeEql(self.eg, from.node, to.node)) {
            if (from.node == to.node) {
                return try self.alignChildren(from, to, pos);
            }
            // Shape equality reads the FINAL union-find. Two nodes whose
            // children joined only after the nodes did (`f ∘ x` and
            // `f ∘ y` under a pool equation between them, once `x = y`)
            // are not equal by their children: that is the route search's
            // business. So are two nodes under a head no `@congr` rule
            // lifts through: equal children never joined them, and no
            // line could say they did.
            if (self.eg.congruenceAllowed(self.eg.nodes.items[from.node].node) and
                self.childrenKnownEqual(from, to) and
                !self.imagesJoinedArguments(from.node, to.node))
            {
                const mark = self.steps.items.len;
                if (try self.alignChildren(from, to, pos)) return true;
                self.steps.shrinkRetainingCapacity(mark);
            }
        }

        // Guard against re-entering the same node-pair alignment while it is
        // already on the recursion stack. Idempotence / absorption unions make
        // an e-class self-containing (a same-head compound whose child is the
        // class itself, e.g. `(hZ:x0)+(hZ:x0) = hZ:x0`); aligning the minimal
        // form to that compound then re-poses the identical `(from, to)`
        // subgoal one position deeper, expanding without bound. A genuinely
        // nested repeat of one node-pair only arises from such self-reference,
        // so cutting it keeps extraction well-founded (finite: at most one
        // active entry per ordered node-pair).
        const key = AlignKey{ .from = from.node, .to = to.node };
        if (self.active.contains(key)) return false;
        try self.active.put(self.allocator(), key, {});
        defer _ = self.active.remove(key);

        // In destination mode, the outermost alignment on a
        // self-containing class registers its destination for every
        // member of the class rendered while it is in flight (see
        // `memberTerm`); nested alignments on the class are route
        // endpoints on the way to that destination.
        const route_root = self.eg.find(self.eg.nodes.items[to.node].class);
        const registers_target = self.destination_mode and
            !self.partials.contains(to) and
            !self.route_targets.contains(route_root) and
            try self.classSelfContaining(route_root);
        if (registers_target) {
            try self.route_targets.put(self.allocator(), route_root, to);
        }
        defer if (registers_target) {
            _ = self.route_targets.remove(route_root);
        };
        return try self.explainRoutes(from, to, pos);
    }

    /// The two route attempts of an alignment, in order.
    fn explainRoutes(
        self: *ExplainCtx,
        from: *const Term,
        to: *const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        // Primary route: cheapest over the full recorded edge graph
        // (forest + no-op alternates), where cost prefers traversing
        // directed rules along their enrolled (reducing) direction. The
        // union forest's tree route is union-recording order and can
        // wander through expand/re-contract cycles the lowering then pays
        // for line by line; the weighted route states the same conversion
        // through the reductions, each cited as its rule is stated.
        const path = try self.fuseImages(
            (try self.weightedPath(from.node, to.node)) orelse return false,
        );
        const mark = self.steps.items.len;
        if (try self.processPath(from, to, path, pos)) return true;
        self.steps.shrinkRetainingCapacity(mark);

        // A route can be inherently circular on a self-containing class:
        // an edge on the path re-poses the path's own endpoints as its
        // child obligation (e.g. an assoc instance whose subterm slot
        // holds the very sum being aligned). Retry with the forest's tree
        // route — a differently-shaped detour is exactly what escapes
        // the circularity.
        const tree = try self.fuseImages(
            (try self.forestPath(from.node, to.node)) orelse return false,
        );
        if (sameRoute(path, tree)) return false;
        if (try self.processPath(from, to, tree, pos)) return true;
        self.steps.shrinkRetainingCapacity(mark);
        return false;
    }

    /// `path` with each run of joins through one image node read as one
    /// join. `x ~ c` because `f x ~ f c`, then `c ~ y` because
    /// `f c ~ f y`, is `x ~ y` because `f x ~ f y`: the joins record that
    /// the images were one class, not how, and the proof that `f x` and
    /// `f y` are need not pass through `f c`.
    fn fuseImages(
        self: *ExplainCtx,
        path: []const Traversed,
    ) error{OutOfMemory}![]const Traversed {
        var out: std.ArrayListUnmanaged(Traversed) = .empty;
        try out.ensureTotalCapacityPrecise(self.allocator(), path.len);
        for (path) |edge| {
            if (out.items.len != 0) {
                const last = &out.items[out.items.len - 1];
                if (fusedImage(last.*, edge)) |joined| {
                    last.* = joined;
                    continue;
                }
            }
            out.appendAssumeCapacity(edge);
        }
        return out.items;
    }

    /// The one join two image joins make when the second starts at the
    /// image node the first ends at. It holds once both do.
    fn fusedImage(first: Traversed, second: Traversed) ?Traversed {
        if (first.just != .image or second.just != .image) return null;
        const a = first.just.image;
        const b = second.just.image;
        if ((if (first.forward) a.right else a.left) !=
            (if (second.forward) b.left else b.right)) return null;
        return .{ .forward = true, .just = .{ .image = .{
            .left = if (first.forward) a.left else a.right,
            .right = if (second.forward) b.right else b.left,
            .left_arg = if (first.forward) a.left_arg else a.right_arg,
            .right_arg = if (second.forward) b.right_arg else b.left_arg,
            .fired_at = @max(a.fired_at, b.fired_at),
        } } };
    }

    /// Process one route's edges in order, then close the residual gap to
    /// `to`. Anchored endpoints keep the running term's node in lockstep
    /// with the route vertices, so the closing call reduces to the
    /// shape-equal fast path; it is a real re-alignment only when an
    /// endpoint fell back to class-anchored rendering.
    fn processPath(
        self: *ExplainCtx,
        from: *const Term,
        to: *const Term,
        path: []const Traversed,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        self.routes += 1;
        if (self.routes > self.opts.max_routes) return false;
        var current = from;
        var i: usize = 0;
        while (i < path.len) {
            const edge = path[i];
            if (!againstRule(edge)) {
                current = (try self.processEdge(current, edge, pos)) orelse {
                    return false;
                };
                i += 1;
                if (self.landedElsewhere(edge, current)) {
                    // The step wrote what the term showed, which is not
                    // the node the route went on from: plan again.
                    self.depth -= 1;
                    defer self.depth += 1;
                    return try self.explainTerms(current, to, pos);
                }
                continue;
            }
            // A stretch that runs against its rules: walk it from its far
            // end, with the rules, and flip the steps.
            var j = i + 1;
            var k = i + 1;
            while (k < path.len and !withRule(path[k])) : (k += 1) {
                if (againstRule(path[k])) j = k + 1;
            }
            const far_node = path[j - 1].just.rule.from_node;
            const given = j == path.len and to.node == far_node;
            if (given) try self.concretize(to);
            const far = if (given) to else try self.birthTerm(far_node);
            const mark = self.steps.items.len;
            var walked = far;
            var n = j;
            while (n > i) {
                n -= 1;
                const flipped = Traversed{
                    .just = path[n].just,
                    .forward = !path[n].forward,
                };
                walked = (try self.processEdge(walked, flipped, pos)) orelse {
                    return false;
                };
                if (self.landedElsewhere(flipped, walked)) break;
            }
            const walk = try self.allocator().dupe(
                Step,
                self.steps.items[mark..],
            );
            self.steps.shrinkRetainingCapacity(mark);
            if (!try self.explainTerms(current, walked, pos)) return false;
            var w = walk.len;
            while (w > 0) {
                w -= 1;
                try self.steps.append(self.allocator(), flipStep(walk[w]));
            }
            current = far;
            i = j;
        }
        return try self.explainTerms(current, to, pos);
    }

    /// A rule edge the route takes from the side the rule wrote to the
    /// side it matched.
    fn againstRule(edge: Traversed) bool {
        return edge.just == .rule and !edge.forward;
    }

    fn withRule(edge: Traversed) bool {
        return edge.just == .rule and edge.forward;
    }

    /// Whether a rule step, walked with its rule, left the chain at a
    /// term other than the node the edge was recorded to: the rule wrote
    /// what the term showed at its variables.
    fn landedElsewhere(
        self: *const ExplainCtx,
        edge: Traversed,
        landed: *const Term,
    ) bool {
        const rule_just = switch (edge.just) {
            .rule => |r| r,
            else => return false,
        };
        return !nodeShapeEql(self.eg, landed.node, rule_just.to_node);
    }

    /// The fixed structure of `pattern` standing at `node_id`, with a
    /// free slot wherever the rule has a variable bound to a class. Null
    /// when the node does not have that structure. `hint` is the term in
    /// hand at this position: a member it already shows is preferred.
    fn patternTarget(
        self: *ExplainCtx,
        node_id: ENodeId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        hint: ?*const Term,
    ) error{OutOfMemory}!?*const Term {
        const pattern_app = switch (pattern) {
            .app => |app| app,
            .binder => return null,
        };
        const member = switch (self.eg.nodes.items[node_id].node) {
            .app => |app| app,
            .leaf, .bag => return null,
        };
        if (member.term_id != pattern_app.term_id) return null;
        if (member.children.len != pattern_app.args.len) return null;
        // `alignChildren` keeps the slots it filled in a 64-bit mask.
        if (member.children.len > 64) return null;
        const children = try self.allocator().alloc(
            ?*const Term,
            member.children.len,
        );
        for (pattern_app.args, member.children, 0..) |sub, child, idx| {
            const shown = hintChild(hint, member.children.len, idx);
            switch (child) {
                .bound => |leaf| {
                    const b = switch (sub) {
                        .binder => |b| b,
                        .app => return null,
                    };
                    const binding = subst[b] orelse return null;
                    if (binding != .bound or binding.bound != leaf) return null;
                    children[idx] = null;
                },
                .class => |child_class| switch (sub) {
                    .binder => |b| {
                        const binding = subst[b] orelse return null;
                        if (!self.eg.bindingsCompatible(
                            binding,
                            .{ .class = child_class },
                        )) return null;
                        // What the chain shows here must be the variable's
                        // without the union under explanation.
                        if (binding == .class) {
                            if (shown) |term| {
                                if (!self.knownIn(term.node, binding.class)) {
                                    return null;
                                }
                            }
                        }
                        children[idx] = switch (binding) {
                            .class => free_slot,
                            // A bound variable in a term position is
                            // fixed structure: the variable itself.
                            .bound => (try self.bindingTerm(binding, 0)) orelse
                                return null,
                        };
                    },
                    .app => {
                        children[idx] = (try self.patternTargetIn(
                            child_class,
                            sub,
                            subst,
                            shown,
                        )) orelse return null;
                    },
                },
            }
        }
        const term = try self.allocator().create(Term);
        term.* = .{ .node = node_id, .children = children };
        try self.partials.put(self.allocator(), term, {});
        return term;
    }

    /// What `hint` shows at child `idx` of a node with `arity` children.
    fn hintChild(
        hint: ?*const Term,
        arity: usize,
        idx: usize,
    ) ?*const Term {
        const term = hint orelse return null;
        if (term.children.len != arity) return null;
        return term.children[idx];
    }

    /// `patternTarget` at a member of `class` that was built in the
    /// pattern's shape: the one `hint` shows, else the first.
    fn patternTargetIn(
        self: *ExplainCtx,
        class: EClassId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        hint: ?*const Term,
    ) error{OutOfMemory}!?*const Term {
        const root = self.eg.find(class);
        if (hint) |h| {
            const hint_root = self.eg.find(self.eg.nodes.items[h.node].class);
            if (hint_root == root and self.bornInstance(h.node, pattern, subst)) {
                if (try self.patternTarget(h.node, pattern, subst, h)) |term| {
                    return term;
                }
            }
        }
        const members = self.eg.class_index.get(root) orelse return null;
        for (members.items) |member_id| {
            if (!self.bornInstance(member_id, pattern, subst)) continue;
            if (try self.patternTarget(member_id, pattern, subst, null)) |term| {
                return term;
            }
        }
        return null;
    }

    /// Fill what is still free in a pattern target with the terms its
    /// nodes were built over.
    fn concretize(self: *ExplainCtx, term: *const Term) error{OutOfMemory}!void {
        if (!self.partials.remove(term)) return;
        const born = switch (self.eg.nodes.items[term.node].born) {
            .app => |app| app,
            .leaf, .bag => return,
        };
        const slots = @constCast(term.children);
        for (slots, 0..) |*slot, idx| {
            const child = slot.* orelse continue;
            if (child == free_slot) {
                slot.* = switch (born.children[idx]) {
                    .class => |c| try self.birthTerm(self.eg.class_node.items[c]),
                    .bound => null,
                };
            } else try self.concretize(child);
        }
    }

    const RouteEdge = struct {
        just: Justification,
        /// Traversal along this entry runs the justification's semantic
        /// direction (endpoint a -> endpoint b).
        forward: bool,
        to: ENodeId,
    };

    /// Undirected adjacency over the full recorded edge graph (forest +
    /// alternates); materialized only when a tree path fails.
    fn routeAdj(
        self: *ExplainCtx,
    ) error{OutOfMemory}![]std.ArrayListUnmanaged(RouteEdge) {
        if (self.route_adj) |adj| return adj;
        const adj = try self.allocator().alloc(
            std.ArrayListUnmanaged(RouteEdge),
            self.eg.nodes.items.len,
        );
        @memset(adj, .empty);
        for (self.eg.expl_parent.items) |maybe_edge| {
            const edge = maybe_edge orelse continue;
            try self.addRouteEdge(adj, edge.just, edge.age);
        }
        for (self.eg.alt_edges.items) |alt| {
            try self.addRouteEdge(adj, alt.just, alt.age);
        }
        self.route_adj = adj;
        return adj;
    }

    /// Whether an edge recorded at union index `age` may be traversed
    /// under this context's age bound.
    fn edgeInAge(self: *const ExplainCtx, age: u32) bool {
        const bound = self.age_bound orelse return true;
        return age < bound;
    }

    fn addRouteEdge(
        self: *ExplainCtx,
        adj: []std.ArrayListUnmanaged(RouteEdge),
        just: Justification,
        age: u32,
    ) error{OutOfMemory}!void {
        if (!self.edgeInAge(age)) return;
        const ends = justEndpoints(just);
        try adj[ends.a].append(self.allocator(), .{
            .just = just,
            .forward = true,
            .to = ends.b,
        });
        try adj[ends.b].append(self.allocator(), .{
            .just = just,
            .forward = false,
            .to = ends.a,
        });
    }

    /// Emission-cost heuristic for traversing one recorded edge. A
    /// directed rule (a `@compute` fold or a theorem enrolled in a
    /// single orientation) is cheap along its enrolled direction, where
    /// the lowering cites it as it is stated, and expensive against it,
    /// where the lowering must interpose the relation's `symm`.
    /// Everything else is plain route length.
    fn edgeCost(self: *ExplainCtx, re: RouteEdge) error{OutOfMemory}!usize {
        return switch (re.just) {
            .congruence, .splice => 1,
            .pool_equation, .image => 2,
            .rule => |r| blk: {
                const directed = try self.ruleDirected();
                if (!directed[r.rule_slot]) break :blk 2;
                break :blk if (re.forward) 1 else 6;
            },
        };
    }

    /// Per rule slot: enrolled in one direction only. Both orientations
    /// of a `both` enrollment land as two slots sharing a `rule_id`;
    /// `@compute` rules are single-orientation by construction.
    fn ruleDirected(self: *ExplainCtx) error{OutOfMemory}![]const bool {
        if (self.rule_directed) |directed| return directed;
        const directed = try self.allocator().alloc(bool, self.rules.len);
        var counts: std.AutoHashMapUnmanaged(u32, u32) = .{};
        defer counts.deinit(self.allocator());
        for (self.rules) |rule| {
            const gop = try counts.getOrPut(self.allocator(), rule.rule_id);
            if (!gop.found_existing) gop.value_ptr.* = 0;
            gop.value_ptr.* += 1;
        }
        for (self.rules, 0..) |rule, idx| {
            directed[idx] = rule.compute or
                counts.get(rule.rule_id).? == 1;
        }
        self.rule_directed = directed;
        return directed;
    }

    const WeightedPrev = struct {
        from: ENodeId,
        just: Justification,
        forward: bool,
    };

    const WeightedItem = struct {
        cost: usize,
        /// Monotone discovery counter: deterministic tie-break, and
        /// equal-cost pops settle in discovery order.
        seq: usize,
        node: ENodeId,

        fn order(_: void, a: @This(), b: @This()) std.math.Order {
            if (a.cost != b.cost) return std.math.order(a.cost, b.cost);
            return std.math.order(a.seq, b.seq);
        }
    };

    /// Cheapest route between two same-class nodes over forest +
    /// alternate edges under `edgeCost` (Dijkstra; deterministic:
    /// adjacency in recording order, ties by discovery order). Null when
    /// unreachable.
    fn weightedPath(
        self: *ExplainCtx,
        n1: ENodeId,
        n2: ENodeId,
    ) error{OutOfMemory}!?[]const Traversed {
        const adj = try self.routeAdj();
        const alloc = self.allocator();
        if (self.dijkstra == null) {
            self.dijkstra = .{
                .dist = try alloc.alloc(usize, adj.len),
                .prev = try alloc.alloc(?WeightedPrev, adj.len),
            };
        }
        const dist = self.dijkstra.?.dist;
        @memset(dist, std.math.maxInt(usize));
        const prev = self.dijkstra.?.prev;
        @memset(prev, null);
        var queue = std.PriorityQueue(WeightedItem, void, WeightedItem.order)
            .initContext({});
        defer queue.deinit(alloc);
        dist[n1] = 0;
        var seq: usize = 0;
        try queue.push(alloc, .{ .cost = 0, .seq = seq, .node = n1 });
        while (queue.pop()) |item| {
            if (item.cost > dist[item.node]) continue;
            if (item.node == n2) break;
            for (adj[item.node].items) |re| {
                const cost = item.cost + try self.edgeCost(re);
                if (cost >= dist[re.to]) continue;
                if (!self.edgeUsable(re.just)) continue;
                dist[re.to] = cost;
                prev[re.to] = .{
                    .from = item.node,
                    .just = re.just,
                    .forward = re.forward,
                };
                seq += 1;
                try queue.push(alloc, .{ .cost = cost, .seq = seq, .node = re.to });
            }
        }
        if (n1 != n2 and prev[n2] == null) return null;
        var route: std.ArrayListUnmanaged(Traversed) = .empty;
        var cursor = n2;
        while (cursor != n1) {
            const link = prev[cursor].?;
            try route.append(alloc, .{
                .just = link.just,
                .forward = link.forward,
            });
            cursor = link.from;
        }
        std.mem.reverse(Traversed, route.items);
        return route.items;
    }

    fn sameRoute(a: []const Traversed, b: []const Traversed) bool {
        if (a.len != b.len) return false;
        for (a, b) |x, y| {
            if (x.forward != y.forward) return false;
            if (!sameJust(x.just, y.just)) return false;
        }
        return true;
    }

    fn sameJust(a: Justification, b: Justification) bool {
        if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
        return switch (a) {
            .rule => |r| r.rule_slot == b.rule.rule_slot and
                r.from_node == b.rule.from_node and
                r.to_node == b.rule.to_node,
            .congruence => |c| c.left == b.congruence.left and
                c.right == b.congruence.right,
            .pool_equation => |eq| eq.pool_index ==
                b.pool_equation.pool_index,
            .splice => |sp| sp.from == b.splice.from and
                sp.to == b.splice.to,
            .image => |img| img.left == b.image.left and
                img.right == b.image.right,
        };
    }

    /// Same top node: recursively align differing child representatives.
    fn alignChildren(
        self: *ExplainCtx,
        from: *const Term,
        to: *const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        if (from.children.len != to.children.len) return false;
        // A pattern target takes whatever the chain shows where the rule
        // has a variable.
        const partial = self.partials.contains(to);
        const slots = @constCast(to.children);
        var filled: u64 = 0;
        var done = false;
        defer if (!done) {
            for (slots, 0..) |*slot, idx| {
                const bit = @as(u64, 1) << @intCast(idx);
                if (filled & bit != 0) slot.* = free_slot;
            }
        };
        const restrictions = self.liftRestrictions(from.node);
        const blocked_from = self.unliftable(from, restrictions);
        const blocked_to = if (partial)
            null
        else
            self.unliftable(to, restrictions);
        if (blocked_from orelse blocked_to) |blocked| {
            // No step lifts through this node: it aligns only when
            // nothing below it has to move.
            for (from.children, to.children, 0..) |fc, tc, idx| {
                const from_child = fc orelse continue;
                if (tc.? == free_slot) {
                    slots[idx] = from_child;
                    filled |= @as(u64, 1) << @intCast(idx);
                    continue;
                }
                if (self.partials.contains(tc.?) or
                    !termEql(self.eg, from_child, tc.?))
                {
                    self.noteBlocked(self.blockedAt(from.node, blocked));
                    return false;
                }
            }
            if (partial) _ = self.partials.remove(to);
            done = true;
            return true;
        }
        const scope_mark = self.scope.items.len;
        defer self.scope.shrinkRetainingCapacity(scope_mark);
        try self.pushScope(from.node);
        for (from.children, to.children, 0..) |fc, tc, idx| {
            const from_child = fc orelse continue;
            const to_child = tc.?;
            if (to_child == free_slot) {
                slots[idx] = from_child;
                filled |= @as(u64, 1) << @intCast(idx);
                continue;
            }
            if (!self.partials.contains(to_child) and
                termEql(self.eg, from_child, to_child)) continue;
            const child_pos = try self.pushPos(pos, @intCast(idx));
            const avoid_mark = self.lift_avoid.items.len;
            defer {
                self.lift_avoid.shrinkRetainingCapacity(avoid_mark);
                self.lift_avoid_origin.shrinkRetainingCapacity(avoid_mark);
            }
            try self.pushSlotAtoms(from.node, restrictions, @intCast(idx));
            if (!try self.explainTerms(from_child, to_child, child_pos)) {
                return false;
            }
        }
        if (partial) _ = self.partials.remove(to);
        done = true;
        return true;
    }

    /// The `@congr` restrictions of an application node's head; empty
    /// for leaves, bags, and heads that lift unconditionally.
    fn liftRestrictions(
        self: *const ExplainCtx,
        node_id: ENodeId,
    ) []const Restriction {
        return switch (self.eg.nodes.items[node_id].node) {
            .app => |app| self.eg.congr_restrictions.get(app.term_id) orelse &.{},
            .leaf, .bag => &.{},
        };
    }

    /// The first restriction a regular child of `term` breaks by
    /// mentioning the variable its head's `@congr` rule keeps it apart
    /// from; null when every step under the node lifts to a valid
    /// congruence instance (the unchanged siblings are cited too).
    fn unliftable(
        self: *const ExplainCtx,
        term: *const Term,
        restrictions: []const Restriction,
    ) ?Restriction {
        for (restrictions) |restriction| {
            const atom = self.restrictedAtom(term.node, restriction) orelse continue;
            const child = term.children[restriction.term_slot] orelse continue;
            if (!self.termAvoidsAtoms(child, &.{atom})) return restriction;
        }
        return null;
    }

    fn blockedAt(
        self: *const ExplainCtx,
        node_id: ENodeId,
        restriction: Restriction,
    ) BlockedLift {
        return .{
            .head = self.eg.nodes.items[node_id].node.app.term_id,
            .restriction = restriction,
        };
    }

    const ScopeEntry = struct {
        atom: LeafId,
        part: u32,
        origin: eg_mod.OutOfScope.Origin,
    };

    /// Push the variables the node binds that a part of the surroundings
    /// must avoid beneath it.
    fn pushScope(self: *ExplainCtx, node_id: ENodeId) error{OutOfMemory}!void {
        const app = switch (self.eg.nodes.items[node_id].node) {
            .app => |app| app,
            .leaf, .bag => return,
        };
        const slots = self.eg.scoped_slots.get(app.term_id) orelse return;
        for (slots) |slot| {
            const atom = switch (app.children[slot.bound_slot]) {
                .bound => |leaf| leaf,
                .class => continue,
            };
            try self.scope.append(self.allocator(), .{
                .atom = atom,
                .part = slot.part,
                .origin = .{ .head = app.term_id },
            });
        }
    }

    /// Whether pool fact `pool_index` may be cited at the current
    /// position: nothing it rests on mentions a variable in `scope` in
    /// the part that variable cuts down. A refusal is noted for the miss
    /// report.
    fn factInScope(self: *ExplainCtx, pool_index: u32) bool {
        if (self.scope.items.len == 0) return true;
        if (pool_index >= self.eg.fact_scopes.len) return true;
        const parts = self.eg.fact_scopes[pool_index];
        for (self.scope.items) |entry| {
            if (entry.part >= parts.len) continue;
            for (parts[entry.part]) |leaf| {
                if (self.eg.leafAvoids(leaf, entry.atom)) continue;
                if (self.eg.explain_out_of_scope == null) {
                    self.eg.explain_out_of_scope = .{
                        .origin = entry.origin,
                        .pool_index = pool_index,
                    };
                }
                return false;
            }
        }
        return true;
    }

    /// Record the first refused lift for the miss report.
    fn noteBlocked(self: *ExplainCtx, blocked: BlockedLift) void {
        if (self.eg.explain_blocked == null) self.eg.explain_blocked = blocked;
    }

    /// The variable a restriction keeps the node's regular child apart
    /// from: the atom at its bound position.
    fn restrictedAtom(
        self: *const ExplainCtx,
        node_id: ENodeId,
        restriction: Restriction,
    ) ?LeafId {
        const app = self.eg.nodes.items[node_id].node.app;
        return switch (app.children[restriction.bound_slot]) {
            .bound => |leaf| leaf,
            .class => null,
        };
    }

    /// Push onto `lift_avoid` the bound variables child `slot` of the
    /// node must avoid.
    fn pushSlotAtoms(
        self: *ExplainCtx,
        node_id: ENodeId,
        restrictions: []const Restriction,
        slot: u32,
    ) error{OutOfMemory}!void {
        for (restrictions) |restriction| {
            if (restriction.term_slot != slot) continue;
            const atom = self.restrictedAtom(node_id, restriction) orelse continue;
            try self.lift_avoid.append(self.allocator(), atom);
            try self.lift_avoid_origin.append(
                self.allocator(),
                self.blockedAt(node_id, restriction),
            );
        }
    }

    /// Record a step unless its position sits under a node whose
    /// `@congr` rule could not lift it (see `lift_avoid`). False sends
    /// the route back for another.
    fn appendStep(self: *ExplainCtx, step: Step) error{OutOfMemory}!bool {
        switch (step.source) {
            .pool_equation => |pool_index| {
                if (!self.factInScope(pool_index)) return false;
            },
            .rule, .ac_flatten, .image => {},
        }
        if (!self.termAvoidsAtoms(step.before, self.lift_avoid.items) or
            !self.termAvoidsAtoms(step.after, self.lift_avoid.items))
        {
            for (self.lift_avoid.items, self.lift_avoid_origin.items) |atom, origin| {
                if (!self.termAvoidsAtoms(step.before, &.{atom}) or
                    !self.termAvoidsAtoms(step.after, &.{atom}))
                {
                    self.noteBlocked(origin);
                    break;
                }
            }
            return false;
        }
        try self.steps.append(self.allocator(), step);
        return true;
    }

    fn processEdge(
        self: *ExplainCtx,
        current: *const Term,
        edge: Traversed,
        pos: []const u32,
    ) error{OutOfMemory}!?*const Term {
        switch (edge.just) {
            .congruence => |congr| {
                const u = if (edge.forward) congr.left else congr.right;
                const v = if (edge.forward) congr.right else congr.left;
                var aligned = current;
                if (!nodeShapeEql(self.eg, aligned.node, u)) {
                    const anchor = (try self.termForNode(u, 0)) orelse {
                        return null;
                    };
                    if (!try self.explainTerms(aligned, anchor, pos)) {
                        return null;
                    }
                    aligned = anchor;
                }
                // Congruent nodes share canonical shape (same head, same
                // child classes, same bound atoms), so re-anchoring is
                // free: the term tree is unchanged.
                const reanchored = try self.allocator().create(Term);
                reanchored.* = .{ .node = v, .children = aligned.children };
                return reanchored;
            },
            .rule => |rule_just| {
                // A rule is only ever walked from its matched side to
                // the side it wrote (see `processPath`).
                std.debug.assert(edge.forward);
                const rule = self.rules[rule_just.rule_slot];
                const pattern_in = rule.match_side;
                const pattern_out = rule.target_side;
                const needs_symm = rule.reversed;
                const before_node = rule_just.from_node;
                const after_node = rule_just.to_node;

                const binder_masks = try self.binderMasks(
                    rule,
                    rule_just.subst,
                );
                // The rendering runs under the liftable masks first (see
                // `liftableMasks`), then under the plain ones.
                const mask_variants = [2]?[]const u32{
                    try self.liftableMasks(
                        rule,
                        pattern_in,
                        pattern_out,
                        rule_just.subst,
                        binder_masks,
                    ),
                    binder_masks,
                };
                // Bring the term into the pattern's fixed structure only;
                // where the rule has a variable, what the chain shows
                // stands.
                var entered = current;
                if (try self.patternTarget(
                    before_node,
                    pattern_in,
                    rule_just.subst,
                    current,
                )) |target| {
                    const entry_mark = self.steps.items.len;
                    if (try self.explainTerms(current, target, pos)) {
                        try self.concretize(target);
                        entered = target;
                    } else {
                        self.steps.shrinkRetainingCapacity(entry_mark);
                    }
                }
                const step_mark = self.steps.items.len;
                var rendered: RenderedEndpoints = undefined;
                var masks = binder_masks;
                for (mask_variants) |variant| {
                    masks = variant orelse continue;
                    self.steps.shrinkRetainingCapacity(step_mark);
                    rendered = (try self.renderRuleEndpoints(
                        rule,
                        pattern_in,
                        pattern_out,
                        before_node,
                        after_node,
                        rule_just.subst,
                        masks,
                        if (entered.node == before_node or
                            pattern_in == .binder) entered else null,
                        rule_just.extension.len != 0,
                    )) orelse continue;
                    if (try self.explainTerms(entered, rendered.lhs, pos)) {
                        break;
                    }
                } else return null;
                const lhs = rendered.lhs;
                const rhs = rendered.rhs;

                const bindings = try self.allocator().alloc(
                    ?BindingValue,
                    rule.num_binders,
                );
                for (rule_just.subst, 0..) |maybe_binding, idx| {
                    if (rendered.overrides[idx]) |term| {
                        bindings[idx] = .{ .term = term };
                        continue;
                    }
                    const binding = maybe_binding orelse {
                        bindings[idx] = null;
                        continue;
                    };
                    bindings[idx] = switch (binding) {
                        .class => .{
                            .term = (try self.bindingTerm(
                                binding,
                                masks[idx],
                            )) orelse {
                                return null;
                            },
                        },
                        .bound => |leaf| .{ .bound = leaf },
                    };
                }
                const bag_info = rendered.bag_info;
                // A conditional rule's premises are explained under the
                // step's own bindings, so the premise lines state the
                // same instance the rule line cites.
                const premises = (try self.explainPremises(
                    rule,
                    rule_just.premises,
                    rule_just.fired_at,
                    rule_just.subst,
                    masks,
                    bindings,
                )) orelse return null;
                if (!try self.appendStep(.{
                    .source = .{ .rule = rule.rule_id },
                    .needs_symm = needs_symm,
                    .position = pos,
                    .before = lhs,
                    .after = rhs,
                    .bindings = bindings,
                    .bag = bag_info,
                    .premises = premises,
                })) return null;
                return rhs;
            },
            .pool_equation => |eq| {
                // The seeded side terms are the step endpoints verbatim:
                // the lowering cites the pool entry's exact formula, so no
                // representative substitution is allowed here. Bag members
                // re-sort as unions land, so re-pair the seed-time children
                // with their nodes' current member order first (children
                // are kept verbatim — only the pairing moves).
                const before = (try self.refreshSeedTerm(
                    if (edge.forward) eq.lhs else eq.rhs,
                )) orelse return null;
                const after = (try self.refreshSeedTerm(
                    if (edge.forward) eq.rhs else eq.lhs,
                )) orelse return null;
                if (!try self.explainTerms(current, before, pos)) {
                    return null;
                }
                if (!try self.appendStep(.{
                    .source = .{ .pool_equation = eq.pool_index },
                    .needs_symm = !edge.forward,
                    .position = pos,
                    .before = before,
                    .after = after,
                    .bindings = &.{},
                })) return null;
                return after;
            },
            .splice => |sp| {
                return try self.processSplice(current, sp, edge.forward, pos);
            },
            .image => |img| {
                // The image nodes as they were built stand over the two
                // joined terms. The step is the proof that the images
                // are related, from what was known when the join was
                // made: never from the join itself, nor from the
                // congruence it gave the images afterwards.
                const from = try self.birthTerm(
                    if (edge.forward) img.left else img.right,
                );
                const to = try self.birthTerm(
                    if (edge.forward) img.right else img.left,
                );
                const before = from.children[0] orelse return null;
                const after = to.children[0] orelse return null;
                if (!try self.explainTerms(current, before, pos)) {
                    return null;
                }
                var child = try self.boundedCtx(img.fired_at);
                if (!try child.explainTerms(from, to, &.{})) return null;
                const premises = try self.allocator().alloc(Step.PremiseProof, 1);
                premises[0] = .{
                    .kind = .equation,
                    .pool_index = 0,
                    .from = from,
                    .to = to,
                    .steps = child.steps.items,
                };
                if (!try self.appendStep(.{
                    .source = .image,
                    .needs_symm = false,
                    .position = pos,
                    .before = before,
                    .after = after,
                    .bindings = &.{},
                    .premises = premises,
                })) return null;
                return after;
            },
        }
    }

    /// A context for a proof of something that held when the union log
    /// was `age_bound` long, standing where this one stands.
    fn boundedCtx(self: *ExplainCtx, age_bound: u32) error{OutOfMemory}!ExplainCtx {
        return .{
            .eg = self.eg,
            .rules = self.rules,
            .opts = self.opts,
            .age_bound = age_bound,
            .destination_mode = self.destination_mode,
            .in_flight = try self.in_flight.clone(self.allocator()),
            .scope = try self.scope.clone(self.allocator()),
        };
    }

    /// Sub-explanations for a fired conditional rule's premises, one per
    /// hypothesis. Each runs in a fresh context bounded by the firing's
    /// union age (`fired_at`): the premise held BEFORE the rule fired, so
    /// its proof may not route through the union the firing produced —
    /// the final forest would otherwise happily prove a premise from its
    /// own conclusion. Representatives still extract over the final
    /// graph; an alignment that needs a younger edge fails the route and
    /// the caller's route-level retries take over. Null when any premise
    /// has no bounded explanation.
    fn explainPremises(
        self: *ExplainCtx,
        rule: Rule,
        justs: []const PremiseJust,
        fired_at: u32,
        subst: []const ?Child,
        binder_masks: []const u32,
        bindings: []const ?BindingValue,
    ) error{OutOfMemory}!?[]const Step.PremiseProof {
        if (rule.premises.len == 0) return &.{};
        if (justs.len != rule.premises.len) return null;
        // The premises are proved at the rule line's own surroundings.
        const scope_mark = self.scope.items.len;
        defer self.scope.shrinkRetainingCapacity(scope_mark);
        for (rule.scoped) |slot| {
            const atom = switch (subst[slot.bound_slot] orelse continue) {
                .bound => |leaf| leaf,
                .class => continue,
            };
            try self.scope.append(self.allocator(), .{
                .atom = atom,
                .part = slot.part,
                .origin = .{ .rule = rule.rule_id },
            });
        }
        const out = try self.allocator().alloc(
            Step.PremiseProof,
            rule.premises.len,
        );
        for (rule.premises, justs, 0..) |premise, just, idx| {
            var from: *const Term = undefined;
            var to: *const Term = undefined;
            var pool_index: u32 = 0;
            switch (premise.kind) {
                .equation => {
                    if (just != .equation) return null;
                    const app = premise.template.app;
                    from = (try self.renderPremiseTerm(
                        app.args[0],
                        just.equation.lhs_node,
                        subst,
                        binder_masks,
                        bindings,
                    )) orelse return null;
                    to = (try self.renderPremiseTerm(
                        app.args[1],
                        just.equation.rhs_node,
                        subst,
                        binder_masks,
                        bindings,
                    )) orelse return null;
                },
                .fact => {
                    if (just != .fact) return null;
                    const fact = self.eg.facts.get(just.fact.fact_node) orelse {
                        return null;
                    };
                    pool_index = fact.pool_index;
                    if (!self.factInScope(pool_index)) return null;
                    // The seeded term verbatim (re-paired for bag
                    // re-sorts): the lowering cites the entry's written
                    // formula, exactly as a pool-equation step does.
                    from = (try self.refreshSeedTerm(fact.term)) orelse {
                        return null;
                    };
                    to = (try self.renderPremiseTerm(
                        premise.template,
                        just.fact.premise_node,
                        subst,
                        binder_masks,
                        bindings,
                    )) orelse return null;
                },
            }
            // The premise is proved where the step stands.
            var child = try self.boundedCtx(fired_at);
            if (!try child.explainTerms(from, to, &.{})) return null;
            out[idx] = .{
                .kind = premise.kind,
                .pool_index = pool_index,
                .from = from,
                .to = to,
                .steps = child.steps.items,
            };
        }
        return out;
    }

    /// Render a premise template (or one side of an equational premise)
    /// as the term the step's bindings denote: a bare binder is its
    /// binding's rendered term; an application anchors at the premise
    /// instance node recorded at firing time, with the step's binding
    /// terms pinned as binder overrides so every binder renders exactly
    /// as it does on the rule line.
    fn renderPremiseTerm(
        self: *ExplainCtx,
        template: TemplateExpr,
        node: ENodeId,
        subst: []const ?Child,
        binder_masks: []const u32,
        bindings: []const ?BindingValue,
    ) error{OutOfMemory}!?*const Term {
        switch (template) {
            .binder => |b| {
                const binding = bindings[b] orelse return null;
                return switch (binding) {
                    .term => |term| term,
                    .bound => |leaf| try self.bindingTerm(
                        .{ .bound = leaf },
                        0,
                    ),
                };
            },
            .app => {
                const overrides = try self.allocator().alloc(
                    ?*const Term,
                    bindings.len,
                );
                for (bindings, 0..) |maybe_binding, idx| {
                    overrides[idx] = if (maybe_binding) |binding| switch (binding) {
                        .term => |term| term,
                        .bound => null,
                    } else null;
                }
                const saved = self.rule_binder_terms;
                self.rule_binder_terms = overrides;
                defer self.rule_binder_terms = saved;
                if (try self.renderPatternAt(
                    node,
                    template,
                    subst,
                    binder_masks,
                )) |term| return term;
                // The recorded node may have been superseded by a
                // congruent duplicate; any member of its class that
                // instantiates the template denotes the same premise.
                return try self.renderPattern(
                    self.eg.nodes.items[node].class,
                    template,
                    subst,
                    binder_masks,
                );
            },
        }
    }

    /// A splice edge: the nested node and its flat twin denote the same
    /// multiset once each expanded member is rewritten (in its own class)
    /// to the same-head bag it expanded through. The member rewrites are
    /// ordinary recursive explanations at the member position; the
    /// residual nested-vs-flat difference is one `.ac_flatten` step that
    /// lowers to a pure AC re-tree.
    fn processSplice(
        self: *ExplainCtx,
        current: *const Term,
        sp: SpliceJust,
        forward: bool,
        pos: []const u32,
    ) error{OutOfMemory}!?*const Term {
        const anchor_node = if (forward) sp.from else sp.to;
        const result_node = if (forward) sp.to else sp.from;
        var aligned = current;
        if (!nodeShapeEql(self.eg, aligned.node, anchor_node)) {
            const anchor = (try self.termForNode(anchor_node, 0)) orelse {
                return null;
            };
            if (!try self.explainTerms(aligned, anchor, pos)) return null;
            aligned = anchor;
        }
        const anchor_bag = switch (self.eg.nodes.items[aligned.node].node) {
            .bag => |bag| bag,
            else => return null,
        };
        if (forward) {
            // Nested -> flat. Pair the anchored children with the snapshot
            // members by class, rewrite each expanded child to its
            // expansion term, then flatten.
            const map = (try self.pairSnapshot(
                anchor_bag.members,
                sp.members,
            )) orelse return null;
            const children = try self.allocator().alloc(
                ?*const Term,
                anchor_bag.members.len,
            );
            var leaves: std.ArrayListUnmanaged(*const Term) = .empty;
            var leaf_roots: std.ArrayListUnmanaged(EClassId) = .empty;
            for (anchor_bag.members, 0..) |member, idx| {
                const child = aligned.children[idx].?;
                const exp = sp.expansion[map[idx]] orelse {
                    children[idx] = child;
                    try leaves.append(self.allocator(), child);
                    try leaf_roots.append(
                        self.allocator(),
                        self.eg.find(member),
                    );
                    continue;
                };
                const target = (try self.expansionTerm(exp)) orelse {
                    return null;
                };
                if (!termEql(self.eg, child, target)) {
                    const child_pos = try self.pushPos(pos, @intCast(idx));
                    if (!try self.explainTerms(child, target, child_pos)) {
                        return null;
                    }
                }
                children[idx] = target;
                if (!try self.expansionLeaves(
                    exp,
                    target,
                    &leaves,
                    &leaf_roots,
                )) return null;
            }
            const nested = try self.allocator().create(Term);
            nested.* = .{ .node = aligned.node, .children = children };
            const flat = (try self.pairFlatChildren(
                result_node,
                leaves.items,
                leaf_roots.items,
            )) orelse return null;
            if (!try self.appendStep(.{
                .source = .ac_flatten,
                .needs_symm = false,
                .position = pos,
                .before = nested,
                .after = flat,
                .bindings = &.{},
            })) return null;
            return flat;
        }
        // Flat -> nested: rebuild the expansion trees, claiming the flat
        // children as leaves (terms are reused verbatim; only the
        // grouping changes).
        const claimed = try self.allocator().alloc(bool, aligned.children.len);
        @memset(claimed, false);
        const from_members = self.eg.nodes.items[sp.from].node.bag.members;
        const map = (try self.pairSnapshot(
            from_members,
            sp.members,
        )) orelse return null;
        const children = try self.allocator().alloc(
            ?*const Term,
            from_members.len,
        );
        for (from_members, 0..) |member, idx| {
            children[idx] = if (sp.expansion[map[idx]]) |exp|
                (try self.regroupExpansion(exp, aligned, claimed)) orelse {
                    return null;
                }
            else
                (self.claimFlatLeaf(
                    self.eg.find(member),
                    aligned,
                    claimed,
                )) orelse return null;
        }
        for (claimed) |flag| if (!flag) return null;
        const nested = try self.allocator().create(Term);
        nested.* = .{ .node = sp.from, .children = children };
        if (!try self.appendStep(.{
            .source = .ac_flatten,
            .needs_symm = false,
            .position = pos,
            .before = aligned,
            .after = nested,
            .bindings = &.{},
        })) return null;
        return nested;
    }

    /// Pair a node's current member list against a mint-time snapshot:
    /// `out[i]` is the snapshot index covering current member `i`
    /// (leftmost-unused by class root — member lists re-sort in place as
    /// unions land, so positions move but the multiset of roots agrees).
    /// Null when they no longer correspond.
    fn pairSnapshot(
        self: *ExplainCtx,
        members: []const EClassId,
        snapshot: []const EClassId,
    ) error{OutOfMemory}!?[]const usize {
        if (members.len != snapshot.len) return null;
        const out = try self.allocator().alloc(usize, members.len);
        const used = try self.allocator().alloc(bool, snapshot.len);
        @memset(used, false);
        for (members, 0..) |member, idx| {
            const root = self.eg.find(member);
            out[idx] = for (snapshot, 0..) |snap, j| {
                if (used[j]) continue;
                if (self.eg.find(snap) == root) break j;
            } else return null;
            used[out[idx]] = true;
        }
        return out;
    }

    /// Rendered term of one expansion tree: the recorded same-head bag
    /// node with extraction representatives at kept members and deeper
    /// expansion terms below. Children parallel the node's CURRENT member
    /// order (the snapshot only classifies which members expanded).
    fn expansionTerm(
        self: *ExplainCtx,
        exp: *const SpliceExpansion,
    ) error{OutOfMemory}!?*const Term {
        const members = self.eg.nodes.items[exp.node].node.bag.members;
        const map = (try self.pairSnapshot(members, exp.members)) orelse {
            return null;
        };
        const children = try self.allocator().alloc(
            ?*const Term,
            members.len,
        );
        for (members, 0..) |member, idx| {
            children[idx] = if (exp.entries[map[idx]]) |deeper|
                (try self.expansionTerm(deeper)) orelse return null
            else
                (try self.memberTerm(member, 0)) orelse return null;
        }
        const term = try self.allocator().create(Term);
        term.* = .{ .node = exp.node, .children = children };
        return term;
    }

    /// Collect the flat leaves of an expansion term (parallel walk of the
    /// expansion tree and its rendered term) with their class roots.
    fn expansionLeaves(
        self: *ExplainCtx,
        exp: *const SpliceExpansion,
        term: *const Term,
        leaves: *std.ArrayListUnmanaged(*const Term),
        leaf_roots: *std.ArrayListUnmanaged(EClassId),
    ) error{OutOfMemory}!bool {
        const members = self.eg.nodes.items[exp.node].node.bag.members;
        const map = (try self.pairSnapshot(
            members,
            exp.members,
        )) orelse return false;
        for (members, 0..) |member, idx| {
            if (exp.entries[map[idx]]) |deeper| {
                if (!try self.expansionLeaves(
                    deeper,
                    term.children[idx].?,
                    leaves,
                    leaf_roots,
                )) return false;
            } else {
                try leaves.append(self.allocator(), term.children[idx].?);
                try leaf_roots.append(
                    self.allocator(),
                    self.eg.find(member),
                );
            }
        }
        return true;
    }

    /// Pair collected leaves with the flat twin's current member order
    /// (leftmost-unused by class root).
    fn pairFlatChildren(
        self: *ExplainCtx,
        flat_node: ENodeId,
        leaves: []const *const Term,
        leaf_roots: []const EClassId,
    ) error{OutOfMemory}!?*const Term {
        const flat_members = self.eg.nodes.items[flat_node].node.bag.members;
        if (flat_members.len != leaves.len) return null;
        const children = try self.allocator().alloc(
            ?*const Term,
            flat_members.len,
        );
        @memset(children, null);
        for (leaves, leaf_roots) |leaf, root| {
            const slot = for (flat_members, 0..) |member, idx| {
                if (children[idx] != null) continue;
                if (self.eg.find(member) == root) break idx;
            } else return null;
            children[slot] = leaf;
        }
        const term = try self.allocator().create(Term);
        term.* = .{ .node = flat_node, .children = children };
        return term;
    }

    /// Rebuild one expansion tree from a flat term's children (reverse
    /// splice): leaves claim unclaimed flat children by class root.
    fn regroupExpansion(
        self: *ExplainCtx,
        exp: *const SpliceExpansion,
        flat: *const Term,
        claimed: []bool,
    ) error{OutOfMemory}!?*const Term {
        // Children parallel the node's CURRENT member order, as every
        // other term over it does (member lists re-sort as unions land;
        // the snapshot only classifies which members expanded).
        const members = self.eg.nodes.items[exp.node].node.bag.members;
        const map = (try self.pairSnapshot(members, exp.members)) orelse {
            return null;
        };
        const children = try self.allocator().alloc(
            ?*const Term,
            members.len,
        );
        for (members, 0..) |member, idx| {
            children[idx] = if (exp.entries[map[idx]]) |deeper|
                (try self.regroupExpansion(deeper, flat, claimed)) orelse {
                    return null;
                }
            else
                (self.claimFlatLeaf(
                    self.eg.find(member),
                    flat,
                    claimed,
                )) orelse return null;
        }
        const term = try self.allocator().create(Term);
        term.* = .{ .node = exp.node, .children = children };
        return term;
    }

    fn claimFlatLeaf(
        self: *ExplainCtx,
        root: EClassId,
        flat: *const Term,
        claimed: []bool,
    ) ?*const Term {
        const members = self.eg.nodes.items[flat.node].node.bag.members;
        for (members, 0..) |member, idx| {
            if (claimed[idx]) continue;
            if (self.eg.find(member) != root) continue;
            claimed[idx] = true;
            return flat.children[idx].?;
        }
        return null;
    }

    const RenderedEndpoints = struct {
        lhs: *const Term,
        rhs: *const Term,
        bag_info: ?Step.BagInfo,
        /// Edge-scoped binder term overrides (residual sub-bag claims);
        /// null entries fall back to the class representative.
        overrides: []?*const Term,
    };

    /// A bare-binder side of an extension-free firing rendered as the
    /// binding's term itself, off anchor. The recorded node is the
    /// class's creating node, which may be a self-containing bag (`-q =
    /// 3uv² + vp + 0 + (-q)` after a cancellation); laid over it the
    /// binder claims the member of its own class and the rest passes as
    /// leftovers the other endpoint does not mirror — a term the rule
    /// instance does not state. The next edge's anchoring re-aligns the
    /// binding's term to the recorded node. This is a fallback, not the
    /// default rendering of such a side: the anchored rendering keeps
    /// the chain in node-identity lockstep, while every off-anchor
    /// endpoint costs an alignment route — rendering bare-binder sides
    /// this way unconditionally exhausts the route budget on the Cardano
    /// substitution regression (`ring_tests`).
    fn bareBinderSide(
        self: *ExplainCtx,
        node_id: ENodeId,
        binder: usize,
        subst: []const ?Child,
        binder_masks: []const u32,
    ) error{OutOfMemory}!?RenderedBag {
        const term = (try self.binderTerm(
            binder,
            subst,
            binder_masks,
        )) orelse return null;
        const head = self.eg.nodes.items[node_id].node.bag.term_id;
        const matched: []const u32 = switch (self.eg.nodes.items[term.node].node) {
            .bag => |bag| if (bag.term_id == head) blk: {
                const all = try self.allocator().alloc(u32, term.children.len);
                for (all, 0..) |*slot, idx| slot.* = @intCast(idx);
                break :blk all;
            } else &.{},
            else => &.{},
        };
        return .{ .term = term, .matched = matched };
    }

    /// Multiset of member class roots a rendered bag side leaves
    /// unmatched — the extension it states.
    fn leftoverRoots(
        self: *ExplainCtx,
        term: *const Term,
        matched: []const u32,
    ) ![]EClassId {
        var out: std.ArrayListUnmanaged(EClassId) = .empty;
        for (term.children, 0..) |maybe_child, idx| {
            const child = maybe_child orelse continue;
            if (std.mem.indexOfScalar(u32, matched, @intCast(idx)) != null) {
                continue;
            }
            try out.append(
                self.allocator(),
                self.eg.find(self.eg.nodes.items[child.node].class),
            );
        }
        std.mem.sort(EClassId, out.items, {}, std.sort.asc(EClassId));
        return out.items;
    }

    /// Render both endpoints of a rule edge, each anchored at the edge's
    /// exact recorded node (bag endpoints because the extension members
    /// live there; tree endpoints so edge processing stays in node-identity
    /// lockstep with the forest path — see `renderEndpointAt`). Rendering
    /// runs to a fixpoint over the binder overrides: a residual claim on
    /// one endpoint fixes the binder's term, and every other rendering of
    /// that binder must then be redone against it.
    fn renderRuleEndpoints(
        self: *ExplainCtx,
        rule: Rule,
        pattern_in: TemplateExpr,
        pattern_out: TemplateExpr,
        before_node: ENodeId,
        after_node: ENodeId,
        subst: []const ?Child,
        binder_masks: []const u32,
        seed: ?*const Term,
        has_extension: bool,
    ) error{OutOfMemory}!?RenderedEndpoints {
        const overrides = try self.allocator().alloc(
            ?*const Term,
            rule.num_binders,
        );
        @memset(overrides, null);
        // Seed binder overrides from the chain's in-hand term: rendering
        // a binding via its class representative can pick a member from
        // ELSEWHERE in the chain when the binding's class merged into the
        // chain's own class (vacuous rewrites like `x + 0 = x` or
        // `sb x e a = e` union a node with its own child class), and the
        // resulting child obligation re-poses the alignment in flight —
        // a cycle the active-guard then kills. The in-hand subterm is
        // already rendered, mask-checked here, and denotes the same
        // class, so pinning it keeps the whole edge in lockstep with the
        // chain, exactly as node anchoring does for the endpoints.
        //
        // Where the binder sits inside the matched side, its seed is the
        // chain's own subterm and costs nothing: the step's left side is
        // then the term in hand. A written side that is the bare binder
        // is different: the step's result is the seed itself, and the
        // chain goes on from the node the firing wrote. The seed must be
        // that node without a union under explanation, or the step
        // cannot connect (see `in_flight`).
        if (seed) |term| {
            self.seedOverridesFromTerm(
                pattern_in,
                term,
                subst,
                binder_masks,
                overrides,
            );
            switch (pattern_out) {
                .binder => |b| if (!has_extension) {
                    if (overrides[b]) |pinned| {
                        if (!self.knownJoined(pinned.node, after_node)) {
                            overrides[b] = null;
                        }
                    }
                },
                .app => {},
            }
        }
        const saved = self.rule_binder_terms;
        self.rule_binder_terms = overrides;
        defer self.rule_binder_terms = saved;

        const before_is_bag =
            self.eg.nodes.items[before_node].node == .bag;
        const after_is_bag =
            self.eg.nodes.items[after_node].node == .bag;
        var pass: usize = 0;
        while (true) : (pass += 1) {
            var fills: usize = 0;
            for (overrides) |entry| fills += @intFromBool(entry != null);
            var bag_info: ?Step.BagInfo = null;
            var lhs: *const Term = undefined;
            var rhs: *const Term = undefined;
            if (before_is_bag or after_is_bag) {
                var matched_before: []const u32 = &.{};
                var matched_after: []const u32 = &.{};
                if (before_is_bag) {
                    const rendered = (try self.renderBag(
                        before_node,
                        pattern_in,
                        subst,
                        binder_masks,
                        true,
                        !has_extension,
                    )) orelse return null;
                    lhs = rendered.term;
                    matched_before = rendered.matched;
                } else {
                    lhs = (try self.renderEndpointAt(
                        before_node,
                        pattern_in,
                        subst,
                        binder_masks,
                    )) orelse return null;
                }
                if (after_is_bag) {
                    const rendered = (try self.renderBag(
                        after_node,
                        pattern_out,
                        subst,
                        binder_masks,
                        true,
                        !has_extension,
                    )) orelse return null;
                    rhs = rendered.term;
                    matched_after = rendered.matched;
                } else {
                    rhs = (try self.renderEndpointAt(
                        after_node,
                        pattern_out,
                        subst,
                        binder_masks,
                    )) orelse return null;
                }
                // Both endpoints must state the same extension: the
                // lowering rejoins the before side's leftovers onto the
                // rule instance and expects the after side to be exactly
                // that. A bare-binder side of an extension-free firing
                // that disagrees renders as the binding itself instead
                // (see `bareBinderSide`), and the invariant is checked
                // again on the result; any remaining disagreement is an
                // unexplainable edge.
                if (before_is_bag and after_is_bag) {
                    var agree = std.mem.eql(
                        EClassId,
                        try self.leftoverRoots(lhs, matched_before),
                        try self.leftoverRoots(rhs, matched_after),
                    );
                    if (!agree and !has_extension) {
                        if (pattern_out == .binder) {
                            const side = (try self.bareBinderSide(
                                after_node,
                                pattern_out.binder,
                                subst,
                                binder_masks,
                            )) orelse return null;
                            rhs = side.term;
                            matched_after = side.matched;
                        } else if (pattern_in == .binder) {
                            const side = (try self.bareBinderSide(
                                before_node,
                                pattern_in.binder,
                                subst,
                                binder_masks,
                            )) orelse return null;
                            lhs = side.term;
                            matched_before = side.matched;
                        }
                        agree = std.mem.eql(
                            EClassId,
                            try self.leftoverRoots(lhs, matched_before),
                            try self.leftoverRoots(rhs, matched_after),
                        );
                    }
                    if (!agree) return null;
                }
                bag_info = .{
                    .matched_before = matched_before,
                    .matched_after = matched_after,
                };
            } else {
                lhs = (try self.renderEndpointAt(
                    before_node,
                    pattern_in,
                    subst,
                    binder_masks,
                )) orelse return null;
                rhs = (try self.renderEndpointAt(
                    after_node,
                    pattern_out,
                    subst,
                    binder_masks,
                )) orelse return null;
            }
            var fills_after: usize = 0;
            for (overrides) |entry| fills_after += @intFromBool(entry != null);
            if (fills_after == fills or pass >= 4) {
                return .{
                    .lhs = lhs,
                    .rhs = rhs,
                    .bag_info = bag_info,
                    .overrides = overrides,
                };
            }
        }
    }

    /// Per-binder avoid-mask ids for one admitted rule edge, derived from
    /// the rule's restrictions and the edge's substitution: a restricted
    /// term binder must render a representative avoiding the atoms its
    /// paired bound binders were instantiated with.
    fn binderMasks(
        self: *ExplainCtx,
        rule: Rule,
        subst: []const ?Child,
    ) ![]const u32 {
        const masks = try self.allocator().alloc(u32, rule.num_binders);
        @memset(masks, 0);
        if (rule.restrictions.len == 0) return masks;
        for (0..rule.num_binders) |slot| {
            var atoms: std.ArrayListUnmanaged(LeafId) = .empty;
            for (rule.restrictions) |restriction| {
                if (restriction.term_slot != slot) continue;
                const binding = subst[restriction.bound_slot] orelse continue;
                if (binding != .bound) continue;
                if (maskContains(atoms.items, binding.bound)) continue;
                try atoms.append(self.allocator(), binding.bound);
            }
            if (atoms.items.len == 0) continue;
            std.mem.sort(LeafId, atoms.items, {}, std.sort.asc(LeafId));
            masks[slot] = try self.internMask(atoms.items);
        }
        return masks;
    }

    /// `binderMasks` tightened so the edge's endpoints render liftable: a
    /// binder below a pattern node whose `@congr` rule keeps that position
    /// apart from a bound binder also avoids the bound binder's atom.
    /// `beta`'s `[x := a] e` with an `a` that mentions `x` is a valid
    /// term, but no later step could lift through it; citing a member of
    /// `a`'s class that avoids `x` keeps the rest of the chain open. Null
    /// when no binder gains an atom.
    fn liftableMasks(
        self: *ExplainCtx,
        rule: Rule,
        pattern_in: TemplateExpr,
        pattern_out: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
    ) !?[]const u32 {
        if (!self.prefer_liftable or self.eg.congr_restrictions.count() == 0) {
            return null;
        }
        const extra = try self.allocator().alloc(
            std.ArrayListUnmanaged(LeafId),
            rule.num_binders,
        );
        @memset(extra, .empty);
        try self.collectLiftAtoms(pattern_in, subst, &.{}, extra);
        try self.collectLiftAtoms(pattern_out, subst, &.{}, extra);
        var masks: ?[]u32 = null;
        for (extra, 0..) |*atoms, slot| {
            if (atoms.items.len == 0) continue;
            for (self.maskAtoms(binder_masks[slot])) |atom| {
                if (maskContains(atoms.items, atom)) continue;
                try atoms.append(self.allocator(), atom);
            }
            std.mem.sort(LeafId, atoms.items, {}, std.sort.asc(LeafId));
            const mask_id = try self.internMask(atoms.items);
            if (mask_id == binder_masks[slot]) continue;
            if (masks == null) {
                masks = try self.allocator().dupe(u32, binder_masks);
            }
            masks.?[slot] = mask_id;
        }
        return masks;
    }

    /// Add to `extra[b]` the atoms each term binder `b` of `pattern` must
    /// avoid for the pattern's nodes to stay liftable; `inherited` holds
    /// the atoms of the enclosing restricted positions.
    fn collectLiftAtoms(
        self: *ExplainCtx,
        pattern: TemplateExpr,
        subst: []const ?Child,
        inherited: []const LeafId,
        extra: []std.ArrayListUnmanaged(LeafId),
    ) error{OutOfMemory}!void {
        switch (pattern) {
            .binder => |b| {
                const binding = subst[b] orelse return;
                if (binding == .bound) return;
                for (inherited) |atom| {
                    if (maskContains(extra[b].items, atom)) continue;
                    try extra[b].append(self.allocator(), atom);
                }
            },
            .app => |app| {
                const restrictions =
                    self.eg.congr_restrictions.get(app.term_id) orelse &.{};
                for (app.args, 0..) |arg, idx| {
                    var atoms: std.ArrayListUnmanaged(LeafId) = .empty;
                    try atoms.appendSlice(self.allocator(), inherited);
                    for (restrictions) |restriction| {
                        if (restriction.term_slot != idx) continue;
                        const bound_binder = switch (app.args[restriction.bound_slot]) {
                            .binder => |bb| bb,
                            .app => continue,
                        };
                        const binding = subst[bound_binder] orelse continue;
                        if (binding != .bound) continue;
                        try atoms.append(self.allocator(), binding.bound);
                    }
                    try self.collectLiftAtoms(arg, subst, atoms.items, extra);
                }
            },
        }
    }

    const RenderedBag = struct {
        term: *const Term,
        /// Sorted member indices the pattern instance covers; the
        /// complement is the extension.
        matched: []const u32,
    };

    /// Render a rule-side instance over a bag node: each flattened
    /// pattern member claims the bag member position(s) its instance
    /// denotes (a binder bound to a sub-bag claims each of that sub-bag's
    /// members individually), and leftover members — the extension —
    /// render as mask-0 representatives. `allow_leftover` is false below
    /// the rewrite root, where a pattern must cover its bag exactly;
    /// `whole` says the firing carried no extension, so a binder bound to
    /// the bag's own class prefers a sub-bag decomposition over the bag's
    /// self member (see `claimBagMembers`).
    fn renderBag(
        self: *ExplainCtx,
        bag_node: ENodeId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
        allow_leftover: bool,
        whole: bool,
    ) error{OutOfMemory}!?RenderedBag {
        const bag = self.eg.nodes.items[bag_node].node.bag;
        var flat: std.ArrayListUnmanaged(TemplateExpr) = .empty;
        try self.eg.flattenPattern(self.allocator(), bag.term_id, pattern, &flat);
        const children = try self.allocator().alloc(
            ?*const Term,
            bag.members.len,
        );
        @memset(children, null);
        var matched: std.ArrayListUnmanaged(u32) = .empty;
        const bag_root = self.eg.find(self.eg.nodes.items[bag_node].class);
        for (flat.items, 0..) |pm, pm_idx| {
            if (!try self.claimBagMembers(
                bag,
                bag_root,
                children,
                &matched,
                pm,
                subst,
                binder_masks,
                flat.items.len - pm_idx - 1,
                whole,
            )) {
                return null;
            }
        }
        for (children, bag.members) |*child, member| {
            if (child.* != null) continue;
            if (!allow_leftover) return null;
            child.* = (try self.memberTerm(member, 0)) orelse return null;
        }
        const term = try self.allocator().create(Term);
        term.* = .{ .node = bag_node, .children = children };
        std.mem.sort(u32, matched.items, {}, std.sort.asc(u32));
        return .{ .term = term, .matched = matched.items };
    }

    /// Claim and render the member position(s) covered by one flattened
    /// pattern member's instance.
    fn claimBagMembers(
        self: *ExplainCtx,
        bag: ENode.Bag,
        bag_root: EClassId,
        children: []?*const Term,
        matched: *std.ArrayListUnmanaged(u32),
        pm: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
        reserve: usize,
        whole: bool,
    ) error{OutOfMemory}!bool {
        const inst = (try self.eg.instantiate(pm, subst)) orelse {
            return false;
        };
        const root = self.eg.find(inst.class);
        // A binder bound to the enclosing bag's own class is ambiguous
        // between the bag's self member (a self-containing node after a
        // cancellation: `-q = 3uv² + vp + 0 + (-q)`) and a sub-bag that
        // denotes the class. When the firing carried no extension the
        // pattern covers the whole bag, so the sub-bag decompositions
        // come first and the self member is the fallback.
        const self_member_last = pm == .binder and whole and
            root == bag_root;
        if (self_member_last) {
            if (try self.claimResidualBinder(
                bag,
                children,
                matched,
                pm.binder,
                binder_masks,
                reserve,
                root,
            )) return true;
        }
        for (bag.members, 0..) |member, idx| {
            if (children[idx] != null) continue;
            if (self.eg.find(member) != root) continue;
            children[idx] = switch (pm) {
                .binder => |b| (try self.binderTerm(
                    b,
                    subst,
                    binder_masks,
                )) orelse return false,
                .app => (try self.renderPattern(
                    root,
                    pm,
                    subst,
                    binder_masks,
                )) orelse return false,
            };
            try matched.append(self.allocator(), @intCast(idx));
            return true;
        }
        // Structured member whose re-instantiated class matches nothing:
        // instantiation canonicalizes with TODAY's splice state, which can
        // diverge from the fire-time state — a rule target that minted a
        // nested same-head sum spliced it away when the inner class was
        // bag-only, but by explain time that class has folded to a value
        // (gained a non-bag node, exempting it from splicing), so the
        // fresh interning lands in a class the union never touched. Fall
        // back to structure-matching the pattern against the recorded
        // members themselves.
        if (pm == .app) {
            for (bag.members, 0..) |member, idx| {
                if (children[idx] != null) continue;
                const member_root = self.eg.find(member);
                if (try self.renderPattern(
                    member_root,
                    pm,
                    subst,
                    binder_masks,
                )) |term| {
                    children[idx] = term;
                    try matched.append(self.allocator(), @intCast(idx));
                    return true;
                }
            }
            return false;
        }
        if (self_member_last) return false;
        return try self.claimResidualBinder(
            bag,
            children,
            matched,
            pm.binder,
            binder_masks,
            reserve,
            root,
        );
    }

    /// A binder bound to a sub-bag (residual binding) spans several
    /// members; claim each individually with the binder's mask. The
    /// class may hold several same-head bag nodes (splice twins at
    /// different depths); try each against the enclosing bag's members
    /// and keep the first full claim. The winning decomposition is
    /// recorded as the binder's edge-scoped term so every other
    /// rendering of the binder in this edge matches it member-wise.
    fn claimResidualBinder(
        self: *ExplainCtx,
        bag: ENode.Bag,
        children: []?*const Term,
        matched: *std.ArrayListUnmanaged(u32),
        binder: usize,
        binder_masks: []const u32,
        reserve: usize,
        root: EClassId,
    ) error{OutOfMemory}!bool {
        const mask_id = binder_masks[binder];
        if (self.rule_binder_terms) |overrides| {
            if (overrides[binder]) |term| {
                return try self.claimTermMembers(bag, children, matched, term);
            }
        }
        const class_members = self.eg.class_index.get(root) orelse {
            return false;
        };
        // Every later pattern member still needs a slot: a sub-bag that
        // would swallow them all is not this binder's decomposition
        // however early the class lists it. (After `a + 0 = a` the
        // enclosing bag itself sits in the binder's class.)
        var unclaimed: usize = 0;
        for (children) |child| {
            if (child == null) unclaimed += 1;
        }
        candidate: for (class_members.items) |cand_id| {
            const sub = switch (self.eg.nodes.items[cand_id].node) {
                .bag => |sub| sub,
                else => continue,
            };
            if (sub.term_id != bag.term_id) continue;
            if (sub.members.len + reserve > unclaimed) continue;
            const mark = matched.items.len;
            const sub_terms = try self.allocator().alloc(
                ?*const Term,
                sub.members.len,
            );
            for (sub.members, 0..) |sub_member, sub_idx| {
                const sub_root = self.eg.find(sub_member);
                var claimed = false;
                for (bag.members, 0..) |member, idx| {
                    if (children[idx] != null) continue;
                    if (self.eg.find(member) != sub_root) continue;
                    const term = (try self.memberTerm(
                        sub_member,
                        mask_id,
                    )) orelse return false;
                    children[idx] = term;
                    sub_terms[sub_idx] = term;
                    try matched.append(self.allocator(), @intCast(idx));
                    claimed = true;
                    break;
                }
                if (!claimed) {
                    for (matched.items[mark..]) |undo| {
                        children[undo] = null;
                    }
                    matched.shrinkRetainingCapacity(mark);
                    continue :candidate;
                }
            }
            if (self.rule_binder_terms) |overrides| {
                const term = try self.allocator().create(Term);
                term.* = .{ .node = cand_id, .children = sub_terms };
                overrides[binder] = term;
            }
            return true;
        }
        return false;
    }

    /// Claim the enclosing bag's member positions covered by an already
    /// fixed sub-bag term (a binder override), reusing its child terms.
    fn claimTermMembers(
        self: *ExplainCtx,
        bag: ENode.Bag,
        children: []?*const Term,
        matched: *std.ArrayListUnmanaged(u32),
        term: *const Term,
    ) error{OutOfMemory}!bool {
        const sub = switch (self.eg.nodes.items[term.node].node) {
            .bag => |sub| sub,
            else => return false,
        };
        if (sub.term_id != bag.term_id) return false;
        for (sub.members, term.children) |sub_member, sub_child| {
            const sub_root = self.eg.find(sub_member);
            var claimed = false;
            for (bag.members, 0..) |member, idx| {
                if (children[idx] != null) continue;
                if (self.eg.find(member) != sub_root) continue;
                children[idx] = sub_child.?;
                try matched.append(self.allocator(), @intCast(idx));
                claimed = true;
                break;
            }
            if (!claimed) return false;
        }
        return true;
    }

    /// Render a pattern instance as a resolved term. A bare binder renders
    /// its binding; an application finds a member node of `class` matching
    /// the pattern under the substitution (first member in id order) so
    /// the term is anchored on real graph nodes.
    fn renderPattern(
        self: *ExplainCtx,
        class: EClassId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
    ) error{OutOfMemory}!?*const Term {
        switch (pattern) {
            .binder => |binder_idx| {
                return try self.binderTerm(binder_idx, subst, binder_masks);
            },
            .app => {
                const root = self.eg.find(class);
                const members = self.eg.class_index.get(root) orelse {
                    return null;
                };
                for (members.items) |member_id| {
                    // `cod x` and `cod y` both instantiate `cod f` at
                    // `f := y` once `x = y`, but while `x = y` is under
                    // explanation only the one built over `y` does.
                    if (!self.bornInstance(member_id, pattern, subst)) {
                        continue;
                    }
                    if (try self.renderPatternAt(
                        member_id,
                        pattern,
                        subst,
                        binder_masks,
                    )) |term| return term;
                }
                return null;
            },
        }
    }

    /// Render an application pattern's instance anchored at one exact
    /// node. Null when this node does not instantiate the pattern under
    /// `subst` (class-anchored callers scan on to the next member).
    fn renderPatternAt(
        self: *ExplainCtx,
        node_id: ENodeId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
    ) error{OutOfMemory}!?*const Term {
        const pattern_app = switch (pattern) {
            .app => |app| app,
            .binder => return null,
        };
        const member = switch (self.eg.nodes.items[node_id].node) {
            .app => |app| app,
            .leaf => return null,
            .bag => |member_bag| {
                // A same-head pattern against a bag member: exact-cover
                // instance rendering.
                if (member_bag.term_id != pattern_app.term_id) {
                    return null;
                }
                const rendered = (try self.renderBag(
                    node_id,
                    pattern,
                    subst,
                    binder_masks,
                    false,
                    true,
                )) orelse return null;
                return rendered.term;
            },
        };
        if (member.term_id != pattern_app.term_id) return null;
        if (member.children.len != pattern_app.args.len) return null;
        const children = try self.allocator().alloc(
            ?*const Term,
            member.children.len,
        );
        for (
            pattern_app.args,
            member.children,
            0..,
        ) |sub_pattern, child, idx| {
            switch (child) {
                .bound => |leaf| {
                    const binder_idx = switch (sub_pattern) {
                        .binder => |b| b,
                        .app => return null,
                    };
                    const binding = subst[binder_idx] orelse {
                        return null;
                    };
                    if (binding != .bound or
                        binding.bound != leaf)
                    {
                        return null;
                    }
                    children[idx] = null;
                },
                .class => |child_class| {
                    switch (sub_pattern) {
                        .binder => |b| {
                            const binding = subst[b] orelse {
                                return null;
                            };
                            if (!self.eg.bindingsCompatible(
                                binding,
                                .{ .class = child_class },
                            )) return null;
                            children[idx] = (try self.binderTerm(
                                b,
                                subst,
                                binder_masks,
                            )) orelse return null;
                        },
                        .app => {
                            children[idx] =
                                (try self.renderPattern(
                                    child_class,
                                    sub_pattern,
                                    subst,
                                    binder_masks,
                                )) orelse return null;
                        },
                    }
                },
            }
        }
        const term = try self.allocator().create(Term);
        term.* = .{ .node = node_id, .children = children };
        return term;
    }

    /// Render a rule-edge endpoint anchored at the edge's exact recorded
    /// node. Anchoring keeps the running term's node identity in lockstep
    /// with the explanation-forest vertices, so every bridge call in edge
    /// processing short-circuits through its shape-equal fast path and
    /// descends only into strictly smaller children — the whole-term
    /// re-anchors that diverge on self-containing classes stay dead. Falls
    /// back to class-anchored rendering when the exact node cannot
    /// instantiate the pattern (the pre-anchoring behavior).
    fn renderEndpointAt(
        self: *ExplainCtx,
        node_id: ENodeId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
    ) error{OutOfMemory}!?*const Term {
        switch (pattern) {
            .app => {
                if (try self.renderPatternAt(
                    node_id,
                    pattern,
                    subst,
                    binder_masks,
                )) |term| return term;
                return try self.renderPattern(
                    self.eg.find(self.eg.nodes.items[node_id].class),
                    pattern,
                    subst,
                    binder_masks,
                );
            },
            .binder => |b| {
                const rep = (try self.binderTerm(
                    b,
                    subst,
                    binder_masks,
                )) orelse return null;
                if (nodeShapeEql(self.eg, rep.node, node_id)) return rep;
                // An override already pinned (seeded from the in-hand
                // term, or by the other endpoint) WINS even off-anchor:
                // overwriting it here would desynchronize a side already
                // rendered with it — the render fixpoint only detects
                // fill-count growth, not overwrites — and the citation
                // would pair endpoints from two different members of the
                // binding's class. Anchor drift costs the caller a
                // residual re-alignment, which processPath handles.
                if (self.rule_binder_terms) |overrides| {
                    if (overrides[b] != null) return rep;
                }
                // A bare-binder endpoint whose class representative is not
                // the recorded vertex's shape (a self-containing class
                // folds the compound away): anchor at the vertex and pin
                // the binder override so the step's citation renders the
                // same term everywhere in this edge.
                const anchored = (try self.termForNode(
                    node_id,
                    binder_masks[b],
                )) orelse return rep;
                if (self.rule_binder_terms) |overrides| {
                    overrides[b] = anchored;
                }
                return anchored;
            },
        }
    }

    /// Walk `pattern` against an already-rendered term, pinning each
    /// term-position binder's first structural occurrence as its
    /// edge-scoped override — provided the subterm satisfies the
    /// binder's avoid-mask (a mask-violating subterm falls back to the
    /// class representative, which `ensureExtraction` mask-filters).
    /// Bound-position and already-pinned binders are skipped; a shape
    /// mismatch (spliced bag, drifted representative) skips silently.
    fn seedOverridesFromTerm(
        self: *ExplainCtx,
        pattern: TemplateExpr,
        term: *const Term,
        subst: []const ?Child,
        binder_masks: []const u32,
        overrides: []?*const Term,
    ) void {
        switch (pattern) {
            .binder => |b| {
                if (overrides[b] != null) return;
                const binding = subst[b] orelse return;
                if (binding != .class) return;
                // The walk can descend through a same-head member that
                // is NOT the one the match resolved, so this subterm may
                // sit in a different class than the recorded binding —
                // harvesting it would make the citation a different
                // (wrong) instance. Only class-consistent subterms pin.
                const term_root = self.eg.find(
                    self.eg.nodes.items[term.node].class,
                );
                if (self.eg.find(binding.class) != term_root) return;
                const atoms = self.maskAtoms(binder_masks[b]);
                if (!self.termAvoidsAtoms(term, atoms)) return;
                overrides[b] = term;
            },
            .app => |app| {
                const stored = self.eg.nodes.items[term.node].node;
                switch (stored) {
                    .app => |napp| {
                        if (napp.term_id != app.term_id) return;
                        if (app.args.len != term.children.len) return;
                        for (app.args, term.children) |arg, maybe_child| {
                            const child = maybe_child orelse continue;
                            self.seedOverridesFromTerm(
                                arg,
                                child,
                                subst,
                                binder_masks,
                                overrides,
                            );
                        }
                    },
                    .leaf, .bag => return,
                }
            },
        }
    }

    /// Whether a rendered term's denotation avoids every listed atom,
    /// counting declared leaf dependencies (`leafAvoids`).
    fn termAvoidsAtoms(
        self: *const ExplainCtx,
        term: *const Term,
        atoms: []const LeafId,
    ) bool {
        if (atoms.len == 0) return true;
        switch (self.eg.nodes.items[term.node].node) {
            .leaf => |leaf| {
                for (atoms) |atom| {
                    if (!self.eg.leafAvoids(leaf, atom)) return false;
                }
            },
            .app => |app| {
                for (app.children) |child| {
                    if (child != .bound) continue;
                    for (atoms) |atom| {
                        if (child.bound == atom) return false;
                    }
                }
                for (term.children) |maybe_child| {
                    const child = maybe_child orelse continue;
                    if (!self.termAvoidsAtoms(child, atoms)) return false;
                }
            },
            .bag => {
                for (term.children) |maybe_child| {
                    const child = maybe_child orelse return false;
                    if (!self.termAvoidsAtoms(child, atoms)) return false;
                }
            },
        }
        return true;
    }

    /// The rendering of rule binder `b` under the current edge: the
    /// edge-scoped override when one is active (see `rule_binder_terms`),
    /// else the binding's representative term.
    fn binderTerm(
        self: *ExplainCtx,
        b: usize,
        subst: []const ?Child,
        binder_masks: []const u32,
    ) error{OutOfMemory}!?*const Term {
        if (self.rule_binder_terms) |overrides| {
            if (overrides[b]) |term| return term;
        }
        const binding = subst[b] orelse return null;
        return try self.bindingTerm(binding, binder_masks[b]);
    }

    /// Whether two nodes may be taken as one class: the forest path
    /// between them is unique, and it must cross no union under
    /// explanation (`in_flight`) nor, under an age bound, a younger edge.
    /// With nothing in flight and no bound every same-class pair
    /// qualifies and the forest is not consulted.
    fn knownJoined(self: *const ExplainCtx, n1: ENodeId, n2: ENodeId) bool {
        if (self.in_flight.items.len == 0 and self.age_bound == null) {
            return true;
        }
        const parents = self.eg.expl_parent.items;
        var a = n1;
        while (true) {
            var b = n2;
            while (true) {
                if (a == b) return true;
                const edge = parents[b] orelse break;
                if (!self.edgeKnown(edge.age)) break;
                b = edge.to;
            }
            const edge = parents[a] orelse return false;
            if (!self.edgeKnown(edge.age)) return false;
            a = edge.to;
        }
    }

    fn edgeKnown(self: *const ExplainCtx, age: u32) bool {
        if (!self.edgeInAge(age)) return false;
        return std.mem.indexOfScalar(u32, self.in_flight.items, age) == null;
    }

    /// The union that made two nodes one class: the youngest edge on the
    /// forest path between them. Null for unconnected nodes.
    fn joinAge(self: *const ExplainCtx, n1: ENodeId, n2: ENodeId) ?u32 {
        const parents = self.eg.expl_parent.items;
        var a = n1;
        var a_age: u32 = 0;
        while (true) {
            var b = n2;
            var b_age: u32 = 0;
            while (true) {
                if (a == b) return @max(a_age, b_age);
                const edge = parents[b] orelse break;
                b_age = @max(b_age, edge.age);
                b = edge.to;
            }
            const edge = parents[a] orelse return null;
            a_age = @max(a_age, edge.age);
            a = edge.to;
        }
    }

    /// Whether two shape-equal application terms may be aligned child
    /// by child: every pair of children may be taken as one class. Bags
    /// pair members their own way and always may.
    fn childrenKnownEqual(
        self: *const ExplainCtx,
        from: *const Term,
        to: *const Term,
    ) bool {
        if (self.eg.nodes.items[from.node].node != .app) return true;
        if (from.children.len != to.children.len) return true;
        for (from.children, to.children, 0..) |maybe_a, maybe_b, idx| {
            const a = maybe_a orelse continue;
            const b = maybe_b orelse continue;
            if (b == free_slot) {
                // Free at `to`: what `from` shows must be a member of
                // the class `to` was built over, without the union under
                // explanation.
                const born = switch (self.eg.nodes.items[to.node].born) {
                    .app => |app| app,
                    .leaf, .bag => return false,
                };
                const class = switch (born.children[idx]) {
                    .class => |c| c,
                    .bound => continue,
                };
                if (!self.knownIn(a.node, class)) return false;
                continue;
            }
            if (!self.knownJoined(a.node, b.node)) return false;
        }
        return true;
    }

    /// Whether two image nodes are why their arguments are one class:
    /// only joins through the image (`Justification.image`) lie between
    /// the two arguments. Those joins say the arguments are related
    /// because the images were. A congruence saying the images are
    /// related because the arguments are would then prove the images
    /// related from an older proof that they are, and that older proof
    /// is a route of its own. Only a congruence recorded between nodes
    /// already one class can be in this case, so no node is cut off.
    fn imagesJoinedArguments(
        self: *const ExplainCtx,
        left: ENodeId,
        right: ENodeId,
    ) bool {
        if (self.eg.image_heads.count() == 0) return false;
        const a = self.eg.imageArg(left) orelse return false;
        const b = self.eg.imageArg(right) orelse return false;
        const head = self.eg.nodes.items[left].born.app.term_id;
        if (!self.eg.image_heads.contains(head)) return false;
        if (self.eg.nodes.items[right].born.app.term_id != head) return false;
        return self.joinedByImages(
            self.eg.class_node.items[a],
            self.eg.class_node.items[b],
        );
    }

    /// Whether the forest path between two distinct nodes exists and is
    /// made of image joins alone.
    fn joinedByImages(self: *const ExplainCtx, n1: ENodeId, n2: ENodeId) bool {
        if (n1 == n2) return false;
        const parents = self.eg.expl_parent.items;
        var a = n1;
        while (true) {
            var b = n2;
            while (true) {
                if (a == b) return true;
                const edge = parents[b] orelse break;
                if (edge.just != .image) break;
                b = edge.to;
            }
            const edge = parents[a] orelse return false;
            if (edge.just != .image) return false;
            a = edge.to;
        }
    }

    /// Whether a route may cross an edge. A congruence says two nodes are
    /// equal because their children are; when a pair of children is one
    /// class only through a union under explanation, crossing it would
    /// assume what is being proved (`(g ∘ f) ∘ x` and `(g ∘ f) ∘ y` on
    /// the way from `x` to `y`).
    fn edgeUsable(self: *const ExplainCtx, just: Justification) bool {
        const congr = switch (just) {
            .congruence => |congr| congr,
            .rule, .pool_equation, .splice, .image => return true,
        };
        if (self.imagesJoinedArguments(congr.left, congr.right)) return false;
        if (self.in_flight.items.len == 0 and self.age_bound == null) {
            return true;
        }
        const left = switch (self.eg.nodes.items[congr.left].born) {
            .app => |app| app,
            .leaf, .bag => return true,
        };
        const right = switch (self.eg.nodes.items[congr.right].born) {
            .app => |app| app,
            .leaf, .bag => return true,
        };
        if (left.children.len != right.children.len) return true;
        for (left.children, right.children) |a, b| {
            if (a != .class or b != .class) continue;
            if (!self.knownJoined(
                self.eg.class_node.items[a.class],
                self.eg.class_node.items[b.class],
            )) return false;
        }
        return true;
    }

    /// Whether `node` may be taken as a member of `class` (a class id as
    /// a rule match recorded it).
    fn knownIn(self: *const ExplainCtx, node: ENodeId, class: EClassId) bool {
        return self.knownJoined(node, self.eg.class_node.items[class]);
    }

    /// A node as it was first built: its head over the creating nodes of
    /// the classes it was built over, all the way down. Every part of
    /// this term existed, in these classes, when the node was inserted.
    /// A bag keeps its members for life and renders as usual.
    fn birthTerm(
        self: *ExplainCtx,
        node_id: ENodeId,
    ) error{OutOfMemory}!*const Term {
        if (self.birth_terms.get(node_id)) |term| return term;
        const children: []?*const Term = switch (self.eg.nodes.items[node_id].born) {
            .leaf => &.{},
            .bag => {
                if (try self.termForNode(node_id, 0)) |term| return term;
                const bare = try self.allocator().create(Term);
                bare.* = .{ .node = node_id, .children = &.{} };
                return bare;
            },
            .app => |app| blk: {
                const children = try self.allocator().alloc(
                    ?*const Term,
                    app.children.len,
                );
                for (app.children, children) |child, *out| {
                    out.* = switch (child) {
                        .bound => null,
                        .class => |c| try self.birthTerm(
                            self.eg.class_node.items[c],
                        ),
                    };
                }
                break :blk children;
            },
        };
        const term = try self.allocator().create(Term);
        term.* = .{ .node = node_id, .children = children };
        try self.birth_terms.put(self.allocator(), node_id, term);
        return term;
    }

    /// Whether an application node's binder arguments, as the node was
    /// built, may be taken as members of their bindings' classes.
    fn bornInstance(
        self: *const ExplainCtx,
        node_id: ENodeId,
        pattern: TemplateExpr,
        subst: []const ?Child,
    ) bool {
        const pattern_app = switch (pattern) {
            .app => |app| app,
            .binder => return true,
        };
        const born = switch (self.eg.nodes.items[node_id].born) {
            .app => |app| app,
            .leaf, .bag => return true,
        };
        if (born.children.len != pattern_app.args.len) return true;
        for (pattern_app.args, born.children) |arg, child| {
            const b = switch (arg) {
                .binder => |b| b,
                .app => continue,
            };
            const binding = subst[b] orelse continue;
            if (binding != .class or child != .class) continue;
            if (!self.knownIn(
                self.eg.class_node.items[child.class],
                binding.class,
            )) return false;
        }
        return true;
    }

    /// The representative term of a binding: the binder's step-consistent
    /// rendering (class extraction under the binder's avoid-mask for
    /// class bindings, the atom's own leaf node for bound bindings used
    /// in term positions).
    fn bindingTerm(
        self: *ExplainCtx,
        binding: Child,
        mask_id: u32,
    ) error{OutOfMemory}!?*const Term {
        switch (binding) {
            .class => |c| {
                if (self.route_targets.contains(self.eg.find(c))) {
                    return try self.memberTerm(c, mask_id);
                }
                const rep = try self.classTerm(c, mask_id);
                if (rep) |term| {
                    if (self.knownIn(term.node, c)) return rep;
                }
                // The representative is in the binding's class only
                // through a union under explanation (`in_flight`):
                // aligning the chain onto the instance it states would
                // need the very equation under proof. The class's
                // creating node is in it without that union.
                const born = try self.birthTerm(self.eg.class_node.items[c]);
                if (self.termAvoidsAtoms(born, self.maskAtoms(mask_id))) {
                    return born;
                }
                return rep;
            },
            .bound => |leaf| {
                const node_id = (try self.eg.lookupNode(
                    .{ .leaf = leaf },
                )) orelse return null;
                const term = try self.allocator().create(Term);
                term.* = .{ .node = node_id, .children = &.{} };
                return term;
            },
        }
    }
};
