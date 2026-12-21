//! Explanation extraction for the `conversion?` egraph: writes out why two
//! resolved terms are equal as a sequence of single-rule rewrite `Step`s. `EGraph.explain` (in `egraph.zig`) is the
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
const RegroupJust = eg_mod.RegroupJust;
const SpliceExpansion = eg_mod.SpliceExpansion;
const PremiseJust = eg_mod.PremiseJust;
const justEndpoints = eg_mod.justEndpoints;
const history_mod = @import("history.zig");
const History = history_mod.History;
const Mask = history_mod.Mask;
const no_mask = history_mod.no_mask;
const no_bound = history_mod.no_bound;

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

/// Whether a rendered term's denotation avoids every listed atom,
/// counting declared leaf dependencies (`leafAvoids`).
pub fn termAvoids(
    eg: *const EGraph,
    term: *const Term,
    atoms: []const LeafId,
) bool {
    if (atoms.len == 0) return true;
    switch (eg.nodes.items[term.node].node) {
        .leaf => |leaf| {
            for (atoms) |atom| {
                if (!eg.leafAvoids(leaf, atom)) return false;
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
                if (!termAvoids(eg, child, atoms)) return false;
            }
        },
        .bag => {
            for (term.children) |maybe_child| {
                const child = maybe_child orelse return false;
                if (!termAvoids(eg, child, atoms)) return false;
            }
        },
    }
    return true;
}

/// Re-pair a seed-time term's children with its nodes' current member
/// order. Bag members re-sort in place as unions land, so a Term built
/// before saturation may no longer parallel its node. Children are
/// reused verbatim (they pin the written formula's representatives) —
/// only the bag-level pairing moves. Null when no pairing exists: a
/// splice changed the member count, or a member's class drifted away
/// from every child (the caller treats the edge as unexplainable).
pub fn refreshTerm(
    eg: *EGraph,
    term: *const Term,
) error{OutOfMemory}!?*const Term {
    if (eg.ac_heads.count() == 0) return term;
    switch (eg.nodes.items[term.node].node) {
        .leaf => return term,
        .app => {
            var children: ?[]?*const Term = null;
            for (term.children, 0..) |maybe_child, idx| {
                const child = maybe_child orelse continue;
                const fixed = (try refreshTerm(eg, child)) orelse {
                    return null;
                };
                if (fixed == child) continue;
                if (children == null) {
                    children = try eg.allocator.dupe(
                        ?*const Term,
                        term.children,
                    );
                }
                children.?[idx] = fixed;
            }
            const updated = children orelse return term;
            const copy = try eg.allocator.create(Term);
            copy.* = .{ .node = term.node, .children = updated };
            return copy;
        },
        .bag => |bag| {
            if (term.children.len != bag.members.len) return null;
            const children = try eg.allocator.alloc(
                ?*const Term,
                bag.members.len,
            );
            @memset(children, null);
            for (term.children) |maybe_child| {
                const child = maybe_child orelse return null;
                const fixed = (try refreshTerm(eg, child)) orelse {
                    return null;
                };
                const root = eg.find(
                    eg.nodes.items[fixed.node].class,
                );
                var placed = false;
                for (bag.members, 0..) |member, idx| {
                    if (children[idx] != null) continue;
                    if (eg.find(member) != root) continue;
                    children[idx] = fixed;
                    placed = true;
                    break;
                }
                if (!placed) return null;
            }
            const copy = try eg.allocator.create(Term);
            copy.* = .{ .node = term.node, .children = children };
            return copy;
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
    /// How deep proofs within proofs may go.
    max_depth: usize = 64,
    /// Bag heads whose repeated members a proof line may drop: the
    /// checker reads lines modulo an idempotence law for them (see
    /// `regroupEdges`).
    repeats_absorbed: []const u32 = &.{},
};

const Traversed = struct {
    just: Justification,
    /// When what the edge rests on was known.
    age: u32,
    /// True when the traversal runs the justification's semantic direction
    /// (endpoint a -> endpoint b).
    forward: bool,
};

/// Writes out why two terms are equal.
///
/// The e-graph records what it did in order, so every edge between two
/// nodes has an age, and the proof of an edge uses only older ones
/// (`bound`). This alone keeps proofs from going round in circles: a
/// proof inside a proof has a lower bound, or the same one and smaller
/// terms. The price is that everything must be read as it was then: when
/// a step asks whether two classes are one, or for a term of a class, the
/// answer is the one at the time (`History`).
pub const ExplainCtx = struct {
    eg: *EGraph,
    rules: []const Rule,
    opts: ExplainOptions,
    history: *History,
    /// What may be used: the edges older than this.
    bound: u32 = no_bound,
    /// The step being written, if one is.
    crossing: ?*Crossing = null,
    steps: std.ArrayListUnmanaged(Step) = .empty,
    depth: usize = 0,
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
    /// Per-binder term overrides for the rule edge currently rendering
    /// its endpoints (null outside `renderRuleEndpoints`). A residual
    /// binder claimed member-wise as a same-head sub-bag must render as
    /// that exact bag term EVERYWHERE in the edge — endpoint children,
    /// the opposite endpoint's pattern rendering, and the step bindings —
    /// or the lowering's rule-instance seam cannot align (the class's
    /// minimal representative may not even share the bag's head).
    rule_binder_terms: ?[]?*const Term = null,
    /// Lazily built undirected adjacency over forest + alternate edges;
    /// see `routeAdj`.
    route_adj: ?[]std.ArrayListUnmanaged(RouteEdge) = null,
    /// Lazily computed per-rule-slot single-orientation flags; see
    /// `ruleDirected`.
    rule_directed: ?[]const bool = null,
    /// Lazily built index for `regroupEdges`.
    regroups: ?Regroups = null,
    /// Per edge: the price of what crossing it writes first
    /// (`childPrice`).
    child_prices: std.AutoHashMapUnmanaged(PriceKey, Price) = .{},
    /// Per pair of nodes and bound: the price of the cheapest route
    /// (`distance`).
    distances: std.AutoHashMapUnmanaged(DistanceKey, Distance) = .{},
    /// Per node, goal and bound: the `distance` search, kept so that a
    /// call asking for more takes it on from where the last one stopped.
    searches: std.AutoHashMapUnmanaged(SearchKey, *Search) = .{},
    /// Per goal term: its base-cost search backwards, as far as it has
    /// gone (`toGoal`).
    backs: std.AutoHashMapUnmanaged(*const Term, *Back) = .{},
    /// Per class: its nodes, listed once a backward search needs them.
    class_nodes: ?std.AutoHashMapUnmanaged(EClassId, std.ArrayListUnmanaged(ENodeId)) = null,
    /// Per bag: the regroup edges to it, once every bag has been asked
    /// for its own (`regroupsInto`).
    regroups_into: ?std.AutoHashMapUnmanaged(ENodeId, std.ArrayListUnmanaged(RouteEdge)) = null,
    /// Per term: `termHash`, worked out once.
    term_hashes: std.AutoHashMapUnmanaged(*const Term, u64) = .{},
    /// Each term's size, counted once: terms share their parts, so a
    /// term counted as a tree could cost its size many times over.
    sizes: std.AutoHashMapUnmanaged(*const Term, usize) = .{},
    /// The equations already tried in vain, with what they were tried
    /// under (`Attempt`): the same attempt would fail the same way.
    failed: std.AutoHashMapUnmanaged(Attempt, void) = .{},
    /// How many times `max_steps` or `max_depth` cut an attempt short. An
    /// attempt during which this grew may not fail again elsewhere, so it
    /// is not recorded in `failed`.
    cuts: usize = 0,
    /// Reused `weightedPath` scratch: a distance and backlink slot per
    /// node, allocated once. A search reaches the nodes of one class only,
    /// so each call puts back the slots the last one wrote (`touched`)
    /// rather than wiping them all.
    dijkstra: ?struct {
        dist: []usize,
        prev: []?WeightedPrev,
        done: []bool,
        touched: std.ArrayListUnmanaged(ENodeId) = .empty,
    } = null,

    fn allocator(self: *ExplainCtx) std.mem.Allocator {
        return self.eg.allocator;
    }

    fn maskContains(atoms: []const LeafId, leaf: LeafId) bool {
        return std.mem.indexOfScalar(LeafId, atoms, leaf) != null;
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
    /// false to give up (caps or an unexplainable gap), with nothing
    /// emitted.
    pub fn explainTerms(
        self: *ExplainCtx,
        from: *const Term,
        to: *const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        if (self.steps.items.len > self.opts.max_steps or self.depth >= self.opts.max_depth) {
            self.cuts += 1;
            return false;
        }
        self.depth += 1;
        defer self.depth -= 1;
        if (!self.partials.contains(to) and termEql(self.eg, from, to)) return true;
        const attempt = self.attemptOf(from, to);
        if (self.failed.contains(attempt)) return false;
        const cuts = self.cuts;
        if (try self.explainAnew(from, to, pos)) return true;
        if (self.cuts == cuts) try self.failed.put(self.allocator(), attempt, {});
        return false;
    }

    fn explainAnew(
        self: *ExplainCtx,
        from: *const Term,
        to: *const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        if (from.node == to.node) return try self.alignChildren(from, to, pos);
        if (self.equalByParts(from, to) and try self.alignChildren(from, to, pos)) {
            return true;
        }
        const mark = self.steps.items.len;
        if (try self.walk(from, to, pos)) return true;
        self.steps.shrinkRetainingCapacity(mark);
        return false;
    }

    /// An equation to be proved, with all that its proof depends on
    /// besides the terms: what may be used, what must be avoided, and
    /// what the step being written takes the classes to be.
    const Attempt = struct {
        from: *const Term,
        to: *const Term,
        bound: u32,
        limit: u32,
        partial: bool,
        avoid: u64,
        scope: u64,
    };

    fn attemptOf(self: *const ExplainCtx, from: *const Term, to: *const Term) Attempt {
        // Binder overrides are set only while a rule's endpoints render,
        // which explains no equation: no attempt depends on them.
        std.debug.assert(self.rule_binder_terms == null);
        var scope = std.hash.Wyhash.init(0);
        for (self.scope.items) |entry| {
            std.hash.autoHash(&scope, entry.atom);
            std.hash.autoHash(&scope, entry.part);
        }
        return .{
            .from = from,
            .to = to,
            .bound = self.bound,
            .limit = if (self.crossing) |crossing| crossing.limit else self.bound,
            .partial = self.partials.contains(to),
            .avoid = std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(self.lift_avoid.items)),
            .scope = scope.final(),
        };
    }

    /// `explainTerms` using only what is older than `bound`.
    fn explainBefore(
        self: *ExplainCtx,
        bound: u32,
        from: *const Term,
        to: *const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        const outer = self.bound;
        self.bound = bound;
        defer self.bound = outer;
        return try self.explainTerms(from, to, pos);
    }

    /// The steps from `from` to `to`, using only what is older than
    /// `bound`, as a proof of its own: what a premise needs.
    fn explainPremise(
        self: *ExplainCtx,
        bound: u32,
        from: *const Term,
        to: *const Term,
    ) error{OutOfMemory}!?[]const Step {
        const steps = self.steps;
        const lift_avoid = self.lift_avoid;
        const lift_avoid_origin = self.lift_avoid_origin;
        self.steps = .empty;
        self.lift_avoid = .empty;
        self.lift_avoid_origin = .empty;
        defer {
            self.steps = steps;
            self.lift_avoid = lift_avoid;
            self.lift_avoid_origin = lift_avoid_origin;
        }
        if (!try self.explainBefore(bound, from, to, &.{})) return null;
        return self.steps.items;
    }

    /// Whether two terms of one shape are equal because their parts are,
    /// as far as is known. Their nodes look alike now; a pair whose parts
    /// joined only later (`f ∘ x` and `f ∘ y` under a pool equation
    /// between them, once `x = y`) is the route search's business. So is
    /// a pair under a head no `@congr` rule lifts through: equal parts
    /// never joined them, and no line could say they did.
    fn equalByParts(self: *const ExplainCtx, from: *const Term, to: *const Term) bool {
        return nodeShapeEql(self.eg, from.node, to.node) and
            self.eg.congruenceAllowed(self.eg.nodes.items[from.node].node) and
            self.childrenKnownEqual(from, to) and
            !self.imagesJoinedArguments(from.node, to.node);
    }

    /// The chain's term on its way along a route.
    const Hand = struct {
        term: *const Term,
        /// The node of the route the chain has come to.
        vertex: ENodeId,
        /// The bound the term was come by under.
        bound: u32,
        /// Whether it is still the term the walk set out with.
        unmoved: bool = false,
    };

    /// One edge being crossed.
    const Crossing = struct {
        /// The bound what the step states needs. It starts at the edge's
        /// age, and a term for one of the rule's variables that was found
        /// only later raises it: what a `@congr` rule keeps apart from a
        /// variable has to be rid of it before the rule is applied, and a
        /// term without it may be younger than the edge.
        needed: u32,
        /// The bound of the walk, which `needed` has to stay below.
        limit: u32,
        /// The term the step has to end at, when nothing can be rewritten
        /// in that term afterwards.
        landing: ?*const Term,
    };

    /// The node a traversed edge leads to.
    fn endOf(edge: Traversed) ENodeId {
        const ends = justEndpoints(edge.just);
        return if (edge.forward) ends.b else ends.a;
    }

    /// The nodes a chain has left, and the size of the term it had there.
    const Left = std.AutoArrayHashMapUnmanaged(ENodeId, usize);

    /// Whether `term` is at a node the chain has left, and no smaller than
    /// the term it had there.
    fn wentBack(self: *ExplainCtx, left: *const Left, term: *const Term) !bool {
        const was = left.get(term.node) orelse return false;
        return try self.sizeOf(term) >= was;
    }

    /// The number of nodes in `term` read as a tree, saturating.
    fn sizeOf(self: *ExplainCtx, term: *const Term) error{OutOfMemory}!usize {
        if (self.sizes.get(term)) |size| return size;
        var size: usize = 1;
        for (term.children) |maybe_child| {
            if (maybe_child) |child| size +|= try self.sizeOf(child);
        }
        try self.sizes.put(self.allocator(), term, size);
        return size;
    }

    /// Walk a route: cross its edges in order, then close what is left to
    /// `to`.
    fn walk(
        self: *ExplainCtx,
        from: *const Term,
        to: *const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        var left: Left = .empty;
        var closed: Closed = .empty;
        var path = (try self.findRoute(from.node, to.node, left.keys(), &closed)) orelse return false;
        var hand = Hand{ .term = from, .vertex = from.node, .bound = self.bound, .unmoved = true };
        var i: usize = 0;
        while (i < path.len) {
            try left.put(self.allocator(), hand.vertex, try self.sizeOf(hand.term));
            const before = hand;
            const mark = self.steps.items.len;
            if (againstRule(path[i])) {
                const stretch = path[i..stretchEnd(path, i)];
                const last = if (i + stretch.len == path.len) to else null;
                if (try self.crossBack(&hand, stretch, last, pos)) {
                    i += stretch.len;
                    continue;
                }
            } else {
                const landing = self.fixedLanding(to, path[i..]);
                if (try self.cross(&hand, path[i], landing, &left, pos)) {
                    i += 1;
                    if (nodeShapeEql(self.eg, hand.term.node, hand.vertex)) continue;
                    // The rule wrote what the term showed, which is not the
                    // node the route went on from: go on from there.
                    const node = hand.term.node;
                    if (try self.wentBack(&left, hand.term)) return false;
                    path = (try self.findRoute(node, to.node, left.keys(), &closed)) orelse return false;
                    hand = .{ .term = hand.term, .vertex = node, .bound = self.bound };
                    i = 0;
                    continue;
                }
            }
            // The edge cannot be crossed from here: go round it, if there
            // is another way.
            hand = before;
            self.steps.shrinkRetainingCapacity(mark);
            // A route made of fused edges may offer the same one again.
            const gop = try closed.set.getOrPut(self.allocator(), Closed.keyOf(path[i].just, path[i].age));
            if (gop.found_existing) return false;
            path = (try self.findRoute(hand.vertex, to.node, left.keys(), &closed)) orelse return false;
            i = 0;
        }
        if (hand.term == to) return true;
        if (nodeShapeEql(self.eg, hand.term.node, to.node) and
            try self.alignChildren(hand.term, to, pos)) return true;
        if (!try self.toOwnTerm(&hand, pos)) return false;
        return try self.alignChildren(hand.term, to, pos);
    }

    /// Edges a walk has found it cannot cross.
    const Closed = struct {
        set: std.AutoHashMapUnmanaged(Key, void) = .{},

        const empty: Closed = .{};
        const Key = struct { a: ENodeId, b: ENodeId, age: u32 };

        fn keyOf(just: Justification, age: u32) Key {
            const ends = justEndpoints(just);
            return .{ .a = ends.a, .b = ends.b, .age = age };
        }

        fn has(self: *const Closed, just: Justification, age: u32) bool {
            return self.set.contains(keyOf(just, age));
        }
    };

    /// Where the stretch of `path` from `start` ends that runs against
    /// its rules. A regroup ends it too: `crossBack` crosses a stretch
    /// turned round, and a regroup is only ever crossed the way it was
    /// found (`processRegroup`).
    fn stretchEnd(path: []const Traversed, start: usize) usize {
        var end = start;
        for (path[start..], start..) |edge, i| {
            if (withRule(edge) or edge.just == .regroup) break;
            if (againstRule(edge)) end = i + 1;
        }
        return end;
    }

    /// Cross a stretch that runs against its rules: walk it from its far
    /// end, with the rules, and flip the steps. `to` is the term the
    /// whole route has to come to, where the stretch ends the route.
    fn crossBack(
        self: *ExplainCtx,
        hand: *Hand,
        stretch: []const Traversed,
        to: ?*const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        const first = stretch[0];
        const last = stretch[stretch.len - 1];
        const vertex = last.just.rule.from_node;
        const given = if (to) |term| term.node == vertex else false;
        if (given) try self.concretize(to.?);
        const far = if (given) to.? else try self.ownTerm(vertex);
        const mark = self.steps.items.len;
        var back = Hand{ .term = far, .vertex = vertex, .bound = self.bound, .unmoved = true };
        var i = stretch.len;
        while (i > 0) {
            i -= 1;
            const flipped = Traversed{
                .just = stretch[i].just,
                .age = stretch[i].age,
                .forward = !stretch[i].forward,
            };
            if (!try self.cross(&back, flipped, null, &.empty, pos)) return false;
        }
        const written = try self.allocator().dupe(Step, self.steps.items[mark..]);
        self.steps.shrinkRetainingCapacity(mark);
        // The stretch's first edge may have been crossed with terms known
        // only later than it; the join may use what they rest on, but
        // never what the walk itself is bounded by.
        const join = if (back.bound < self.bound) @max(first.age, back.bound) else first.age;
        if (!try self.explainBefore(join, hand.term, back.term, pos)) {
            if (!try self.toOwnTerm(hand, pos)) return false;
            if (!try self.explainBefore(join, hand.term, back.term, pos)) return false;
        }
        std.mem.reverse(Step, written);
        for (written) |step| try self.steps.append(self.allocator(), flipStep(step));
        hand.* = .{ .term = far, .vertex = vertex, .bound = last.age };
        return true;
    }

    /// The cheapest route between two nodes of a class that passes none
    /// of `left`.
    fn findRoute(
        self: *ExplainCtx,
        n1: ENodeId,
        n2: ENodeId,
        left: []const ENodeId,
        closed: *const Closed,
    ) error{OutOfMemory}!?[]const Traversed {
        return try self.fuseImages((try self.weightedPath(n1, n2, left, closed)) orelse return null);
    }

    /// Bring the term in hand to the own term of the node it has come to.
    /// The bound covers both terms: the own term's parts may have joined
    /// their classes after the parts of the term in hand did.
    fn toOwnTerm(self: *ExplainCtx, hand: *Hand, pos: []const u32) error{OutOfMemory}!bool {
        const own = try self.ownTerm(hand.vertex);
        const bound = @min(self.bound, @max(hand.bound, try self.history.holdsFrom(own)));
        if (!try self.explainBefore(bound, hand.term, own, pos)) return false;
        hand.term = own;
        return true;
    }

    /// `to`, when the rule at the head of `rest` has to write it as it
    /// is: the route has no other rule to go, and nothing can be
    /// rewritten in `to`.
    fn fixedLanding(
        self: *const ExplainCtx,
        to: *const Term,
        rest: []const Traversed,
    ) ?*const Term {
        if (!withRule(rest[0]) or self.partials.contains(to)) return null;
        for (rest[1..]) |edge| if (edge.just != .congruence) return null;
        if (self.unliftable(to, self.liftRestrictions(to.node)) == null) return null;
        return to;
    }

    /// Cross one edge: with the term in hand if what was known before the
    /// edge is enough for that and it takes the chain on, else with the
    /// node's own term, which always fits. Where a `@congr` rule keeps the chain from reaching
    /// that, the term in hand has to do after all, on what was known when
    /// the chain came by it. The bound falls at each of these, but for
    /// the term the walk set out with: what is proved then is of its
    /// parts, which are smaller.
    fn cross(
        self: *ExplainCtx,
        hand: *Hand,
        edge: Traversed,
        landing: ?*const Term,
        left: *const Left,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        if (hand.term.node == hand.vertex) {
            hand.bound = @min(self.bound, try self.history.holdsFrom(hand.term));
        }
        const late = hand.*;
        const mark = self.steps.items.len;
        if (try self.crossWith(hand, edge, edge.age, landing, pos) and
            !try self.wentBack(left, hand.term)) return true;
        hand.* = late;
        self.steps.shrinkRetainingCapacity(mark);
        if (try self.toOwnTerm(hand, pos)) {
            return try self.crossWith(hand, edge, edge.age, landing, pos);
        }
        self.steps.shrinkRetainingCapacity(mark);
        if (late.bound <= edge.age or (late.bound == self.bound and !late.unmoved)) return false;
        return try self.crossWith(hand, edge, late.bound, landing, pos);
    }

    /// Cross one edge with the term in hand, on what is older than
    /// `bound`.
    fn crossWith(
        self: *ExplainCtx,
        hand: *Hand,
        edge: Traversed,
        bound: u32,
        landing: ?*const Term,
        pos: []const u32,
    ) error{OutOfMemory}!bool {
        var crossing = Crossing{
            .needed = bound,
            .limit = self.bound,
            .landing = landing,
        };
        const outer_crossing = self.crossing;
        const outer_bound = self.bound;
        self.crossing = &crossing;
        self.bound = bound;
        defer {
            self.crossing = outer_crossing;
            self.bound = outer_bound;
        }
        hand.* = .{
            .term = (try self.processEdge(hand.term, edge, pos)) orelse return false,
            .vertex = endOf(edge),
            .bound = crossing.needed,
        };
        return true;
    }

    fn knownJoined(self: *const ExplainCtx, n1: ENodeId, n2: ENodeId) bool {
        return self.history.joined(n1, n2, self.bound);
    }

    /// Whether `node` may be taken as a member of `class` (a class id as
    /// a rule match recorded it).
    fn knownIn(self: *const ExplainCtx, node: ENodeId, class: EClassId) bool {
        return self.knownJoined(node, self.eg.class_node.items[class]);
    }

    /// Whether two classes may be taken as one.
    fn knownOne(self: *const ExplainCtx, a: EClassId, b: EClassId) bool {
        const class_node = self.eg.class_node.items;
        return self.knownJoined(class_node[a], class_node[b]);
    }

    /// Whether `term` may be taken as a term of `class`: its node is a
    /// member, and its parts belong in that node.
    fn holdsIn(self: *ExplainCtx, term: *const Term, class: EClassId) error{OutOfMemory}!bool {
        return self.knownIn(term.node, class) and
            try self.history.holdsFrom(term) <= self.bound;
    }

    /// Whether `term`, read over `node`, may be taken as a term of it.
    fn standsFor(self: *ExplainCtx, term: *const Term, node: ENodeId) error{OutOfMemory}!bool {
        if (!nodeShapeEql(self.eg, term.node, node)) return false;
        switch (self.eg.nodes.items[node].born) {
            .leaf => {},
            .app => |app| for (app.children, term.children) |child, part| {
                if (child == .class and !try self.holdsIn(part.?, child.class)) return false;
            },
            .bag => for (try self.history.bagMembers(node), term.children) |member, part| {
                if (!try self.holdsIn(part.?, member)) return false;
            },
        }
        return true;
    }

    /// What a rule's premises may be proved with: what was known when it
    /// fired, or, where the step states a term known only later, from
    /// then on.
    fn premiseBound(
        self: *ExplainCtx,
        fired_at: u32,
        bindings: []const ?BindingValue,
    ) error{OutOfMemory}!u32 {
        var bound = fired_at;
        for (bindings) |maybe_binding| {
            const binding = maybe_binding orelse continue;
            switch (binding) {
                .term => |term| bound = @max(bound, try self.history.holdsFrom(term)),
                else => {},
            }
        }
        return bound;
    }

    /// A node's own term (`History.termOfNode`).
    fn ownTerm(self: *ExplainCtx, node: ENodeId) error{OutOfMemory}!*const Term {
        return (try self.history.termOfNode(node, no_mask)).?;
    }

    /// The smallest term of a class without the variables of `mask`, as
    /// things stand; the step being written may make do with one found
    /// later (see `Crossing.needed`).
    fn classTerm(self: *ExplainCtx, class: EClassId, mask: Mask) error{OutOfMemory}!?*const Term {
        const node = self.eg.class_node.items[class];
        const limit = if (self.crossing) |crossing| crossing.limit else self.bound;
        const found = (try self.history.termOfClass(node, mask, self.bound, limit)) orelse return null;
        if (self.crossing) |crossing| crossing.needed = @max(crossing.needed, found.bound);
        return found.term;
    }

    /// A bag node as it was built, its members in their order now.
    fn bagOf(self: *ExplainCtx, node: ENodeId) error{OutOfMemory}!ENode.Bag {
        return .{
            .term_id = self.eg.nodes.items[node].born.bag.term_id,
            .members = try self.history.bagMembers(node),
        };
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
        return .{ .forward = true, .age = @max(first.age, second.age), .just = .{ .image = .{
            .left = if (first.forward) a.left else a.right,
            .right = if (second.forward) b.right else b.left,
            .left_arg = if (first.forward) a.left_arg else a.right_arg,
            .right_arg = if (second.forward) b.right_arg else b.left_arg,
            .fired_at = @max(a.fired_at, b.fired_at),
        } } };
    }

    /// A rule edge the route takes from the side the rule wrote to the
    /// side it matched.
    fn againstRule(edge: Traversed) bool {
        return edge.just == .rule and !edge.forward;
    }

    fn withRule(edge: Traversed) bool {
        return edge.just == .rule and edge.forward;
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
        const member = switch (self.eg.nodes.items[node_id].born) {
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
                        // What the chain shows here must be known to be
                        // the variable's.
                        if (binding == .class) {
                            if (shown) |term| {
                                if (!try self.holdsIn(term, binding.class)) {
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
                            .{ .args = pattern_app.args, .term = hint },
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

    /// What the chain shows for the variables that stand beside a part of
    /// a pattern.
    const Beside = struct { args: []const TemplateExpr, term: ?*const Term };

    /// `patternTarget` at a member of `class` that was built in the
    /// pattern's shape: the one `hint` shows, else the one whose own
    /// variables were the first to be what `beside` shows for them.
    fn patternTargetIn(
        self: *ExplainCtx,
        class: EClassId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        hint: ?*const Term,
        beside: Beside,
    ) error{OutOfMemory}!?*const Term {
        if (hint) |h| {
            if (self.knownIn(h.node, class) and self.bornInstance(h.node, pattern, subst)) {
                if (try self.patternTarget(h.node, pattern, subst, h)) |term| {
                    return term;
                }
            }
        }
        const members = self.eg.class_index.get(self.eg.find(class)) orelse return null;
        var best: ?*const Term = null;
        var best_from: u32 = undefined;
        for (members.items) |member_id| {
            if (!self.knownIn(member_id, class)) continue;
            if (!self.bornInstance(member_id, pattern, subst)) continue;
            const from = self.agreesFrom(member_id, pattern, beside);
            if (best != null and from >= best_from) continue;
            best = (try self.patternTarget(member_id, pattern, subst, null)) orelse continue;
            best_from = from;
        }
        return best;
    }

    /// The least bound under which the variables of `pattern` at `node`
    /// are what `beside` shows for them.
    fn agreesFrom(
        self: *const ExplainCtx,
        node: ENodeId,
        pattern: TemplateExpr,
        beside: Beside,
    ) u32 {
        const term = beside.term orelse return 0;
        if (term.children.len != beside.args.len) return 0;
        const born = switch (self.eg.nodes.items[node].born) {
            .app => |app| app,
            .leaf, .bag => return 0,
        };
        if (born.children.len != pattern.app.args.len) return 0;
        var bound: u32 = 0;
        for (pattern.app.args, born.children) |arg, child| {
            if (arg != .binder or child != .class) continue;
            for (beside.args, term.children) |other, maybe_shown| {
                if (other != .binder or other.binder != arg.binder) continue;
                const shown = maybe_shown orelse continue;
                const from = self.history.joinedFrom(
                    self.eg.class_node.items[child.class],
                    shown.node,
                );
                bound = @max(bound, from orelse no_bound);
            }
        }
        return bound;
    }

    /// Fill what is still free in a pattern target with the own terms of
    /// the nodes its nodes were built over.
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
                    .class => |c| try self.ownTerm(self.eg.class_node.items[c]),
                    .bound => null,
                };
            } else try self.concretize(child);
        }
    }

    const RouteEdge = struct {
        just: Justification,
        age: u32,
        /// Traversal along this entry runs the justification's semantic
        /// direction (endpoint a -> endpoint b).
        forward: bool,
        to: ENodeId,
    };

    /// Undirected adjacency over the full recorded edge graph (forest +
    /// alternates).
    fn routeAdj(
        self: *ExplainCtx,
    ) error{OutOfMemory}![]std.ArrayListUnmanaged(RouteEdge) {
        if (self.route_adj) |adj| return adj;
        const adj = try self.allocator().alloc(
            std.ArrayListUnmanaged(RouteEdge),
            self.eg.nodes.items.len,
        );
        @memset(adj, .empty);
        for (self.history.edges) |edge| {
            const ends = justEndpoints(edge.just);
            // The images are one class because the arguments are, and the
            // other way round: see `imagesJoinedArguments`.
            if (edge.just == .congruence and
                self.imagesJoinedArguments(ends.a, ends.b)) continue;
            try adj[ends.a].append(self.allocator(), .{
                .just = edge.just,
                .age = edge.age,
                .forward = true,
                .to = ends.b,
            });
            try adj[ends.b].append(self.allocator(), .{
                .just = edge.just,
                .age = edge.age,
                .forward = false,
                .to = ends.a,
            });
        }
        self.route_adj = adj;
        return adj;
    }

    /// Emission-cost heuristic for one recorded edge's own line. A
    /// directed rule (a `@compute` fold or a theorem enrolled in a
    /// single orientation) is cheap along its enrolled direction, where
    /// the lowering cites it as it is stated, and expensive against it,
    /// where the lowering must interpose the relation's `symm`.
    /// Everything else is plain route length. An edge's price adds what
    /// crossing it writes first (`childPrice`), so this is a lower bound
    /// on it.
    fn baseCost(self: *ExplainCtx, re: RouteEdge) error{OutOfMemory}!usize {
        return switch (re.just) {
            .congruence, .splice, .regroup => 1,
            .pool_equation, .image => 2,
            .rule => |r| blk: {
                const directed = try self.ruleDirected();
                if (!directed[r.rule_slot]) break :blk 2;
                break :blk if (re.forward) 1 else 6;
            },
        };
    }

    /// A price worked out as far as a search needed it: exactly, or only
    /// as a bound from below once it passed the search's limit.
    const Price = struct {
        at_least: usize,
        exact: bool,

        /// Nothing can be written.
        const none: Price = .{ .at_least = std.math.maxInt(usize), .exact = true };

        fn of(price: usize) Price {
            return .{ .at_least = price, .exact = true };
        }

        fn isNone(price: Price) bool {
            return price.exact and price.at_least == std.math.maxInt(usize);
        }

        /// A price found before, if it answers a search with `limit`.
        fn under(price: Price, limit: usize) ?Price {
            return if (price.exact or price.at_least > limit) price else null;
        }
    };

    /// The parts of a price added up, each worked out under what is left
    /// of the limit; it stops at the first that passes it.
    const Sum = struct {
        total: usize = 0,
        limit: usize,
        /// Set at the first part priced only from below, or that cannot
        /// be written.
        result: ?Price = null,

        fn room(sum: *const Sum) usize {
            return sum.limit -| sum.total;
        }

        fn done(sum: *const Sum) bool {
            return sum.result != null;
        }

        fn add(sum: *Sum, part: Price) void {
            if (sum.result != null) return;
            if (part.isNone()) {
                sum.result = Price.none;
                return;
            }
            sum.total +|= part.at_least;
            if (!part.exact) sum.result = .{ .at_least = sum.total, .exact = false };
        }

        fn price(sum: *const Sum) Price {
            return sum.result orelse Price.of(sum.total);
        }
    };

    const PriceKey = struct { a: ENodeId, b: ENodeId, age: u32, kind: u8, slot: u32, forward: bool };
    const DistanceKey = struct { from: ENodeId, to: *const Term };

    /// A `distance` worked out under `bound`. An exact price whose route
    /// rests on nothing younger than `since` holds under every bound from
    /// `since` up to `bound`: fewer edges price no route lower, and that
    /// one is still there. A bound from below holds under every lower
    /// bound.
    const Distance = struct {
        price: Price,
        since: u32,
        bound: u32,

        fn under(d: Distance, bound: u32, limit: usize) ?Price {
            if (bound > d.bound) return null;
            if (d.price.exact and bound < d.since) return null;
            return d.price.under(limit);
        }
    };

    /// The price of the routes crossing an edge writes before its own
    /// line: a congruence's differing arguments, a conditional rule's
    /// premises, an image's premise, a splice's expanded members, a
    /// regroup's member as `via`. Each is the cheapest route between the
    /// terms the edge's nodes hold, the way the edge is crossed, over
    /// edges older than what it rests on, so the prices below are of
    /// older edges and the recursion ends.
    fn childPrice(self: *ExplainCtx, re: RouteEdge, limit: usize) error{OutOfMemory}!Price {
        const just = re.just;
        const ends = justEndpoints(just);
        const key = PriceKey{
            .a = ends.a,
            .b = ends.b,
            .age = re.age,
            .kind = @backingInt(just),
            .slot = if (just == .rule) just.rule.rule_slot else 0,
            .forward = re.forward,
        };
        if (self.child_prices.get(key)) |memo| if (memo.under(limit)) |price| return price;
        var sum = Sum{ .limit = limit };
        switch (just) {
            // Written later, once, where the chain's term is aligned.
            .pool_equation, .congruence => {},
            .rule => |r| for (r.premises, self.rules[r.rule_slot].premises) |premise, stated| {
                if (sum.done()) break;
                sum.add(switch (premise) {
                    .equation => |eq| try self.distance(
                        try self.premiseSide(stated.template.app.args[0], eq.lhs_node, r.subst, r.fired_at),
                        try self.premiseSide(stated.template.app.args[1], eq.rhs_node, r.subst, r.fired_at),
                        r.fired_at,
                        sum.room(),
                    ),
                    .fact => |fact| try self.distance(
                        try self.ownTerm(fact.fact_node),
                        try self.premiseSide(stated.template, fact.premise_node, r.subst, r.fired_at),
                        r.fired_at,
                        sum.room(),
                    ),
                });
            },
            .image => |img| sum.add(if (re.forward)
                try self.nodeDistance(img.left, img.right, img.fired_at, sum.room())
            else
                try self.nodeDistance(img.right, img.left, img.fired_at, sum.room())),
            .splice => |sp| if (re.forward) try self.expansionsPrice(&sum, sp.from, sp.members, sp.expansion, re.age),
            .regroup => |rg| {
                const member = (try self.ownTerm(rg.from)).children[rg.member].?;
                sum.add(try self.distance(member, try self.ownTerm(rg.via), re.age, sum.room()));
            },
        }
        const price = sum.price();
        try self.child_prices.put(self.allocator(), key, price);
        return price;
    }

    /// The price of writing the members of bag `node` that a splice
    /// expanded (`snapshot` and `entries`, as recorded) as the sums they
    /// expanded through, and so on down. A recorded member pairs with a
    /// class the node was built over that was one with it then.
    fn expansionsPrice(
        self: *ExplainCtx,
        sum: *Sum,
        node: ENodeId,
        snapshot: []const EClassId,
        entries: []const ?*const SpliceExpansion,
        bound: u32,
    ) error{OutOfMemory}!void {
        const born = try self.history.bagMembers(node);
        const own = try self.ownTerm(node);
        const alloc = self.allocator();
        const used = try alloc.alloc(bool, born.len);
        defer alloc.free(used);
        @memset(used, false);
        const class_node = self.eg.class_node.items;
        for (snapshot, entries) |class, maybe_exp| {
            if (sum.done()) return;
            const idx = for (born, used, 0..) |member, *taken, i| {
                if (taken.* or !self.history.joined(class_node[member], class_node[class], bound)) continue;
                taken.* = true;
                break i;
            } else return sum.add(Price.none);
            const exp = maybe_exp orelse continue;
            const member = own.children[idx].?;
            const expanded = try self.ownTerm(exp.node);
            sum.add(try self.distance(member, expanded, bound, sum.room()));
            try self.expansionsPrice(sum, exp.node, exp.members, exp.entries, bound);
        }
    }

    /// A premise side as `explainPremises` renders it, near enough to
    /// price: a variable is its binding, anything else the instance
    /// recorded when the rule fired.
    fn premiseSide(
        self: *ExplainCtx,
        template: TemplateExpr,
        node: ENodeId,
        subst: []const ?Child,
        bound: u32,
    ) error{OutOfMemory}!*const Term {
        switch (template) {
            .binder => |b| if (subst[b]) |binding| switch (binding) {
                .class => |class| {
                    const found = try self.history.termOfClass(self.eg.class_node.items[class], no_mask, bound, bound);
                    if (found) |smallest| return smallest.term;
                },
                .bound => {},
            },
            .app => {},
        }
        return try self.ownTerm(node);
    }

    /// `distance` between two nodes' own terms.
    fn nodeDistance(self: *ExplainCtx, from: ENodeId, to: ENodeId, bound: u32, limit: usize) error{OutOfMemory}!Price {
        return try self.distance(try self.ownTerm(from), try self.ownTerm(to), bound, limit);
    }

    /// What a search may spend on pricing an edge out of a node it
    /// reached at `at`: enough to tell whether crossing it costs no
    /// more than `next`, the next price the search has queued. Priced
    /// past that, the edge would only be put back behind it; its child
    /// searches resume where they stopped (`Search`), so pricing it
    /// again covers only the new ground.
    fn childLimit(at: usize, base: usize, next: usize) usize {
        return next -| (at +| base);
    }

    /// A search backwards from the nodes built as one term, over every
    /// edge at its `baseCost` alone: what crossing an edge writes first
    /// only adds to that, and a bound only takes edges away, so the price
    /// it finds from a node is a floor under every `distance` from it to
    /// the term (`toGoal`).
    const Back = struct {
        dist: std.AutoHashMapUnmanaged(ENodeId, usize) = .{},
        done: std.AutoHashMapUnmanaged(ENodeId, void) = .{},
        queue: std.PriorityQueue(WeightedItem, void, WeightedItem.order),
    };

    /// The backward search to `goal`, taken on until every node at most
    /// `radius` from it is settled.
    fn backTo(self: *ExplainCtx, goal: *const Term, radius: usize) error{OutOfMemory}!*Back {
        const alloc = self.allocator();
        const gop = try self.backs.getOrPut(alloc, goal);
        if (!gop.found_existing) {
            const back = try alloc.create(Back);
            back.* = .{ .queue = .initContext({}) };
            const class = self.eg.find(self.eg.nodes.items[goal.node].class);
            const hash = try self.termHash(goal);
            for ((try self.classNodes(class)).items) |node| {
                const own = try self.ownTerm(node);
                if (node != goal.node and (try self.termHash(own) != hash or !termEql(self.eg, own, goal))) continue;
                try back.dist.put(alloc, node, 0);
                try back.queue.push(alloc, .{ .cost = 0, .seq = 0, .node = node });
            }
            gop.value_ptr.* = back;
        }
        const back = gop.value_ptr.*;
        const adj = try self.routeAdj();
        while (back.queue.peek()) |top| {
            if (top.cost > radius) break;
            const item = back.queue.pop().?;
            if (item.cost > back.dist.get(item.node).?) continue;
            if ((try back.done.getOrPut(alloc, item.node)).found_existing) continue;
            // Every edge into the node: the route edges are listed both
            // ways, so crossing one into it is its own entry turned round.
            for (adj[item.node].items) |re| {
                var into = re;
                into.forward = !re.forward;
                try relaxBack(back, alloc, re.to, item.cost +| try self.baseCost(into));
            }
            for (try self.regroupsInto(item.node)) |re| {
                try relaxBack(back, alloc, re.just.regroup.from, item.cost +| try self.baseCost(re));
            }
        }
        return back;
    }

    fn relaxBack(back: *Back, alloc: std.mem.Allocator, node: ENodeId, cost: usize) error{OutOfMemory}!void {
        const known = try back.dist.getOrPut(alloc, node);
        if (known.found_existing and known.value_ptr.* <= cost) return;
        known.value_ptr.* = cost;
        try back.queue.push(alloc, .{ .cost = cost, .seq = 0, .node = node });
    }

    /// A floor under the price from `node` to the goal of `back`, as far
    /// as `back` has gone: exact for a settled node, else what everything
    /// unsettled is known to cost at least. It never falls as `back` goes
    /// further, and no edge lowers it by more than the edge costs.
    fn toGoal(back: *const Back, node: ENodeId) usize {
        if (back.done.contains(node)) return back.dist.get(node).?;
        return if (back.queue.peek()) |top| top.cost else std.math.maxInt(usize);
    }

    fn classNodes(self: *ExplainCtx, class: EClassId) error{OutOfMemory}!*std.ArrayListUnmanaged(ENodeId) {
        const alloc = self.allocator();
        if (self.class_nodes == null) {
            var lists: std.AutoHashMapUnmanaged(EClassId, std.ArrayListUnmanaged(ENodeId)) = .{};
            for (self.eg.nodes.items, 0..) |stored, idx| {
                const gop = try lists.getOrPut(alloc, self.eg.find(stored.class));
                if (!gop.found_existing) gop.value_ptr.* = .empty;
                try gop.value_ptr.append(alloc, @intCast(idx));
            }
            self.class_nodes = lists;
        }
        return self.class_nodes.?.getPtr(class).?;
    }

    /// The regroup edges to `node`. Every bag is asked for its own once:
    /// a regroup's two bags are one term up to the head's laws, but the
    /// graph need not have joined their classes.
    fn regroupsInto(self: *ExplainCtx, node: ENodeId) error{OutOfMemory}![]const RouteEdge {
        if (self.opts.repeats_absorbed.len == 0) return &.{};
        if (self.regroups_into == null) {
            const alloc = self.allocator();
            var into: std.AutoHashMapUnmanaged(ENodeId, std.ArrayListUnmanaged(RouteEdge)) = .{};
            for (0..self.eg.nodes.items.len) |from| for (try self.regroupEdges(@intCast(from))) |re| {
                const gop = try into.getOrPut(alloc, re.to);
                if (!gop.found_existing) gop.value_ptr.* = .empty;
                try gop.value_ptr.append(alloc, re);
            };
            self.regroups_into = into;
        }
        return if (self.regroups_into.?.get(node)) |list| list.items else &.{};
    }

    /// A hash of a term that agrees with `termEql`.
    fn termHash(self: *ExplainCtx, term: *const Term) error{OutOfMemory}!u64 {
        if (self.term_hashes.get(term)) |known| return known;
        var h = std.hash.Wyhash.init(0);
        switch (self.eg.nodes.items[term.node].node) {
            .leaf => |leaf| std.hash.autoHash(&h, .{ @as(u8, 0), leaf }),
            .bag => |bag| {
                std.hash.autoHash(&h, .{ @as(u8, 1), bag.term_id });
                for (term.children) |child| std.hash.autoHash(&h, try self.termHash(child.?));
            },
            .app => |app| {
                std.hash.autoHash(&h, .{ @as(u8, 2), app.term_id });
                for (app.children, term.children) |slot, child| switch (slot) {
                    .bound => |leaf| std.hash.autoHash(&h, .{ @as(u8, 3), leaf }),
                    .class => std.hash.autoHash(&h, try self.termHash(child.?)),
                };
            },
        }
        const hash = h.final();
        try self.term_hashes.put(self.allocator(), term, hash);
        return hash;
    }

    const SearchKey = struct { from: ENodeId, to: *const Term, bound: u32 };

    /// A `distance` search, as far as it has gone.
    const Search = struct {
        /// Per node: the price of the cheapest route there, and the
        /// youngest edge it rests on.
        dist: std.AutoHashMapUnmanaged(ENodeId, Reached) = .{},
        done: std.AutoHashMapUnmanaged(ENodeId, void) = .{},
        queue: std.PriorityQueue(WeightedItem, void, WeightedItem.order),
        seq: usize = 0,
        /// The price once the goal is reached, or `Price.none` once
        /// nothing is left to reach.
        found: ?Price = null,
        /// The youngest edge the route to the goal rests on.
        since: u32 = 0,

        const Reached = struct { cost: usize, since: u32 };
    };

    /// The price of the cheapest route from term `from_term` to term
    /// `goal` over edges older than `bound` (as `weightedPath` finds it),
    /// ending at any node built as `goal`, worked out up to `limit`.
    /// `Price.none` when they were not one class then.
    fn distance(
        self: *ExplainCtx,
        from_term: *const Term,
        goal: *const Term,
        bound: u32,
        limit: usize,
    ) error{OutOfMemory}!Price {
        if (termEql(self.eg, from_term, goal)) return Price.of(0);
        const from = from_term.node;
        const to = goal.node;
        if (!self.history.joined(from, to, bound)) return Price.none;
        const key = DistanceKey{ .from = from, .to = goal };
        if (self.distances.get(key)) |memo| if (memo.under(bound, limit)) |price| return price;
        const floor = toGoal(try self.backTo(goal, limit), from);
        // Not even every edge at its own line's price leads there.
        if (floor == std.math.maxInt(usize)) return Price.none;
        if (floor > limit) return .{ .at_least = floor, .exact = false };
        const alloc = self.allocator();
        const gop = try self.searches.getOrPut(alloc, .{ .from = from, .to = goal, .bound = bound });
        if (!gop.found_existing) {
            const search = try alloc.create(Search);
            search.* = .{ .queue = .initContext({}) };
            try search.dist.put(alloc, from, .{ .cost = 0, .since = 0 });
            try search.queue.push(alloc, .{ .cost = floor, .seq = 0, .node = from });
            gop.value_ptr.* = search;
        }
        const search = gop.value_ptr.*;
        const price = try self.searchOn(search, goal, bound, limit);
        try self.distances.put(alloc, key, .{ .price = price, .since = search.since, .bound = bound });
        return price;
    }

    /// Take `search` on until it reaches `goal` or everything left
    /// costs more than `limit`. Items are queued by the price at them
    /// (`at`) plus `toGoal` from where they lead (A*): a floor under any
    /// route through them, so the first goal node to come up is reached
    /// at its price, and nodes that cannot be on a route within `limit`
    /// never come up. The backward search may have gone further since an
    /// item was queued; its floor then only rose, so the item is queued
    /// again at the new one when it comes up. A search never resumes
    /// itself: what it prices runs under bounds older than its own.
    fn searchOn(self: *ExplainCtx, search: *Search, goal: *const Term, bound: u32, limit: usize) error{OutOfMemory}!Price {
        if (search.found) |price| return price;
        const adj = try self.routeAdj();
        const alloc = self.allocator();
        const queue = &search.queue;
        const back = try self.backTo(goal, limit);
        while (queue.peek()) |top| {
            // Only what cannot lead to the goal is left.
            if (top.cost == std.math.maxInt(usize)) break;
            if (top.cost > limit) return .{ .at_least = top.cost, .exact = false };
            var item = queue.pop().?;
            const ahead = toGoal(back, if (item.edge) |re| re.to else item.node);
            const key = item.at +| (if (item.edge) |re| try self.baseCost(re) +| item.known else 0) +| ahead;
            if (key > item.cost) {
                item.cost = key;
                try queue.push(alloc, item);
                continue;
            }
            if (item.edge) |re| {
                if (search.done.contains(re.to)) continue;
                const base = try self.baseCost(re);
                const next = if (queue.peek()) |after| @min(after.cost, limit) else limit;
                const child = try self.childPrice(re, childLimit(item.at +| ahead, base, next));
                if (child.isNone()) continue;
                const cost = item.at +| base +| child.at_least;
                if (!child.exact) {
                    try queue.push(alloc, .{ .cost = cost +| ahead, .seq = item.seq, .node = item.node, .edge = re, .at = item.at, .known = child.at_least });
                    continue;
                }
                const reached = try search.dist.getOrPut(alloc, re.to);
                if (reached.found_existing and cost >= reached.value_ptr.cost) continue;
                reached.value_ptr.* = .{ .cost = cost, .since = @max(search.dist.get(item.node).?.since, re.age + 1) };
                try queue.push(alloc, .{ .cost = cost +| ahead, .seq = item.seq, .node = re.to, .at = cost });
                continue;
            }
            const reached = search.dist.get(item.node).?;
            if (item.at > reached.cost) continue;
            if ((try search.done.getOrPut(alloc, item.node)).found_existing) continue;
            if (item.node == goal.node or termEql(self.eg, try self.ownTerm(item.node), goal)) {
                search.since = reached.since;
                search.found = Price.of(item.at);
                return search.found.?;
            }
            const regroups = try self.regroupEdges(item.node);
            for ([_][]const RouteEdge{ adj[item.node].items, regroups }) |list| for (list) |re| {
                if (re.age >= bound or search.done.contains(re.to)) continue;
                const lower = item.at +| try self.baseCost(re);
                if (search.dist.get(re.to)) |known| if (lower >= known.cost) continue;
                search.seq += 1;
                try queue.push(alloc, .{ .cost = lower +| toGoal(back, re.to), .seq = search.seq, .node = item.node, .edge = re, .at = item.at });
            };
        }
        search.found = Price.none;
        return Price.none;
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
        age: u32,
        forward: bool,
        /// The discovery number of the edge: of two routes of one price,
        /// the one through the edge discovered first is kept.
        seq: usize,
    };

    const WeightedItem = struct {
        cost: usize,
        /// Monotone discovery counter: deterministic tie-break, and
        /// equal-cost pops settle in discovery order.
        seq: usize,
        node: ENodeId,
        /// An edge out of `node` queued at its own line's price (`cost`
        /// is `at`, the price at `node`, plus `baseCost`): what crossing
        /// it writes first is priced only when it comes up, so only
        /// edges that may lie on a cheapest route are priced whole.
        edge: ?RouteEdge = null,
        at: usize = 0,
        /// For an `edge`: what crossing it writes first is known to cost
        /// at least this much.
        known: usize = 0,

        fn order(_: void, a: @This(), b: @This()) std.math.Order {
            if (a.cost != b.cost) return std.math.order(a.cost, b.cost);
            return std.math.order(a.seq, b.seq);
        }
    };

    /// The bags of the graph as `regroupEdges` reads them.
    const Regroups = struct {
        /// Per node: a bag's member classes as it was built, sorted;
        /// empty for other nodes.
        born: []const []const EClassId,
        /// Bag nodes by class.
        by_class: std.AutoHashMapUnmanaged(EClassId, std.ArrayListUnmanaged(ENodeId)) = .{},
        /// Bag nodes by `setKey` of their head and built member classes.
        by_set: std.AutoHashMapUnmanaged(u64, std.ArrayListUnmanaged(ENodeId)) = .{},
        /// Per class and head: the bags a member of that class may be
        /// written as (see `viasOf`).
        vias: std.AutoHashMapUnmanaged(ViaKey, []const ENodeId) = .{},
        /// Per node: its regroup edges, once asked for.
        edges: std.AutoHashMapUnmanaged(ENodeId, []const RouteEdge) = .{},
        /// The vias that regroup a member of a class into a built bag's
        /// set, by the set the rest of the bag leaves (see `regroupHits`).
        hits: std.HashMapUnmanaged(HitsKey, []const RegroupHit, HitsContext, std.hash_map.default_max_load_percentage) = .{},
    };

    const ViaKey = struct { class: EClassId, head: u32 };

    /// A member's class under a head, and the classes the rest of its
    /// bag holds (sorted, each once).
    const HitsKey = struct { head: u32, class: EClassId, rest: []const EClassId };

    const HitsContext = struct {
        pub fn hash(_: HitsContext, key: HitsKey) u64 {
            var h = std.hash.Wyhash.init(0);
            std.hash.autoHash(&h, .{ key.head, key.class });
            h.update(std.mem.sliceAsBytes(key.rest));
            return h.final();
        }
        pub fn eql(_: HitsContext, a: HitsKey, b: HitsKey) bool {
            return a.head == b.head and a.class == b.class and std.mem.eql(EClassId, a.rest, b.rest);
        }
    };

    /// A via whose classes and the rest's make up the set of `targets`.
    const RegroupHit = struct { via: ENodeId, targets: []const ENodeId };

    fn regroupIndex(self: *ExplainCtx) error{OutOfMemory}!*Regroups {
        if (self.regroups == null) {
            const alloc = self.allocator();
            const nodes = self.eg.nodes.items;
            const born = try alloc.alloc([]const EClassId, nodes.len);
            var index: Regroups = .{ .born = born };
            for (nodes, born, 0..) |stored, *slot, idx| {
                slot.* = &.{};
                if (stored.born != .bag) continue;
                const bag = stored.born.bag;
                const sorted = try alloc.dupe(EClassId, bag.members);
                std.mem.sort(EClassId, sorted, {}, std.sort.asc(EClassId));
                slot.* = sorted;
                const by_class = try index.by_class.getOrPut(alloc, self.eg.find(stored.class));
                if (!by_class.found_existing) by_class.value_ptr.* = .empty;
                try by_class.value_ptr.append(alloc, @intCast(idx));
                const by_set = try index.by_set.getOrPut(alloc, setKey(bag.term_id, sorted));
                if (!by_set.found_existing) by_set.value_ptr.* = .empty;
                try by_set.value_ptr.append(alloc, @intCast(idx));
            }
            self.regroups = index;
        }
        return &self.regroups.?;
    }

    /// A head and a sorted list of classes taken as a set (repeats count
    /// once): the sum of the classes' own hashes, so the key of a set one
    /// class away from a known one is worked out without listing it.
    fn setKey(head: u32, classes: []const EClassId) u64 {
        var key = std.hash.Wyhash.hash(1, std.mem.asBytes(&head));
        var prev: ?EClassId = null;
        for (classes) |c| {
            if (prev != null and prev.? == c) continue;
            key +%= classKey(c);
            prev = c;
        }
        return key;
    }

    fn classKey(class: EClassId) u64 {
        return std.hash.Wyhash.hash(0, std.mem.asBytes(&class));
    }

    /// Whether two sorted lists of classes hold the same classes,
    /// repeats aside.
    fn sameClassSet(a: []const EClassId, b: []const EClassId) bool {
        var i: usize = 0;
        var j: usize = 0;
        while (i < a.len or j < b.len) {
            if (i == a.len or j == b.len) return false;
            if (a[i] != b[j]) return false;
            const v = a[i];
            while (i < a.len and a[i] == v) i += 1;
            while (j < b.len and b[j] == v) j += 1;
        }
        return true;
    }

    /// `classes` with one `drop` taken out and `add` merged in, sorted,
    /// into `out` (of length `classes.len - 1 + add.len`).
    fn regroupedClasses(out: []EClassId, classes: []const EClassId, drop: EClassId, add: []const EClassId) void {
        var i: usize = 0;
        var j: usize = 0;
        var dropped = false;
        for (out) |*slot| {
            if (!dropped and i < classes.len and classes[i] == drop) {
                dropped = true;
                i += 1;
            }
            if (j == add.len or (i < classes.len and classes[i] <= add[j])) {
                slot.* = classes[i];
                i += 1;
            } else {
                slot.* = add[j];
                j += 1;
            }
        }
    }

    /// The bags of `class` under `head` that a member of `class` may be
    /// written as. A bag holding `class` itself is left out: written as
    /// it, the member only grows the sum.
    fn viasOf(self: *ExplainCtx, class: EClassId, head: u32) error{OutOfMemory}![]const ENodeId {
        const index = try self.regroupIndex();
        const key: ViaKey = .{ .class = class, .head = head };
        if (index.vias.get(key)) |known| return known;
        const alloc = self.allocator();
        var vias: std.ArrayListUnmanaged(ENodeId) = .empty;
        if (index.by_class.get(class)) |bags| for (bags.items) |via| {
            if (self.eg.nodes.items[via].born.bag.term_id != head) continue;
            const holds_class = for (index.born[via]) |member| {
                if (self.eg.find(member) == class) break true;
            } else false;
            if (!holds_class) try vias.append(alloc, via);
        };
        try index.vias.put(alloc, key, vias.items);
        return vias.items;
    }

    /// The vias of `class` under `head` (in `viasOf` order) that, merged
    /// with the classes `rest` of the rest of a bag, give the set of some
    /// built bags, with those bags. It depends on the rest's classes
    /// only, so bags that differ in repeats or in the member share it.
    fn regroupHits(self: *ExplainCtx, head: u32, class: EClassId, rest: []const EClassId) error{OutOfMemory}![]const RegroupHit {
        const index = try self.regroupIndex();
        if (index.hits.get(.{ .head = head, .class = class, .rest = rest })) |known| return known;
        const alloc = self.allocator();
        const rest_key = setKey(head, rest);
        var hits: std.ArrayListUnmanaged(RegroupHit) = .empty;
        for (try self.viasOf(class, head)) |via| {
            var key = rest_key;
            var prev: ?EClassId = null;
            for (index.born[via]) |c| {
                if (prev != null and prev.? == c) continue;
                prev = c;
                if (std.sort.binarySearch(EClassId, rest, c, orderClass) == null) key +%= classKey(c);
            }
            const targets = index.by_set.get(key) orelse continue;
            try hits.append(alloc, .{ .via = via, .targets = targets.items });
        }
        try index.hits.put(alloc, .{ .head = head, .class = class, .rest = try alloc.dupe(EClassId, rest) }, hits.items);
        return hits.items;
    }

    fn orderClass(a: EClassId, b: EClassId) std.math.Order {
        return std.math.order(a, b);
    }

    /// The regroup edges out of bag `node`: one of its members written as
    /// a same-head bag of that member's class (`via`) leaves flat members
    /// of the classes another bag `to` was built over, with repeats the
    /// checker drops (`ExplainOptions.repeats_absorbed`). The two sides
    /// are then one term up to the head's laws, so crossing the edge
    /// explains the member as `via` and writes one rearrangement
    /// (`processRegroup`): it rests on the member's join with `via`, and
    /// is usable from just after it, once the three nodes are built. The graph
    /// records no such edge: a splice expands a member through one sum
    /// of its class only (`bag_node_index`), so a sum reached by
    /// expanding through any other is joined, if at all, by a detour.
    /// A regroup to the same multiset is not offered: its price leaves
    /// out explaining the member as `via`, and routes through such
    /// edges came out longer.
    fn regroupEdges(self: *ExplainCtx, node: ENodeId) error{OutOfMemory}![]const RouteEdge {
        const stored = self.eg.nodes.items[node];
        if (stored.born != .bag or
            std.mem.indexOfScalar(u32, self.opts.repeats_absorbed, stored.born.bag.term_id) == null) return &.{};
        const index = try self.regroupIndex();
        if (index.edges.get(node)) |known| return known;
        const alloc = self.allocator();
        // One edge per target, the earliest usable.
        var best: std.AutoArrayHashMapUnmanaged(ENodeId, RouteEdge) = .{};
        const head = stored.born.bag.term_id;
        const sorted = index.born[node];
        const born = try self.history.bagMembers(node);
        const class_node = self.eg.class_node.items;
        const nodes = self.eg.nodes.items;
        var flat: std.ArrayListUnmanaged(EClassId) = .empty;
        var rest: std.ArrayListUnmanaged(EClassId) = .empty;
        for (born, 0..) |member, i| {
            // A repeated member gives the same edges again.
            if (std.mem.indexOfScalar(EClassId, born[0..i], member) != null) continue;
            // The classes left once one copy of the member is taken out.
            const single = std.mem.count(EClassId, sorted, &.{member}) == 1;
            rest.clearRetainingCapacity();
            for (sorted) |c| {
                if (single and c == member) continue;
                if (rest.items.len > 0 and rest.items[rest.items.len - 1] == c) continue;
                try rest.append(alloc, c);
            }
            for (try self.regroupHits(head, self.eg.find(member), rest.items)) |hit| {
                const via = hit.via;
                if (via == node) continue;
                const via_born = index.born[via];
                try flat.resize(alloc, sorted.len - 1 + via_born.len);
                regroupedClasses(flat.items, sorted, member, via_born);
                // Usable only after the join it rests on, never while
                // explaining that join, and once its nodes are built.
                const rests = @max(
                    (self.history.joinAge(via, class_node[member]) orelse 0) + 1,
                    nodes[node].built,
                    nodes[via].built,
                );
                for (hit.targets) |to| {
                    if (to == node) continue;
                    const age = @max(rests, nodes[to].built);
                    if (best.get(to)) |known| if (known.age <= age) continue;
                    if (nodes[to].born.bag.term_id != head) continue;
                    const to_born = index.born[to];
                    if (!sameClassSet(flat.items, to_born)) continue;
                    if (std.mem.eql(EClassId, flat.items, to_born)) continue;
                    const gop = try best.getOrPut(alloc, to);
                    gop.value_ptr.* = .{
                        .just = .{ .regroup = .{
                            .from = node,
                            .to = to,
                            .member = @intCast(i),
                            .via = via,
                        } },
                        .age = age,
                        .forward = true,
                        .to = to,
                    };
                }
            }
        }
        const edges = best.values();
        try index.edges.put(alloc, node, edges);
        return edges;
    }

    /// Cheapest route between two same-class nodes over forest +
    /// alternate edges, each priced at its own line (`baseCost`) plus
    /// what crossing it writes first (`childPrice`) (Dijkstra; an edge is
    /// priced whole only when it comes up; of two routes of one price the
    /// one through the edge discovered first is kept, so the route does
    /// not depend on how far edges were priced). Null when unreachable.
    fn weightedPath(
        self: *ExplainCtx,
        n1: ENodeId,
        n2: ENodeId,
        left: []const ENodeId,
        closed: *const Closed,
    ) error{OutOfMemory}!?[]const Traversed {
        const adj = try self.routeAdj();
        const alloc = self.allocator();
        if (self.dijkstra == null) {
            self.dijkstra = .{
                .dist = try alloc.alloc(usize, adj.len),
                .prev = try alloc.alloc(?WeightedPrev, adj.len),
                .done = try alloc.alloc(bool, adj.len),
            };
            @memset(self.dijkstra.?.dist, std.math.maxInt(usize));
            @memset(self.dijkstra.?.prev, null);
            @memset(self.dijkstra.?.done, false);
        }
        const scratch = &self.dijkstra.?;
        const dist = scratch.dist;
        const prev = scratch.prev;
        const done = scratch.done;
        for (scratch.touched.items) |node| {
            dist[node] = std.math.maxInt(usize);
            prev[node] = null;
            done[node] = false;
        }
        scratch.touched.clearRetainingCapacity();
        for (left) |node| {
            dist[node] = 0;
            try scratch.touched.append(alloc, node);
        }
        var queue = std.PriorityQueue(WeightedItem, void, WeightedItem.order)
            .initContext({});
        defer queue.deinit(alloc);
        dist[n1] = 0;
        try scratch.touched.append(alloc, n1);
        var seq: usize = 0;
        try queue.push(alloc, .{ .cost = 0, .seq = seq, .node = n1 });
        while (queue.pop()) |item| {
            if (item.edge) |re| {
                if (done[re.to]) continue;
                const base = try self.baseCost(re);
                const next = if (queue.peek()) |after| after.cost else std.math.maxInt(usize);
                const child = try self.childPrice(re, childLimit(item.at, base, next));
                if (child.isNone()) continue;
                const cost = item.at +| base +| child.at_least;
                if (!child.exact) {
                    try queue.push(alloc, .{ .cost = cost, .seq = item.seq, .node = item.node, .edge = re, .at = item.at, .known = child.at_least });
                    continue;
                }
                if (cost > dist[re.to]) continue;
                if (cost == dist[re.to]) {
                    const held = prev[re.to] orelse continue;
                    if (held.seq <= item.seq) continue;
                }
                if (dist[re.to] == std.math.maxInt(usize)) try scratch.touched.append(alloc, re.to);
                dist[re.to] = cost;
                prev[re.to] = .{
                    .from = item.node,
                    .just = re.just,
                    .age = re.age,
                    .forward = re.forward,
                    .seq = item.seq,
                };
                try queue.push(alloc, .{ .cost = cost, .seq = item.seq, .node = re.to });
                continue;
            }
            if (item.cost > dist[item.node] or done[item.node]) continue;
            done[item.node] = true;
            if (item.node == n2) break;
            const regroups = try self.regroupEdges(item.node);
            for ([_][]const RouteEdge{ adj[item.node].items, regroups }) |list| for (list) |re| {
                if (re.age >= self.bound or closed.has(re.just, re.age) or done[re.to]) continue;
                const lower = item.cost +| try self.baseCost(re);
                if (lower >= dist[re.to]) continue;
                seq += 1;
                try queue.push(alloc, .{ .cost = lower, .seq = seq, .node = item.node, .edge = re, .at = item.cost });
            };
        }
        if (n1 != n2 and prev[n2] == null) return null;
        var route: std.ArrayListUnmanaged(Traversed) = .empty;
        var cursor = n2;
        while (cursor != n1) {
            const link = prev[cursor].?;
            try route.append(alloc, .{
                .just = link.just,
                .age = link.age,
                .forward = link.forward,
            });
            cursor = link.from;
        }
        std.mem.reverse(Traversed, route.items);
        return route.items;
    }

    /// Same top node: recursively align differing child representatives.
    /// Emits nothing when it fails.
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
        const mark = self.steps.items.len;
        var done = false;
        defer if (!done) {
            self.steps.shrinkRetainingCapacity(mark);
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
                const before = self.steps.items.len;
                const same = if (self.partials.contains(tc.?))
                    try self.explainTerms(from_child, tc.?, pos) and
                        self.steps.items.len == before
                else
                    termEql(self.eg, from_child, tc.?);
                if (!same) {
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
            if (!termAvoids(self.eg, child, &.{atom})) return restriction;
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
        if (!termAvoids(self.eg, step.before, self.lift_avoid.items) or
            !termAvoids(self.eg, step.after, self.lift_avoid.items))
        {
            for (self.lift_avoid.items, self.lift_avoid_origin.items) |atom, origin| {
                if (!termAvoids(self.eg, step.before, &.{atom}) or
                    !termAvoids(self.eg, step.after, &.{atom}))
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
                if (!try self.standsFor(current, u)) return null;
                // Congruent nodes share canonical shape (same head, same
                // child classes, same bound atoms), so re-anchoring is
                // free: the term tree is unchanged.
                const reanchored = try self.allocator().create(Term);
                reanchored.* = .{ .node = v, .children = current.children };
                return reanchored;
            },
            .rule => |rule_just| {
                // A rule is only ever walked from its matched side to
                // the side it wrote (see `walk`).
                std.debug.assert(edge.forward);
                const rule = self.rules[rule_just.rule_slot];
                const pattern_in = rule.match_side;
                const pattern_out = rule.target_side;
                const needs_symm = rule.reversed;
                const crossing = self.crossing.?;
                const before_node = rule_just.from_node;
                const after_node = rule_just.to_node;

                const binder_masks = try self.binderMasks(
                    rule,
                    rule_just.subst,
                );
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
                    if (try self.explainTerms(current, target, pos)) {
                        try self.concretize(target);
                        entered = target;
                    }
                }
                const seed = if (entered.node == before_node or
                    pattern_in == .binder) entered else null;
                const lift_masks = if (crossing.landing != null)
                    null
                else
                    try self.liftableMasks(
                        rule,
                        pattern_in,
                        pattern_out,
                        rule_just.subst,
                        binder_masks,
                    );
                var masks = binder_masks;
                const rendered = for ([_]?[]const Mask{ lift_masks, binder_masks }) |choice| {
                    masks = choice orelse continue;
                    if (try self.renderRuleEndpoints(
                        rule,
                        pattern_in,
                        pattern_out,
                        before_node,
                        after_node,
                        rule_just.subst,
                        masks,
                        seed,
                        rule_just.extension.len != 0,
                    )) |rendered| break rendered;
                } else return null;
                // The bindings read the classes as the endpoints did.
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
                // The terms chosen may be younger than the edge.
                self.bound = crossing.needed;
                if (!try self.explainTerms(entered, rendered.lhs, pos)) return null;
                const lhs = rendered.lhs;
                const rhs = rendered.rhs;
                const bag_info = rendered.bag_info;
                // A conditional rule's premises are explained under the
                // step's own bindings, so the premise lines state the
                // same instance the rule line cites.
                const premises = (try self.explainPremises(
                    rule,
                    rule_just.premises,
                    try self.premiseBound(rule_just.fired_at, bindings),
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
                const before = (try refreshTerm(
                    self.eg,
                    if (edge.forward) eq.lhs else eq.rhs,
                )) orelse return null;
                const after = (try refreshTerm(
                    self.eg,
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
            .regroup => |rg| {
                std.debug.assert(edge.forward);
                return try self.processRegroup(current, rg, pos);
            },
            .image => |img| {
                // The image nodes as they were built stand over the two
                // joined terms. The step is the proof that the images
                // are related, from what was known when the join was
                // made: never from the join itself, nor from the
                // congruence it gave the images afterwards.
                const from = try self.ownTerm(
                    if (edge.forward) img.left else img.right,
                );
                const to = try self.ownTerm(
                    if (edge.forward) img.right else img.left,
                );
                const before = from.children[0] orelse return null;
                const after = to.children[0] orelse return null;
                if (!try self.explainTerms(current, before, pos)) {
                    return null;
                }
                const steps = (try self.explainPremise(img.fired_at, from, to)) orelse {
                    return null;
                };
                const premises = try self.allocator().alloc(Step.PremiseProof, 1);
                premises[0] = .{
                    .kind = .equation,
                    .pool_index = 0,
                    .from = from,
                    .to = to,
                    .steps = steps,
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

    /// Sub-explanations for a fired conditional rule's premises, one per
    /// hypothesis. Each uses only what is older than the firing
    /// (`fired_at`): the premise held BEFORE the rule fired. Null when any
    /// premise has no such explanation.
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
                    from = (try refreshTerm(self.eg, fact.term)) orelse {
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
            const steps = (try self.explainPremise(fired_at, from, to)) orelse {
                return null;
            };
            out[idx] = .{
                .kind = premise.kind,
                .pool_index = pool_index,
                .from = from,
                .to = to,
                .steps = steps,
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

    /// A regroup edge (see `regroupEdges`): the member at `member` is
    /// explained as `via`'s own term, then one `.ac_flatten` step lays
    /// the flat leaves out as `to`'s members, each by the class it was
    /// built over. A leaf no member of `to` takes must be the very term
    /// of one that is taken (a dropped repeat).
    fn processRegroup(
        self: *ExplainCtx,
        current: *const Term,
        rg: RegroupJust,
        pos: []const u32,
    ) error{OutOfMemory}!?*const Term {
        if (!try self.standsFor(current, rg.from)) return null;
        const via_term = try self.ownTerm(rg.via);
        const child = current.children[rg.member] orelse return null;
        if (!termEql(self.eg, child, via_term)) {
            const child_pos = try self.pushPos(pos, rg.member);
            if (!try self.explainTerms(child, via_term, child_pos)) return null;
        }
        const kids = try self.allocator().dupe(?*const Term, current.children);
        kids[rg.member] = via_term;
        const nested = try self.allocator().create(Term);
        nested.* = .{ .node = rg.from, .children = kids };
        var leaves: std.ArrayListUnmanaged(*const Term) = .empty;
        var classes: std.ArrayListUnmanaged(EClassId) = .empty;
        const from_born = try self.history.bagMembers(rg.from);
        for (current.children, 0..) |maybe, j| {
            if (j == rg.member) continue;
            try leaves.append(self.allocator(), maybe orelse return null);
            try classes.append(self.allocator(), from_born[j]);
        }
        const via_born = try self.history.bagMembers(rg.via);
        for (via_term.children, via_born) |maybe, class| {
            try leaves.append(self.allocator(), maybe orelse return null);
            try classes.append(self.allocator(), class);
        }
        const used = try self.allocator().alloc(bool, leaves.items.len);
        @memset(used, false);
        const to_born = try self.history.bagMembers(rg.to);
        const children = try self.allocator().alloc(?*const Term, to_born.len);
        for (to_born, children) |class, *slot| {
            var pick: ?usize = null;
            for (classes.items, 0..) |leaf_class, k| {
                if (leaf_class != class) continue;
                if (!used[k]) {
                    pick = k;
                    break;
                }
                if (pick == null) pick = k;
            }
            const k = pick orelse return null;
            used[k] = true;
            slot.* = leaves.items[k];
        }
        // A leaf no member took must repeat one that a member did take.
        for (leaves.items, used) |leaf, taken| {
            if (taken) continue;
            const twin = for (leaves.items, used) |other, other_taken| {
                if (other_taken and termEql(self.eg, leaf, other)) break true;
            } else false;
            if (!twin) return null;
        }
        const flat = try self.allocator().create(Term);
        flat.* = .{ .node = rg.to, .children = children };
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
        if (!try self.standsFor(current, anchor_node)) return null;
        const anchor_bag = try self.bagOf(current.node);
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
                const child = current.children[idx].?;
                const exp = sp.expansion[map[idx]] orelse {
                    children[idx] = child;
                    try leaves.append(self.allocator(), child);
                    try leaf_roots.append(
                        self.allocator(),
                        member,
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
            nested.* = .{ .node = current.node, .children = children };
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
        const claimed = try self.allocator().alloc(bool, current.children.len);
        @memset(claimed, false);
        const from_members = (try self.bagOf(sp.from)).members;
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
                (try self.regroupExpansion(exp, current, claimed)) orelse {
                    return null;
                }
            else
                (self.claimFlatLeaf(
                    member,
                    current,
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
            .before = current,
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
            out[idx] = for (snapshot, 0..) |snap, j| {
                if (used[j]) continue;
                if (self.knownOne(member, snap)) break j;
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
        const members = (try self.bagOf(exp.node)).members;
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
                (try self.classTerm(member, 0)) orelse return null;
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
        const members = (try self.bagOf(exp.node)).members;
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
                    member,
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
        const flat_members = (try self.bagOf(flat_node)).members;
        if (flat_members.len != leaves.len) return null;
        const children = try self.allocator().alloc(
            ?*const Term,
            flat_members.len,
        );
        @memset(children, null);
        for (leaves, leaf_roots) |leaf, root| {
            const slot = for (flat_members, 0..) |member, idx| {
                if (children[idx] != null) continue;
                if (self.knownOne(member, root)) break idx;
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
        const members = (try self.bagOf(exp.node)).members;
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
                    member,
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
        const members = (self.bagOf(flat.node) catch return null).members;
        for (members, 0..) |member, idx| {
            if (claimed[idx]) continue;
            if (!self.knownOne(member, root)) continue;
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
    /// this way unconditionally lengthens the Cardano substitution
    /// (`ring_tests`).
    fn bareBinderSide(
        self: *ExplainCtx,
        head: u32,
        binder: usize,
        subst: []const ?Child,
        binder_masks: []const u32,
    ) error{OutOfMemory}!?RenderedBag {
        const term = (try self.binderTerm(
            binder,
            subst,
            binder_masks,
        )) orelse return null;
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

    /// A bare-binder side of an extension-free firing that cannot be laid
    /// over its recorded bag at all, rendered as the binding's term
    /// (`bareBinderSide`). The recorded node is the creating node of the
    /// class the matched node was built over, and that class may have
    /// been born as a bag none of whose members is in the binder's class
    /// (`★ p · 1 ~ ★ p` recorded at `1 + p · ★ p`, the sum that created
    /// the class `★ p · 1` was built over, before that class joined
    /// `★ p`). Null for any other side.
    fn unanchoredBareSide(
        self: *ExplainCtx,
        node_id: ENodeId,
        pattern: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
        has_extension: bool,
    ) error{OutOfMemory}!?RenderedBag {
        if (has_extension) return null;
        return switch (pattern) {
            .binder => |b| try self.bareBinderSide(
                self.eg.nodes.items[node_id].node.bag.term_id,
                b,
                subst,
                binder_masks,
            ),
            .app => null,
        };
    }

    /// The extension a rendered rule endpoint states: what a bag side
    /// leaves unmatched; nothing for any other side.
    fn extensionOf(
        self: *ExplainCtx,
        term: *const Term,
        matched: []const u32,
    ) ![]EClassId {
        if (self.eg.nodes.items[term.node].node != .bag) return &.{};
        return try self.leftoverRoots(term, matched);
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
    /// live there; tree endpoints so the chain stays on the nodes of its
    /// route — see `renderEndpointAt`). Rendering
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
        // a binding by its class's smallest term would have the chain
        // rewrite its own subterm to that first. The in-hand subterm
        // denotes the same class, so the rule may be applied to it as it
        // stands.
        //
        // Where the binder sits inside the matched side, its seed is the
        // chain's own subterm and costs nothing: the step's left side is
        // then the term in hand. A written side that is the bare binder
        // is different: the step's result is the seed itself, and the
        // chain goes on from the node the firing wrote. The seed must be
        // known to be that node, or the step cannot connect.
        if (self.crossing.?.landing) |term| {
            try self.seedOverridesFromTerm(
                pattern_out,
                term,
                subst,
                binder_masks,
                overrides,
            );
        }
        if (seed) |term| {
            try self.seedOverridesFromTerm(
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
                    )) orelse (try self.unanchoredBareSide(
                        before_node,
                        pattern_in,
                        subst,
                        binder_masks,
                        has_extension,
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
                    )) orelse (try self.unanchoredBareSide(
                        after_node,
                        pattern_out,
                        subst,
                        binder_masks,
                        has_extension,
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
                // that. An endpoint that is not a bag states none, so
                // the other must cover its bag whole. A bare-binder side
                // of an extension-free firing that disagrees renders as
                // the binding itself instead (see `bareBinderSide`), and
                // the invariant is checked again on the result; any
                // remaining disagreement is an unexplainable edge.
                var agree = std.mem.eql(
                    EClassId,
                    try self.extensionOf(lhs, matched_before),
                    try self.extensionOf(rhs, matched_after),
                );
                if (!agree and !has_extension) {
                    // The step's head: an endpoint that is no bag (the
                    // binding's creating node) has none of its own.
                    const head = self.eg.nodes.items[
                        if (before_is_bag) before_node else after_node
                    ].node.bag.term_id;
                    if (pattern_out == .binder) {
                        const side = (try self.bareBinderSide(
                            head,
                            pattern_out.binder,
                            subst,
                            binder_masks,
                        )) orelse return null;
                        rhs = side.term;
                        matched_after = side.matched;
                    } else if (pattern_in == .binder) {
                        const side = (try self.bareBinderSide(
                            head,
                            pattern_in.binder,
                            subst,
                            binder_masks,
                        )) orelse return null;
                        lhs = side.term;
                        matched_before = side.matched;
                    }
                    agree = std.mem.eql(
                        EClassId,
                        try self.extensionOf(lhs, matched_before),
                        try self.extensionOf(rhs, matched_after),
                    );
                }
                if (!agree) return null;
                // A bare-binder side may have left no bag to step in.
                const nodes = self.eg.nodes.items;
                if (nodes[lhs.node].node == .bag or nodes[rhs.node].node == .bag) {
                    bag_info = .{
                        .matched_before = matched_before,
                        .matched_after = matched_after,
                    };
                }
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
            masks[slot] = try self.history.internMask(atoms.items);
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
        if (self.eg.congr_restrictions.count() == 0) {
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
            for (self.history.maskAtoms(binder_masks[slot])) |atom| {
                if (maskContains(atoms.items, atom)) continue;
                try atoms.append(self.allocator(), atom);
            }
            std.mem.sort(LeafId, atoms.items, {}, std.sort.asc(LeafId));
            const mask_id = try self.history.internMask(atoms.items);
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
        const bag = try self.bagOf(bag_node);
        var flat: std.ArrayListUnmanaged(TemplateExpr) = .empty;
        try self.eg.flattenPattern(self.allocator(), bag.term_id, pattern, &flat);
        const children = try self.allocator().alloc(
            ?*const Term,
            bag.members.len,
        );
        @memset(children, null);
        var matched: std.ArrayListUnmanaged(u32) = .empty;
        for (flat.items, 0..) |pm, pm_idx| {
            if (!try self.claimBagMembers(
                bag,
                bag_node,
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
            child.* = (try self.classTerm(member, 0)) orelse return null;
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
        bag_node: ENodeId,
        children: []?*const Term,
        matched: *std.ArrayListUnmanaged(u32),
        pm: TemplateExpr,
        subst: []const ?Child,
        binder_masks: []const u32,
        reserve: usize,
        whole: bool,
    ) error{OutOfMemory}!bool {
        // A structured member is matched against the bag's own members:
        // the first that shows the pattern.
        const binder = switch (pm) {
            .binder => |b| b,
            .app => {
                for (bag.members, children, 0..) |member, *child, idx| {
                    if (child.* != null) continue;
                    child.* = (try self.renderPattern(
                        member,
                        pm,
                        subst,
                        binder_masks,
                    )) orelse continue;
                    try matched.append(self.allocator(), @intCast(idx));
                    return true;
                }
                return false;
            },
        };
        const class = switch (subst[binder] orelse return false) {
            .class => |class| class,
            .bound => |leaf| self.eg.leaf_classes.get(leaf) orelse return false,
        };
        // A binder bound to the enclosing bag's own class is ambiguous
        // between the bag's self member (a self-containing node after a
        // cancellation: `-q = 3uv² + vp + 0 + (-q)`) and a sub-bag that
        // denotes the class. When the firing carried no extension the
        // pattern covers the whole bag, so the sub-bag decompositions
        // come first and the self member is the fallback.
        const self_member_last = whole and
            self.eg.sameClass(class, self.eg.nodes.items[bag_node].class);
        if (self_member_last) {
            if (try self.claimResidualBinder(
                bag,
                children,
                matched,
                binder,
                binder_masks,
                reserve,
                class,
            )) return true;
        }
        for (bag.members, 0..) |member, idx| {
            if (children[idx] != null) continue;
            if (!self.knownOne(member, class)) continue;
            children[idx] = (try self.binderTerm(
                binder,
                subst,
                binder_masks,
            )) orelse return false;
            try matched.append(self.allocator(), @intCast(idx));
            return true;
        }
        if (self_member_last) return false;
        return try self.claimResidualBinder(
            bag,
            children,
            matched,
            binder,
            binder_masks,
            reserve,
            class,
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
        class: EClassId,
    ) error{OutOfMemory}!bool {
        const mask_id = binder_masks[binder];
        if (self.rule_binder_terms) |overrides| {
            if (overrides[binder]) |term| {
                return try self.claimTermMembers(bag, children, matched, term);
            }
        }
        const class_members = self.eg.class_index.get(self.eg.find(class)) orelse {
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
            if (self.eg.nodes.items[cand_id].born != .bag) continue;
            if (!self.knownIn(cand_id, class)) continue;
            const sub = try self.bagOf(cand_id);
            if (sub.term_id != bag.term_id) continue;
            if (sub.members.len + reserve > unclaimed) continue;
            const mark = matched.items.len;
            const sub_terms = try self.allocator().alloc(
                ?*const Term,
                sub.members.len,
            );
            for (sub.members, 0..) |sub_member, sub_idx| {
                var claimed = false;
                for (bag.members, 0..) |member, idx| {
                    if (children[idx] != null) continue;
                    if (!self.knownOne(member, sub_member)) continue;
                    const term = (try self.classTerm(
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
        if (self.eg.nodes.items[term.node].born != .bag) return false;
        const sub = try self.bagOf(term.node);
        if (sub.term_id != bag.term_id) return false;
        for (sub.members, term.children) |sub_member, sub_child| {
            var claimed = false;
            for (bag.members, 0..) |member, idx| {
                if (children[idx] != null) continue;
                if (!self.knownOne(member, sub_member)) continue;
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
                const members = self.eg.class_index.get(self.eg.find(class)) orelse {
                    return null;
                };
                for (members.items) |member_id| {
                    if (!self.knownIn(member_id, class)) continue;
                    // `cod x` and `cod y` both instantiate `cod f` at
                    // `f := y` once `x = y`, but before that only the one
                    // built over `y` does.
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
        const member = switch (self.eg.nodes.items[node_id].born) {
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
    /// node, which keeps the chain on the nodes of its route. Where that
    /// node cannot instantiate the pattern, another of its class does.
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
                // binding's class. The caller then goes on from
                // another node than the recorded one (see `walk`).
                if (self.rule_binder_terms) |overrides| {
                    if (overrides[b] != null) return rep;
                }
                // A bare-binder endpoint whose class representative is not
                // the recorded vertex's shape (a self-containing class
                // folds the compound away): anchor at the vertex and pin
                // the binder override so the step's citation renders the
                // same term everywhere in this edge.
                const anchored = (try self.history.termOfNode(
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
    /// class's smallest term without the variables masked).
    /// Bound-position and already-pinned binders are skipped; a shape
    /// mismatch (spliced bag, drifted representative) skips silently.
    fn seedOverridesFromTerm(
        self: *ExplainCtx,
        pattern: TemplateExpr,
        term: *const Term,
        subst: []const ?Child,
        binder_masks: []const u32,
        overrides: []?*const Term,
    ) error{OutOfMemory}!void {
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
                if (!try self.holdsIn(term, binding.class)) return;
                const atoms = self.history.maskAtoms(binder_masks[b]);
                if (!termAvoids(self.eg, term, atoms)) return;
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
                            try self.seedOverridesFromTerm(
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
                // the class `to` was built over.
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
            .class => |class| return try self.classTerm(class, mask_id),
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
