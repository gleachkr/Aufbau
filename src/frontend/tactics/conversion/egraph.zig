//! Egraph core for `conversion?` search: equality saturation over
//! `@conversion` rules with gated congruence closure.
//!
//! Follows the microegg architecture (arena union-find, canonicalize-on-add
//! hashcons, deferred rebuild, batched match-then-instantiate;
//! <https://pavpanchekha.com/blog/microegg.html>) with two deviations
//! documented in `docs/design_notes/conversion_egraph.md`:
//!
//! - Congruence unions are *gated*: rebuild merges congruent parents only
//!   when the head term has a `@congr` rule registered (`congr_heads`),
//!   because that rule is exactly the proof step extraction will emit.
//!   Nodes failing the gate stay in separate classes, so every union in the
//!   graph is extractable by construction. A term a relation is defined
//!   through (`image_heads`) passes the gate with no rule, and rebuild
//!   also reads it backwards: equal images join what they are images of.
//! - Bound-binder argument positions store the atom directly
//!   (`Child.bound`) and never enter union-find: MM0 bound binders are
//!   rigid atoms, and the `@congr` lemmas require them identical on both
//!   sides. Alpha-equivalence is NOT primitive; `@conversion alpha`
//!   rules close specific renamings as ordinary theorem-instance unions
//!   via the pairing scheduler (`collectAlphaMatches`), so a class MAY
//!   hold binder nodes with different bound atoms once such a rule
//!   fires — code may not assume one bound atom per class.
//!
//! Every union records a justification edge (`unions`) for explanation
//! extraction. The whole structure lives for one search call and MUST be
//! allocated from a per-call arena: nothing here frees, and abandoned
//! buffers (canonicalization copies, superseded index lists, replaced
//! scan records and stale watcher entries) lean on arena teardown.
//!
//! Between `@compute` fold rounds the graph changes little, so the
//! structures a round reads are kept and brought forward from what
//! changed (the nodes added and the unions in `absorbed` since each
//! structure's `Watermark`): the class index, the parent index, the fold
//! size table, the bag indexes (`bag_index.refreshIncremental`) and the
//! rebuild (`rebuildIncremental`). A node scan that collected nothing is
//! recorded with what it read and what it cost, and skipped with that
//! cost replayed until something it read changes (`ScanCache`). Every
//! such shortcut is exact: the outputs, budget trips included, are the
//! ones the full recomputation gives.

const std = @import("std");
const ArenaAllocator = @import("../../arena_allocator.zig").ArenaAllocator;
const TemplateExpr = @import("../../rules.zig").TemplateExpr;

const alpha_mod = @import("egraph/alpha.zig");
const explain_mod = @import("egraph/explain.zig");
const History = @import("egraph/history.zig").History;
const bag_index = @import("egraph/bag_index.zig");
const scan_cache = @import("egraph/scan_cache.zig");
const AlphaInstance = alpha_mod.AlphaInstance;

// Extraction vocabulary lives in `egraph/explain.zig`; re-exported here so
// drivers keep a single egraph import.
pub const Term = explain_mod.Term;
pub const termEql = explain_mod.termEql;
pub const BindingValue = explain_mod.BindingValue;
const HistoryStamp = struct { clock: u32, nodes: usize, alt_edges: usize };
pub const Step = explain_mod.Step;
pub const ExplainOptions = explain_mod.ExplainOptions;

pub const EClassId = u32;
pub const ENodeId = u32;

/// Opaque ground-atom key supplied by the driver (theorem vars, bound
/// binders, and dummies each map to a distinct leaf).
pub const LeafId = u32;

/// One argument position of an application node. Regular positions hold an
/// e-class; bound-binder positions hold the atom itself and are rigid.
pub const Child = union(enum) {
    class: EClassId,
    bound: LeafId,
};

pub const ENode = union(enum) {
    leaf: LeafId,
    app: App,
    /// An AC-policied operator application, interned as a flattened
    /// multiset: nested same-head applications splice into one node and
    /// members sort by canonical class root, so every reassociation and
    /// permutation of the same members IS one node. The associativity and
    /// commutativity laws contribute zero saturation work; extraction pays
    /// them back as explicit certificate chains (see
    /// `docs/design_notes/ac_representation.md`).
    bag: Bag,

    pub const App = struct {
        term_id: u32,
        children: []const Child,
    };

    pub const Bag = struct {
        term_id: u32,
        /// Multiset of member classes (duplicates preserved — idempotence
        /// and units stay ordinary rules), sorted by canonical root.
        /// Always at least two members.
        members: []const EClassId,
    };
};

/// A dependency restriction on one rule: the theorem's bound binder at
/// `bound_slot` may not occur in the instantiation of the term binder at
/// `term_slot` (its `deps` bit for that bound binder is unset). Slots are
/// rule binder indices.
pub const Restriction = struct {
    bound_slot: u32,
    term_slot: u32,
};

/// A lift `explain` refused: the `@congr` rule of `head` keeps its
/// regular argument at `restriction.term_slot` apart from the bound
/// variable at `restriction.bound_slot` (the head's own argument
/// positions), and the step to lift needs that argument to mention it.
pub const BlockedLift = struct {
    head: u32,
    restriction: Restriction,
};

/// A bound position of a head beneath which one part of the statement's
/// surroundings may not mention the variable bound there. The parts are
/// the driver's (a frame's parameters, by index); the graph only keeps
/// facts resting on such a part from being cited where it is cut down.
pub const ScopedSlot = struct {
    bound_slot: u32,
    part: u32,
};

/// A citation `explain` refused: pool fact `pool_index` rests on a part
/// of the surroundings that mentions a variable bound where it is cited,
/// by a head above the step or by the rule whose premise it proves.
pub const OutOfScope = struct {
    origin: Origin,
    pool_index: u32,

    pub const Origin = union(enum) {
        head: u32,
        /// Caller tag, as `Rule.rule_id`.
        rule: u32,
    };
};

/// One enrolled `@conversion` orientation. `match_side` is e-matched;
/// `target_side` is instantiated over the resulting substitution and
/// unioned with the matched class. The caller guarantees `match_side` is an
/// application whose binders cover the target side (validated at
/// annotation time), and expands a `both` annotation into two rules.
pub const Rule = struct {
    /// Caller tag (the `@conversion` rule id); opaque to the core.
    rule_id: u32,
    /// True when this orientation runs the theorem right-to-left, so the
    /// lowering of a forward traversal needs the relation's `symm`.
    reversed: bool,
    match_side: TemplateExpr,
    target_side: TemplateExpr,
    num_binders: usize,
    /// Rule binder indices that are bound binders (instantiate to atoms).
    /// Both dep-gate halves key off this: distinctness across the slots,
    /// and the avoidance checks in `restrictions`.
    bound_slots: []const u32 = &.{},
    /// Dependency restrictions the verifier will enforce on every emitted
    /// instance of this rule. Shared by both orientations of a theorem.
    restrictions: []const Restriction = &.{},
    /// True for a `@compute` enrollment: the rule is excluded from the
    /// general saturation match loop and applied only by the directed
    /// fold scheduler (`foldCompute`), which fires at most one
    /// designated redex per class per round. Bound binders ride the
    /// same dep gate as general rules (enrollment guarantees the match
    /// side binds every binder, so a fold never mints a fresh one); a
    /// dep-deferred designated redex stays unconsumed.
    compute: bool = false,
    /// True for a `@conversion alpha` enrollment: excluded from the
    /// general match loop (the target uses a binder the match side does
    /// not bind) and driven by the alpha pairing scheduler, which
    /// completes the substitution with an existing binder atom instead
    /// of inventing one. See `collectAlphaMatches`.
    alpha: bool = false,
    /// For an alpha rule: binder slot of the renamed (match-side) bound
    /// binder.
    alpha_old_slot: u32 = 0,
    /// For an alpha rule: binder slot of the fresh (target-only) bound
    /// binder the scheduler supplies.
    alpha_new_slot: u32 = 0,
    /// Side conditions the match must discharge before its union is
    /// applied (a conditional `@conversion` rule's hypotheses). Enrollment
    /// guarantees the match side binds every premise binder, so each
    /// premise is ground after the match and discharge is a lookup. A
    /// match whose premises do not all discharge is deferred: not
    /// applied, not recorded as applied, re-checked next iteration.
    premises: []const Premise = &.{},
    /// Bound binders (`bound_slot`) a part of the surroundings may not
    /// mention in an instance: the premises are proved where that part
    /// is cut down, as beneath a head with `EGraph.scoped_slots`.
    scoped: []const ScopedSlot = &.{},

    pub const Premise = struct {
        template: TemplateExpr,
        kind: Kind,
        /// Fact premises only: discharge when the instantiated premise's
        /// CLASS holds a pool fact (true), or only when the instantiated
        /// node IS a pool fact (false — the premise sort's relation has
        /// no transport, so the lowering could not carry the fact across
        /// the class).
        class_level: bool = true,

        pub const Kind = enum {
            /// `rel(s, t)` for the operand sort's registered `@relation`:
            /// discharged iff `find(s) == find(t)`; the proof is the
            /// explanation of that union.
            equation,
            /// Any other formula: discharged iff its class is proven
            /// (holds a seeded pool fact); the proof cites the fact and
            /// carries it across the class through `@congr` + transport.
            fact,
        };
    };
};

/// How one premise of a fired conditional rule was discharged. Node ids
/// are the instances as they stood at firing time; explanation renders
/// the premise from the rule's template and the step's bindings, and
/// looks the fact node up in `EGraph.facts`.
pub const PremiseJust = union(enum) {
    fact: struct {
        premise_node: ENodeId,
        fact_node: ENodeId,
    },
    equation: struct {
        lhs_node: ENodeId,
        rhs_node: ENodeId,
    },
};

/// Why two classes were unioned. Consumed by explanation extraction. The
/// two endpoint nodes must be members of the two classes passed to `merge`;
/// they anchor the explanation forest.
pub const Justification = union(enum) {
    rule: struct {
        /// Index into the rules slice passed to `saturate`.
        rule_slot: u32,
        /// The node whose class matched the rule's match side.
        from_node: ENodeId,
        /// A node of the instantiated target class: the instance node for
        /// an application target, the wrapped bag for an extension
        /// match. A bare binder target builds nothing; the node is the
        /// one the matched node was built over at that binder
        /// (`bornBinding`; over a bag, the bag of the members the binder
        /// took), or the class's creating node when it was not built in
        /// the pattern's shape.
        to_node: ENodeId,
        /// The substitution the match produced (indexed by rule binder).
        subst: []const ?Child,
        /// For an AC bag match that covered only a sub-multiset: the
        /// unmatched member classes rejoined around the rewrite target.
        extension: []const EClassId = &.{},
        /// Discharge records parallel to the rule's `premises` (empty for
        /// an unconditional rule).
        premises: []const PremiseJust = &.{},
        /// The clock when this rule fired. A premise was established
        /// BEFORE the firing, so its sub-explanation may use
        /// only edges of age below this — never the union it justifies,
        /// nor anything later.
        fired_at: u32 = 0,
    },
    congruence: struct {
        left: ENodeId,
        right: ENodeId,
    },
    /// A ground union seeded by the driver: the reference-pool entry at
    /// `pool_index` is itself a proven `rel(lhs, rhs)` fact, so its two
    /// sides are one class. The seeded side terms ride along because the
    /// lowering cites the entry's exact formula — unlike a rule instance,
    /// which may anchor on any class representative.
    pool_equation: struct {
        pool_index: u32,
        lhs: *const Term,
        rhs: *const Term,
    },
    /// A rebuild splice: `to` is the flattened twin minted for `from` when
    /// a member class acquired a same-head bag. Stored nodes keep their
    /// member multiset for life (explanation edges reference them by
    /// shape), so the spliced canonical form becomes a separate node
    /// linked by this edge. The two sides denote the same member multiset
    /// once each expanded member is rewritten to its same-head bag; the
    /// residual difference is a pure AC re-tree.
    splice: SpliceJust,
    /// Two terms whose images under one `image_heads` term were one
    /// class: the relation of the terms is, by its definition, the
    /// relation of the images, so the terms are one class too. The proof
    /// is the proof that the images are related, as it stood when the
    /// join was made.
    image: struct {
        /// The two image nodes.
        left: ENodeId,
        right: ENodeId,
        /// The creating nodes of the classes `left` and `right` were
        /// built over: the two joined terms.
        left_arg: ENodeId,
        right_arg: ENodeId,
        /// The clock when the join was made. The images were one class
        /// before it, so the proof that they are uses only
        /// edges of age below this (as a rule premise does).
        fired_at: u32,
    },
    /// Never recorded: the explainer offers it (see `regroupEdges` in
    /// `egraph/explain.zig`).
    regroup: RegroupJust,
};

/// `from`'s member at `member` written as `via`, a same-head bag of the
/// member's class: the flat members are then `to`'s, exactly or up to
/// repeats the checker drops.
pub const RegroupJust = struct {
    from: ENodeId,
    to: ENodeId,
    member: u32,
    via: ENodeId,
};

pub const SpliceJust = struct {
    from: ENodeId,
    to: ENodeId,
    /// Snapshot of `from`'s member list at mint time, parallel to
    /// `expansion` (member lists re-sort in place as unions land, so
    /// explain-time pairing goes through this snapshot by class).
    members: []const EClassId,
    /// Per snapshot member: null = kept atomic in `to`, else the
    /// expansion tree it contributed.
    expansion: []const ?*const SpliceExpansion,
};

/// One level of a member-class expansion recorded when a splice twin is
/// minted: the same-head bag node the class expanded through, a snapshot
/// of that node's member list, and per-member deeper expansions. Mirrors
/// the `spliceInto` recursion that produced the twin's flat member list.
pub const SpliceExpansion = struct {
    node: ENodeId,
    members: []const EClassId,
    entries: []const ?*const SpliceExpansion,
};

/// One structured pattern member's claim on a sub-multiset of a bag's
/// members (see `EGraph.assignSubBagMember`): the member class the claimed
/// positions regroup into, and the same-head bag node of that class whose
/// members they covered. `applyMatch` folds the claims back into the
/// matched node's nested twin before recording the union.
pub const SubBagClaim = struct {
    class: EClassId,
    node: ENodeId,
};

/// The sorted member roots one copy of a binder covers in a bag.
const BinderCopy = struct {
    binder: usize,
    roots: []const EClassId,
};

/// Does `binder_idx` occur in `pattern` at a position that does NOT splice
/// into an enclosing `term_id` bag? Positions on the same-head binary spine
/// (starting `spliceable`) flatten away under bag interning; any other
/// position is structural.
fn binderOccursStructurally(
    pattern: TemplateExpr,
    term_id: u32,
    binder_idx: u32,
    spliceable: bool,
) bool {
    switch (pattern) {
        .binder => |b| return b == binder_idx and !spliceable,
        .app => |app| {
            const same_head = app.term_id == term_id and app.args.len == 2;
            for (app.args) |arg| {
                if (binderOccursStructurally(
                    arg,
                    term_id,
                    binder_idx,
                    spliceable and same_head,
                )) return true;
            }
            return false;
        },
    }
}

/// Does `binder_idx` stand as a member of `pattern`'s same-head binary
/// spine over `term_id`, the positions bag interning lays flat?
fn binderOnSpine(pattern: TemplateExpr, term_id: u32, binder_idx: usize) bool {
    const app = switch (pattern) {
        .binder => return false,
        .app => |app| app,
    };
    if (app.term_id != term_id or app.args.len != 2) return false;
    for (app.args) |arg| switch (arg) {
        .binder => |b| if (b == binder_idx) return true,
        .app => if (binderOnSpine(arg, term_id, binder_idx)) return true,
    };
    return false;
}

pub fn justEndpoints(just: Justification) struct { a: ENodeId, b: ENodeId } {
    return switch (just) {
        .rule => |rule| .{ .a = rule.from_node, .b = rule.to_node },
        .congruence => |congr| .{ .a = congr.left, .b = congr.right },
        .pool_equation => |eq| .{ .a = eq.lhs.node, .b = eq.rhs.node },
        .splice => |sp| .{ .a = sp.from, .b = sp.to },
        .image => |img| .{ .a = img.left_arg, .b = img.right_arg },
        .regroup => |rg| .{ .a = rg.from, .b = rg.to },
    };
}

/// Order-insensitive key for an edge's endpoint node-pair (alt-edge
/// dedup and the re-fire edge marker share it).
fn nodePairKey(a: ENodeId, b: ENodeId) u64 {
    const lo = @min(a, b);
    const hi = @max(a, b);
    return (@as(u64, lo) << 32) | hi;
}

pub const UnionEdge = struct {
    a: EClassId,
    b: EClassId,
    just: Justification,
};

pub const ExplEdge = struct {
    to: ENodeId,
    just: Justification,
    /// True when the justification's semantic direction (endpoint a -> b)
    /// runs child -> parent along this link.
    forward: bool,
    /// The clock (`EGraph.clock`) when this edge was recorded: what it
    /// rests on was known by then.
    age: u32,
};

/// A recorded no-op justification (see `EGraph.alt_edges`), dated like a
/// forest edge.
pub const AltEdge = struct {
    just: Justification,
    age: u32,
};

pub const SaturateOutcome = enum {
    saturated,
    iteration_capped,
    node_capped,
    /// A budget-capped iteration made no progress at all — no union, no
    /// node, no congruence repair, not even a newly recorded applied
    /// effect. Collection is deterministic, so every further iteration
    /// would re-enumerate the same capped frontier bit-for-bit: raising
    /// `iters:` cannot help. Still NOT a forced negative (the capped
    /// frontier was never fully explored).
    budget_fixpoint,
};

pub const SaturateStats = struct {
    outcome: SaturateOutcome,
    iterations: usize = 0,
    unions_applied: usize = 0,
    /// Matches refused by the dep gate this run. A nonzero count on a
    /// saturated miss means dependency constraints (not rule coverage)
    /// blocked at least one candidate union.
    dep_deferred: usize = 0,
    /// Conditional-rule matches whose premises did not all discharge
    /// this run (each deferred check counts once per iteration it was
    /// retried). A saturated miss with a nonzero count is STILL a forced
    /// negative: the premises never became provable from the pool, so
    /// the closure is exact — those rewrites are simply not licensed.
    premise_deferred: usize = 0,
    /// Match enumerations (tree `solvePairs` walks and AC bag
    /// assignments alike) truncated by the per-match or per-iteration
    /// budget this run, plus bag splices abandoned at
    /// `max_splice_members` (the node keeps its unspliced shape, so
    /// congruent joins only the flat form reveals are skipped). A
    /// nonzero count on a saturated miss means the miss is NOT a forced
    /// negative — some assignments were never tried.
    ac_match_capped: usize = 0,
    /// Cyclic `bag_in_class` entries dropped by rebuild passes this run.
    /// Dropping keeps member lists finite but forfeits some congruence
    /// merges, so a nonzero count on a saturated miss means the miss is
    /// NOT a forced negative in the AC quotient.
    ac_cyclic_dropped: usize = 0,
    /// Unions applied by the `@compute` fold scheduler this run (a
    /// subset of `unions_applied`). Zero with compute rules enrolled
    /// means the fold never found a redex.
    fold_applied: usize = 0,
    /// Unions applied from AC matches that claimed a sub-bag for a
    /// structured pattern member (a subset of `unions_applied`; see
    /// `assignSubBagMember`).
    subbag_applied: usize = 0,
    /// Unions applied from alpha-scheduler matches this run (a subset of
    /// `unions_applied`). Each is a literal instance of an `alpha` rule;
    /// the enrolled substitution rules and gated congruence close the
    /// rest of the renaming.
    alpha_applied: usize = 0,
    /// Alpha pairing-filter comparisons the run's FINAL collection pass
    /// resolved approximately (cycle-conservative memo reads, greedy bag
    /// alignment failures, truncated instance enumeration, renaming
    /// environments past `max_rename_depth`). Earlier
    /// passes don't count: an approximate or capped pass never commits
    /// to the settled cache, so its whole delta is re-derived — with
    /// fresh budget — by the next pass, and a saturated fixpoint's final
    /// pass (its own comparisons plus the exact committed verdicts it
    /// reuses) speaks for the whole run. Zero on a saturated outcome
    /// means the alpha filter was exact and the miss is a forced
    /// negative (within the enrolled rule closure); nonzero means
    /// renaming opportunities may have been skipped.
    alpha_filter_skips: usize = 0,
    /// Alpha instance-pair comparisons this run. Pairs whose verdict the
    /// settled cache already holds are skipped and never count, so on an
    /// unchanged egraph a repeat saturation reports zero.
    alpha_pairs_compared: usize = 0,
};

pub const SaturateOptions = struct {
    max_iterations: usize = 16,
    max_nodes: usize = 10_000,
    /// Enumeration budget per (rule, node) match call, charged per
    /// candidate member processed in tree `solvePairs` walks and per AC
    /// bag-assignment step alike. Trips count in `ac_match_capped`.
    ac_match_budget: usize = 10_000,
    /// Retained-match budget per iteration. Charged AFTER dedup, so
    /// matches whose effect was already applied in an earlier iteration
    /// are free — each iteration's budget goes entirely to new unions and
    /// the search ratchets forward through a dense frontier instead of
    /// flooding one iteration. Trips count in `ac_match_capped` (they
    /// weaken a forced negative).
    ac_iter_match_budget: usize = 2_048,
    /// Total enumeration budget per iteration, shared across every
    /// (rule, node) match call. `ac_match_budget` bounds one call, but
    /// on a dense frontier (hundreds of same-head AC rules against
    /// thousands of merge-heavy bag nodes) the CALLS multiply beyond
    /// any per-call bound and one iteration's match phase runs minutes.
    /// This pool bounds their sum; exhaustion stops collecting for the
    /// iteration and counts in `ac_match_capped` like the other budget
    /// trips.
    ac_iter_step_budget: usize = 1_000_000,
    /// Bounds the rounds of the per-iteration `@compute` fold pass.
    /// Each round fires at most one designated redex per class, so this
    /// caps cascade DEPTH (the step pool above bounds match volume): a
    /// k-digit carry cascade folds in O(k) rounds, and a non-terminating
    /// compute rule set stops here instead of minting forever. Trips
    /// count in `ac_match_capped` like every other budget.
    fold_round_budget: usize = 256,
};

/// Member cap on one bag splice expansion. The splice cycle guard keeps
/// self-containing classes finite, but it is a per-path guard: a class
/// referenced twice expands twice, and chains of nested same-head sum
/// classes (digit-carry rules mint them) compound that duplication into
/// flat forms exponentially longer than the node graph. A splice that
/// would exceed this many members is abandoned whole — the node keeps
/// its unspliced shape and the trip counts in `ac_match_capped` — so
/// the pathological corner degrades to an honest capped miss instead of
/// exhausting memory. The value also bounds what every later touch of a
/// flat form costs (hashing, sorting, member assignment), so it sits
/// well above real proof bags (wide conjunctions run tens of members)
/// but far below where per-iteration wall time becomes minutes.
pub const max_splice_members: usize = 256;

pub const StoredNode = struct {
    node: ENode,
    class: EClassId,
    /// The shape as first inserted. `node` is re-canonicalized as unions
    /// land, so its child ids name today's classes; these name the
    /// classes the node was built over, which is what an explanation
    /// needs to say how a rule instance stood when the rule fired.
    born: ENode,
    /// The clock when the node was inserted.
    built: u32,
};

const NodeCtx = struct {
    pub fn hash(_: NodeCtx, node: ENode) u32 {
        var h = std.hash.Wyhash.init(0);
        switch (node) {
            .leaf => |leaf| {
                h.update(&[1]u8{0});
                h.update(std.mem.asBytes(&leaf));
            },
            .app => |app| {
                h.update(&[1]u8{1});
                h.update(std.mem.asBytes(&app.term_id));
                for (app.children) |child| switch (child) {
                    .class => |id| {
                        h.update(&[1]u8{2});
                        h.update(std.mem.asBytes(&id));
                    },
                    .bound => |id| {
                        h.update(&[1]u8{3});
                        h.update(std.mem.asBytes(&id));
                    },
                };
            },
            .bag => |bag| {
                h.update(&[1]u8{4});
                h.update(std.mem.asBytes(&bag.term_id));
                for (bag.members) |member| {
                    h.update(std.mem.asBytes(&member));
                }
            },
        }
        return @truncate(h.final());
    }

    pub fn eql(_: NodeCtx, a: ENode, b: ENode, _: usize) bool {
        return nodeEql(a, b);
    }
};

fn nodeEql(a: ENode, b: ENode) bool {
    switch (a) {
        .leaf => |al| return b == .leaf and b.leaf == al,
        .app => |aa| {
            if (b != .app) return false;
            const ba = b.app;
            if (aa.term_id != ba.term_id) return false;
            if (aa.children.len != ba.children.len) return false;
            for (aa.children, ba.children) |ac, bc| {
                switch (ac) {
                    .class => |id| {
                        if (bc != .class or bc.class != id) return false;
                    },
                    .bound => |id| {
                        if (bc != .bound or bc.bound != id) return false;
                    },
                }
            }
            return true;
        },
        .bag => |ab| {
            if (b != .bag) return false;
            const bb = b.bag;
            if (ab.term_id != bb.term_id) return false;
            return std.mem.eql(EClassId, ab.members, bb.members);
        },
    }
}

const NodeMap = std.ArrayHashMapUnmanaged(ENode, ENodeId, NodeCtx, true);

pub const EGraph = struct {
    /// MUST be a per-call arena; see the module doc.
    allocator: std.mem.Allocator,
    /// Union-find over class ids; `parents[i] == i` marks a root. Classes
    /// are created only in `add` — rebuild reuses ids, never makesets.
    parents: std.ArrayListUnmanaged(EClassId) = .empty,
    /// Append-only node store; `ENodeId` indexes stay stable across
    /// rebuilds (justifications reference them). Node contents are
    /// find-updated in place — safe because bound children are rigid and
    /// class children only move within their class. A bag's member
    /// MULTISET never changes after insert: explanation edges render
    /// against the shapes recorded at union time, so a pending splice
    /// mints a twin node (`.splice` edge) instead of rewriting history.
    nodes: std.ArrayListUnmanaged(StoredNode) = .empty,
    /// Canonical node -> first node id with that shape. Maintained by
    /// `add`, rebuilt by `rebuild` and kept current by
    /// `rebuildIncremental`.
    memo: NodeMap = .{},
    /// Leaf atom -> its class, for resolving a bound-position binding used
    /// in a regular (term) position.
    leaf_classes: std.AutoArrayHashMapUnmanaged(LeafId, EClassId) = .{},
    /// Head terms with a registered `@congr` rule: the congruence gate.
    congr_heads: std.AutoArrayHashMapUnmanaged(u32, void) = .{},
    /// Head terms `f` of one argument that the relation of the argument's
    /// sort is defined through: `a ~ b` is by definition `f a ~ f b`
    /// (`RewriteRegistry.relationImage`). A line relating `f a` and
    /// `f b` is the line relating `a` and `b`, either way round: `f`
    /// needs no `@congr` rule, and two terms whose images are one class
    /// are joined (`joinImaged`).
    image_heads: std.AutoArrayHashMapUnmanaged(u32, void) = .{},
    /// Per-term bitmask of bound argument positions (bit i set = position i
    /// is a bound binder). Terms without an entry have no bound positions.
    bound_masks: std.AutoArrayHashMapUnmanaged(u32, u64) = .{},
    /// Per congruence-gated head: the (bound position, regular position)
    /// pairs its `@congr` rule keeps apart, in the head's own argument
    /// positions. Lifting a step through such a node is only valid while
    /// the regular child avoids the bound child's variable. Heads without
    /// an entry lift unconditionally.
    congr_restrictions: std.AutoArrayHashMapUnmanaged(u32, []const Restriction) = .{},
    /// The first lift the last `explain` call refused for a
    /// `congr_restrictions` entry. Reset per call; meaningful only when
    /// that call returned null, where the driver names it in the miss
    /// report.
    explain_blocked: ?BlockedLift = null,
    /// Per head: its `ScopedSlot`s. Heads without an entry scope nothing.
    scoped_slots: std.AutoArrayHashMapUnmanaged(u32, []const ScopedSlot) = .{},
    /// Per pool fact, per part of the surroundings: the leaves of what
    /// the fact rests on there. Empty when no head scopes anything.
    fact_scopes: []const []const []const LeafId = &.{},
    /// The first citation the last `explain` call refused for a
    /// `scoped_slots` entry; as `explain_blocked`.
    explain_out_of_scope: ?OutOfScope = null,
    /// Binary heads certified assoc+comm: applications intern as sorted
    /// bags. The driver must only police heads that are congruence-gated
    /// (`congr_heads`) and have no bound positions — extraction lifts
    /// through bag positions with the head's `@congr` rule.
    ac_heads: std.AutoArrayHashMapUnmanaged(u32, void) = .{},
    /// `(term_id << 32 | class root) -> lowest bag node id` for splicing:
    /// a member class with an entry denotes a bag of the same head, so its
    /// members belong in the enclosing bag. Updated on add and at each
    /// rebuild pass's refresh; staleness between passes only defers a
    /// splice to the next canonicalization (never corrupts one).
    bag_in_class: std.AutoArrayHashMapUnmanaged(u64, ENodeId) = .{},
    /// Lowest bag node id per `(term_id, root)` WITHOUT the
    /// atomic-representative exemption (cyclic entries are still
    /// dropped). This is the FULL expansion view: splice-twin minting and
    /// residual-binder rendering must see every same-head bag a class
    /// denotes, even where the canonical form keeps the class atomic.
    bag_node_index: std.AutoArrayHashMapUnmanaged(u64, ENodeId) = .{},
    /// Per class root: the node kinds it holds — whether any leaf or
    /// plain application, and the distinct application and bag heads.
    /// Maintained on insert and merge; `nestedView` reads it to decide
    /// whether an intern-time splice loses a view worth keeping, and the
    /// sub-bag matcher to skip classes the pattern head cannot match.
    class_kinds: std.AutoHashMapUnmanaged(EClassId, ClassKinds) = .{},
    /// Nodes whose fully spliced form was minted as a twin node (nested
    /// node id -> twin node id). A twinned node's own shape is final;
    /// further member expansion deepens through the twin's chain.
    splice_twin: std.AutoHashMapUnmanaged(ENodeId, ENodeId) = .{},
    /// Nodes whose splice expansion tripped `max_splice_members`. Sticky:
    /// expansions only grow as more classes come to denote same-head bags
    /// (merges never shrink a member occurrence count), so a capped node
    /// would trip on every later rebuild pass too — this set skips those
    /// doomed re-attempts (each burns a cap's worth of appends and a
    /// sort). The trip was counted in `ac_match_capped_total` once, when
    /// it first happened.
    splice_capped_nodes: std.AutoHashMapUnmanaged(ENodeId, void) = .{},
    /// Sub-bag claim candidates for structured pattern members:
    /// `(term_id, least member root)` -> the ascending list of the
    /// same-head bag nodes with that least member whose class ALSO
    /// holds other structure (a leaf, an application, or a bag of another
    /// head). These are the classes `nestedView` keeps a nested node for,
    /// seen from the matcher's side: a pattern member can only match
    /// such a class through structure the flat member list dissolved.
    /// Brought up to date with the other bag indexes at each refresh
    /// (`subbagReconsider`); staleness only defers a claim.
    subbag_lists: std.AutoArrayHashMapUnmanaged(
        u64,
        std.ArrayListUnmanaged(ENodeId),
    ) = .{},
    /// Per node, the `subbag_lists` key it is listed under (null: none).
    subbag_key_of: std.ArrayListUnmanaged(?u64) = .empty,
    /// Per class root, the sub-bag list keys that hold (or held) a node of
    /// the class: a change to the class touches those lists (stale keys
    /// only over-touch). Joined small-into-large on union.
    class_list_keys: std.AutoHashMapUnmanaged(EClassId, std.ArrayListUnmanaged(u64)) = .{},
    /// Per node, the next node of its class on a circle (a union splices
    /// the two circles), so one class's nodes are walked in time
    /// proportional to the class.
    ring_next: std.ArrayListUnmanaged(ENodeId) = .empty,
    /// `bag_node_index` before the cycle drop, and the dropped keys: the
    /// incremental refresh brings both forward from the change since the
    /// last refresh (see `bag_index.refreshIncremental`).
    bag_all: std.AutoArrayHashMapUnmanaged(u64, ENodeId) = .{},
    bag_cyclic: std.AutoArrayHashMapUnmanaged(u64, void) = .{},
    /// The bag indexes account for the graph through `bagidx_mark` and
    /// the two logs below; `bagidx_valid` is false until a full refresh
    /// has completed (and while any refresh is in progress).
    bagidx_valid: bool = false,
    bagidx_mark: Watermark = .{},
    /// Roots whose node kinds grew without a union (a node of a new kind
    /// joined an existing class) since the last refresh.
    kinds_changed: std.ArrayListUnmanaged(EClassId) = .empty,
    /// Nodes a member class of which was absorbed since the last refresh.
    bag_dirty_nodes: std.ArrayListUnmanaged(ENodeId) = .empty,
    /// Sub-bag claims of the bag assignment in progress (pushed and
    /// popped by `assignSubBagMember`); reset per `matchRuleBag` call.
    subbag_stack: std.ArrayListUnmanaged(SubBagClaim) = .empty,
    /// The members the first multi-member copy of a binder took in the
    /// bag assignment in progress, by root (pushed and popped by
    /// `applyBinderSubset` and `assignPreboundBinder`); reset per
    /// `matchRuleBag` call.
    copy_stack: std.ArrayListUnmanaged(BinderCopy) = .empty,
    /// The members a bare-binder target took in the bag assignment in
    /// progress, when it took several (set and restored by
    /// `applyBinderSubset`); see `Match.landing`.
    ac_landing: []const EClassId = &.{},
    /// The bag node a `matchRuleBag` call is matching, for the duration
    /// of the call.
    match_bag: ?ENodeId = null,
    /// Declared bound-atom dependencies per leaf, supplied by the driver
    /// from the theorem's binder list. A theorem variable `(m: tm y)`
    /// depends on `y` with no structural occurrence the graph could see,
    /// so avoidability checks (dep gate AND extraction representative
    /// selection) must consult this alongside structural occurrence —
    /// otherwise a capture-unsound instance is admitted and the emitted
    /// chain dies in the verifier with a DepViolation.
    leaf_deps: std.AutoHashMapUnmanaged(LeafId, []const LeafId) = .{},
    /// Nodes whose designated `@compute` fold redex was applied (see
    /// `foldCompute`), mapped to the rendered size of the redex that
    /// fired. Sticky and STRUCTURAL — match-effect keys are
    /// canonical-root-relative and refresh on every merge, so without
    /// this ledger a node re-fires its consumed redex under a fresh key
    /// after every union touching its class, re-deriving the alternative
    /// regroupings the normalization strategy exists to avoid. A class's
    /// cascade continues through the newer result nodes the fold minted.
    /// The stored size admits exactly one relaxation: a consumed node may
    /// re-fire on a redex at most HALF the consumed size (a reduced
    /// member appeared in an operand class, or a later-declared rule
    /// reads a member the designated fire ignored) — geometric decrease,
    /// so never a livelock, and near-size regroupings stay dead. See
    /// `foldCompute`.
    /// Keyed by TWIN COMPONENT (`twinRoot`): a node and its splice
    /// twins are one redex in different groupings, so they share one
    /// ledger entry. Without that, a twin fires its own designated redex
    /// — typically a different pair of the same multiset, since the
    /// expansion changes the member order — and every intermediate of a
    /// cascade spawns a second reduction chain that is twinned in turn:
    /// the alternative-order closure this ledger exists to refuse (the
    /// zero-class blow-up of #244).
    fold_consumed: std.AutoHashMapUnmanaged(ENodeId, usize) = .{},
    /// Splice-twin parentage: a node minted as the twin of an existing
    /// node (rebuild flattening, the intern-time nested view, a sub-bag
    /// regrouping) points at that node. Chains lead to the component's
    /// oldest member, the key the fold ledger uses.
    twin_of: std.AutoHashMapUnmanaged(ENodeId, ENodeId) = .{},
    /// Set when a saturation iteration was budget-capped yet changed
    /// nothing (see `SaturateOutcome.budget_fixpoint`); later `saturate`
    /// calls return immediately instead of re-running the identical
    /// iteration. Cleared by any real union or node insertion, so
    /// external graph mutation between calls re-arms saturation.
    budget_fixpoint: bool = false,
    /// Remaining assignment budget for the current top-level bag match;
    /// reset per (rule, node) match call.
    ac_budget_remaining: usize = 0,
    /// Set when an enumeration actually early-outs on an empty budget —
    /// distinguishes truncation from an enumeration that completed on
    /// exactly its last budget unit. Reset per (rule, node) match call.
    ac_budget_hit: bool = false,
    /// Target side of the rule being matched (set for the duration of one
    /// matchRule/matchRuleBag call); consulted by the residual-only binder
    /// cut (`binderResidualOnly`).
    ac_active_target: ?TemplateExpr = null,
    /// Node `matchRule` is currently anchored on and its canonical class;
    /// when a structured subpattern descends back into that class,
    /// `solvePairs` skips members younger than the anchor node (the
    /// self-containing-class cycle guard — see the descent site).
    match_anchor: ?MatchAnchor = null,
    /// Total bag-match budget trips (monotone; `saturate` reports deltas).
    ac_match_capped_total: usize = 0,
    /// Total cyclic bag-index entries dropped (monotone; `saturate`
    /// reports deltas).
    ac_cyclic_dropped_total: usize = 0,
    /// Alpha pairing-filter comparisons the CURRENT collection pass
    /// resolved approximately (cycle-conservative memo reads, greedy bag
    /// alignment failures, truncated instance enumeration). Reset at the
    /// start of each `collectAlphaMatches` call, so after a saturated
    /// fixpoint it describes exactly the final (complete, deterministic)
    /// pass: zero means the filter was exact at fixpoint.
    alpha_filter_skips: usize = 0,
    /// How many unions and splices there have been: the date given to
    /// edges, nodes and rule firings. Everything with a date rests only
    /// on what was recorded before it.
    clock: u32 = 0,
    /// The last `History` worked out, and the state of the graph it was
    /// worked out for (`historyNow`).
    history: ?struct { stamp: HistoryStamp, history: *History } = null,
    /// Proof-forest edges, one per effective union, in union order.
    unions: std.ArrayListUnmanaged(UnionEdge) = .empty,
    /// Creating node of each class (parallel to `parents`). Every class is
    /// born in `add` with this node (its flat twin may join it in the same
    /// call, see `nestedView`), so this always names a member.
    class_node: std.ArrayListUnmanaged(ENodeId) = .empty,
    /// Explanation forest (Nieuwenhuis–Oliveras): per-node parent link
    /// carrying the union justification. Distinct from the fast union-find:
    /// edges connect the *semantic endpoint nodes* of each union and are
    /// never path-compressed, only re-rooted.
    expl_parent: std.ArrayListUnmanaged(?ExplEdge) = .empty,
    /// Justifications whose union was a no-op (classes already merged),
    /// plus same-class congruent duplicates found during rebuild. An
    /// explanation may take any edge, of the forest or of these, that is
    /// old enough (`History`). Deduplicated per endpoint node-pair.
    alt_edges: std.ArrayListUnmanaged(AltEdge) = .empty,
    alt_seen: std.AutoHashMapUnmanaged(u64, void) = .{},
    /// Seeded pool facts by node (see `addFact`): the reference-pool
    /// formula each proven class ultimately cites, with its seed-time
    /// term (the lowering cites the entry's exact written formula, so the
    /// term is kept verbatim like a pool equation's sides).
    facts: std.AutoArrayHashMapUnmanaged(ENodeId, Fact) = .{},
    /// Root class -> the oldest seeded fact node it holds. A class is
    /// PROVEN when it has an entry; congruence spreads the property (a
    /// premise instance `P b` is proven once it merges with a hypothesis
    /// `P a`). Maintained by `merge`, which carries the entry to the new
    /// root and keeps the older fact on a collision.
    proven: std.AutoHashMapUnmanaged(EClassId, ENodeId) = .{},
    /// Root class -> member node ids, ascending; brought up to date per
    /// fold round and saturation iteration by `buildClassIndex`.
    class_index: std.AutoArrayHashMapUnmanaged(
        EClassId,
        std.ArrayListUnmanaged(ENodeId),
    ) = .{},
    /// Match dedup state; lives on the egraph (not one `saturate` call) so
    /// the `applied` set survives drivers that saturate one iteration at a
    /// time. Without that persistence a dense already-applied frontier can
    /// re-fill the per-iteration retained-match budget forever: every call
    /// re-collects the same no-op effects, caps, and starves the matches
    /// past the cut — a livelock at a node fixpoint that never saturates.
    match_dedup: MatchDedup = .{},
    /// Incremental alpha scan state: per alpha rule slot, the instances
    /// discovered by the last COMMITTED collection pass (substs owned by
    /// the egraph allocator, node-ordered). A pass commits only when it
    /// ran to completion with zero approximate resolutions, so committed
    /// pair verdicts are exact; they stay valid until structure reachable
    /// downward from an instance's class changes, which the pass detects
    /// via the union-log delta (see `collectAlphaMatches`). The
    /// watermarks name the node / union-log prefixes the last committed
    /// pass accounted for.
    alpha_settled: std.AutoHashMapUnmanaged(
        u32,
        std.ArrayListUnmanaged(AlphaInstance),
    ) = .{},
    alpha_node_watermark: usize = 0,
    alpha_union_watermark: usize = 0,
    /// Total alpha instance-pair comparisons (monotone; `saturate`
    /// reports deltas). Clean pairs answered by the settled cache never
    /// count — the measure of what incrementality saves.
    alpha_pairs_compared_total: usize = 0,
    /// Every root `merge` absorbed, in union order: structures kept
    /// across rounds catch up on the unions past their own watermark.
    absorbed: std.ArrayListUnmanaged(EClassId) = .empty,
    /// `class_index` accounts for the graph through this mark;
    /// `buildClassIndex` applies only what came after.
    index_mark: Watermark = .{},
    /// Per class root, the nodes with a child or member in it (duplicates
    /// and entries under absorbed roots allowed until the next catch-up,
    /// `parentIndexCatchUp`). Read by the fold size table, the
    /// incremental rebuild and the bag-index cycle check.
    parent_index: std.AutoHashMapUnmanaged(
        EClassId,
        std.ArrayListUnmanaged(ENodeId),
    ) = .{},
    parent_index_mark: Watermark = .{},
    /// The `computeFoldSizes` table, brought forward by `foldSizesCatchUp`.
    fold_sizes: FoldSizes = .{},
    fold_sizes_mark: Watermark = .{},
    /// Recorded quiet scans and what they read (see `scan_cache.ScanCache`).
    scans: scan_cache.ScanCache = .{},
    /// Shapes two or more nodes share, with every holder ascending (the
    /// lowest is the one `memo` names). Every rebuild leaves it current;
    /// `rebuildIncremental` reads and maintains it.
    dup_groups: std.ArrayHashMapUnmanaged(
        ENode,
        std.ArrayListUnmanaged(ENodeId),
        NodeCtx,
        true,
    ) = .{},
    /// The last rebuild left the graph rebuilt through `rebuilt_mark`;
    /// `rebuilt_valid` is false while a rebuild is in progress. See
    /// `rebuildIncremental`.
    rebuilt_valid: bool = false,
    rebuilt_mark: Watermark = .{},

    pub fn init(allocator: std.mem.Allocator) EGraph {
        return .{ .allocator = allocator };
    }

    /// How far a structure kept across rounds has caught up with the
    /// graph: the node count and `absorbed` length it last accounted for.
    /// Nodes and unions only accumulate, so catching up applies the
    /// nodes and unions past the mark.
    pub const Watermark = struct { nodes: usize = 0, absorbed: usize = 0 };

    pub fn mark(self: *const EGraph) Watermark {
        return .{ .nodes = self.nodes.items.len, .absorbed = self.absorbed.items.len };
    }

    pub fn find(self: *const EGraph, id: EClassId) EClassId {
        var current = id;
        while (self.parents.items[current] != current) {
            current = self.parents.items[current];
        }
        return current;
    }

    /// Add a node (children canonicalized first) and return its class.
    /// Child slices are duplicated into the arena; callers may pass stack
    /// slices.
    pub fn add(self: *EGraph, node: ENode) !EClassId {
        return self.addWith(node, self.allocator);
    }

    pub const Fact = struct {
        pool_index: u32,
        term: *const Term,
    };

    /// Seed a reference-pool formula as a proven fact: its class (and
    /// every class it later merges into) discharges fact premises. The
    /// driver seeds EVERY pool term — a hypothesis or earlier line is a
    /// proven formula whatever its shape.
    pub fn addFact(
        self: *EGraph,
        term: *const Term,
        pool_index: u32,
    ) !void {
        const node = term.node;
        const gop = try self.facts.getOrPut(self.allocator, node);
        if (gop.found_existing) return;
        gop.value_ptr.* = .{ .pool_index = pool_index, .term = term };
        const root = self.find(self.nodes.items[node].class);
        const proven = try self.proven.getOrPut(self.allocator, root);
        if (!proven.found_existing or node < proven.value_ptr.*) {
            proven.value_ptr.* = node;
        }
    }

    /// The seeded fact node proving `class`, if the class is proven.
    pub fn provenNode(self: *const EGraph, class: EClassId) ?ENodeId {
        return self.proven.get(self.find(class));
    }

    /// `add` with canonicalization scratch supplied by the caller: the
    /// canonical shape's slices are duplicated into the egraph arena only
    /// when the node is actually inserted. Memo hits (the overwhelmingly
    /// common case on hot match paths) then cost the scratch arena
    /// nothing durable.
    /// Canonicalize with the splice-cap fallback: a `SpliceCapped` trip
    /// counts in `ac_match_capped_total` and degrades to the unspliced
    /// shape, so storage paths never see the error.
    fn canonicalizeOrCap(
        self: *EGraph,
        node: ENode,
        self_class: ?EClassId,
        alloc: std.mem.Allocator,
    ) error{OutOfMemory}!ENode {
        return self.canonicalizeInto(
            node,
            self_class,
            alloc,
            .splice,
        ) catch |err| switch (err) {
            error.SpliceCapped => blk: {
                self.ac_match_capped_total += 1;
                break :blk self.canonicalizeInto(
                    node,
                    self_class,
                    alloc,
                    .no_splice,
                ) catch |e| switch (e) {
                    error.SpliceCapped => unreachable,
                    error.OutOfMemory => return error.OutOfMemory,
                };
            },
            error.OutOfMemory => return error.OutOfMemory,
        };
    }

    fn addWith(
        self: *EGraph,
        node: ENode,
        scratch: std.mem.Allocator,
    ) !EClassId {
        const canon = try self.canonicalizeOrCap(node, null, scratch);
        // A bag whose interning spliced through a member class that holds
        // more than same-head bags keeps BOTH views (see `nestedView`):
        // the nested node (members as given) is stored alongside the flat
        // canonical form and linked to it by a splice edge, the same
        // shape later acquisitions get from `rebuild`. Rule targets and
        // seed terms then anchor on the pattern-shaped node, and the
        // matcher sees the member classes the flat form dissolved.
        const nested = try self.nestedView(node, canon, scratch);
        if (nested) |shape| {
            if (self.memo.get(shape)) |node_id| {
                return self.find(self.nodes.items[node_id].class);
            }
        }
        if (self.memo.get(canon)) |flat_id| {
            const class = self.find(self.nodes.items[flat_id].class);
            if (nested) |shape| {
                const nested_id = try self.insertNode(shape, class);
                try self.linkInternTwin(nested_id, flat_id, scratch);
            }
            return class;
        }
        self.budget_fixpoint = false;
        const class: EClassId = @intCast(self.parents.items.len);
        try self.parents.append(self.allocator, class);
        const first = try self.insertNode(nested orelse canon, class);
        try self.class_node.append(self.allocator, first);
        if (self.nodes.items[first].node == .bag) {
            const key = bagKey(self.nodes.items[first].node.bag.term_id, class);
            try self.bag_in_class.put(self.allocator, key, first);
            try self.bag_node_index.put(self.allocator, key, first);
        }
        if (nested != null) {
            const flat_id = try self.insertNode(canon, class);
            try self.linkInternTwin(first, flat_id, scratch);
        }
        return class;
    }

    /// The unspliced view of a bag-shaped node (member classes as given,
    /// find-updated and sorted), or null when the node is not a bag, its
    /// canonical form already IS that view (nothing spliced), or the
    /// splice loses nothing: a member class that holds only same-head
    /// bags is fully represented by its members, so the flat form alone
    /// serves every pattern (sub-bag bindings cover the groupings) — a
    /// pure AC regrouping must not mint a second node. The nested view is
    /// kept when a spliced-away member class also holds a leaf, an
    /// application, or a bag of another head — structure a pattern can
    /// only see through the member (`a * (b + c)` against a product whose
    /// factor class holds a sum). The leaf/application case arises only
    /// between rebuilds: `bag_index.refresh` exempts such classes from
    /// splicing, but a union since the last pass can have given an
    /// indexed class its atomic member.
    fn nestedView(
        self: *const EGraph,
        node: ENode,
        canon: ENode,
        scratch: std.mem.Allocator,
    ) !?ENode {
        if (canon != .bag) return null;
        const nested = switch (node) {
            .leaf => return null,
            .app => |app| blk: {
                const members: [2]EClassId = .{
                    app.children[0].class,
                    app.children[1].class,
                };
                break :blk try self.sortMembersOnly(.{
                    .term_id = app.term_id,
                    .members = &members,
                }, scratch);
            },
            .bag => |bag| try self.sortMembersOnly(bag, scratch),
        };
        if (nodeEql(nested, canon)) return null;
        const term_id = nested.bag.term_id;
        for (nested.bag.members) |member| {
            const root = self.find(member);
            try scan_cache.noteRead(self, root);
            if (self.bag_in_class.get(bagKey(term_id, root)) == null) continue;
            const kinds = self.class_kinds.get(root) orelse continue;
            if (kinds.atomic) return nested;
            for (kinds.heads.items) |head| {
                if (head != term_id) return nested;
            }
        }
        return null;
    }

    /// Append one node into `class` (memo, leaf index, explanation-forest
    /// leaf). The caller owns class bookkeeping.
    fn insertNode(self: *EGraph, shape: ENode, class: EClassId) !ENodeId {
        // The incremental rebuild's splice check relies on this.
        if (shape == .bag) std.debug.assert(shape.bag.members.len >= 2);
        const owned = try self.ownNode(shape);
        self.budget_fixpoint = false;
        const node_id: ENodeId = @intCast(self.nodes.items.len);
        try self.nodes.append(self.allocator, .{
            .node = owned,
            .class = class,
            .born = owned,
            .built = self.clock,
        });
        try self.expl_parent.append(self.allocator, null);
        try bag_index.ringInsert(self, node_id, class);
        try self.memo.put(self.allocator, owned, node_id);
        if (owned == .leaf) {
            try self.leaf_classes.put(self.allocator, owned.leaf, class);
        }
        try self.noteNodeKind(self.find(class), owned);
        scan_cache.touch(self, self.find(class));
        return node_id;
    }

    /// Hang the splice edge between a nested node minted at intern time
    /// and its flat form. Exactly one of the two is the fresh node (an
    /// explanation-forest leaf), so the edge hangs off that side with no
    /// re-rooting. The justification mirrors the canonical (exempted)
    /// splice the intern just performed, with no self-class seed — the
    /// same state `canonicalizeOrCap` ran under.
    fn linkInternTwin(
        self: *EGraph,
        nested_id: ENodeId,
        flat_id: ENodeId,
        scratch: std.mem.Allocator,
    ) !void {
        var just = try self.buildSpliceJust(
            nested_id,
            &self.bag_in_class,
            null,
            scratch,
        );
        just.splice.to = flat_id;
        const fresh, const other = if (nested_id > flat_id)
            .{ nested_id, flat_id }
        else
            .{ flat_id, nested_id };
        self.expl_parent.items[fresh] = .{
            .to = other,
            .just = just,
            .forward = fresh == nested_id,
            .age = self.tick(),
        };
        try self.splice_twin.put(self.allocator, nested_id, flat_id);
        try self.twin_of.put(
            self.allocator,
            @max(nested_id, flat_id),
            @min(nested_id, flat_id),
        );
    }

    /// Duplicate a (possibly scratch-backed) canonical node's slices into
    /// the egraph arena for permanent storage.
    fn ownNode(self: *EGraph, node: ENode) !ENode {
        return switch (node) {
            .leaf => node,
            .app => |app| .{ .app = .{
                .term_id = app.term_id,
                .children = try self.allocator.dupe(Child, app.children),
            } },
            .bag => |bag| .{ .bag = .{
                .term_id = bag.term_id,
                .members = try self.allocator.dupe(EClassId, bag.members),
            } },
        };
    }

    /// The node id of a shape already in the graph (canonicalized first).
    /// Drivers use this to anchor seed expressions for `explain`.
    pub fn lookupNode(self: *EGraph, node: ENode) !?ENodeId {
        const canon = try self.canonicalizeOrCap(node, null, self.allocator);
        if (try self.nestedView(node, canon, self.allocator)) |nested| {
            if (self.memo.get(nested)) |node_id| return node_id;
        }
        return self.memo.get(canon);
    }

    pub fn sameClass(self: *const EGraph, a: EClassId, b: EClassId) bool {
        return self.find(a) == self.find(b);
    }

    /// Number of live e-classes (union-find roots).
    pub fn classCount(self: *const EGraph) usize {
        var count: usize = 0;
        for (self.parents.items, 0..) |parent, idx| {
            if (parent == idx) count += 1;
        }
        return count;
    }

    /// Number of distinct canonical e-nodes (valid after a rebuild).
    pub fn eNodeCount(self: *const EGraph) usize {
        return self.memo.count();
    }

    /// Union two classes, recording the justification. Returns false when
    /// they were already one class (no edge recorded).
    pub fn merge(
        self: *EGraph,
        a: EClassId,
        b: EClassId,
        just: Justification,
    ) !bool {
        const root_a = self.find(a);
        const root_b = self.find(b);
        if (root_a == root_b) {
            try self.recordAltEdge(just);
            return false;
        }
        self.parents.items[root_a] = root_b;
        try self.absorbed.append(self.allocator, root_a);
        if (self.class_list_keys.fetchRemove(root_a)) |kv| {
            const gop = try self.class_list_keys.getOrPut(self.allocator, root_b);
            if (!gop.found_existing) {
                gop.value_ptr.* = kv.value;
            } else {
                var big = kv.value;
                var small = gop.value_ptr.*;
                if (big.items.len < small.items.len) std.mem.swap(std.ArrayListUnmanaged(u64), &big, &small);
                try big.appendSlice(self.allocator, small.items);
                gop.value_ptr.* = big;
            }
        }
        {
            // Splice the two circles of class members into one.
            const a_node = self.class_node.items[root_a];
            const b_node = self.class_node.items[root_b];
            const next = self.ring_next.items;
            const tmp = next[a_node];
            next[a_node] = next[b_node];
            next[b_node] = tmp;
        }
        scan_cache.touch(self, root_a);
        scan_cache.touch(self, root_b);
        self.budget_fixpoint = false;
        if (self.class_kinds.fetchRemove(root_a)) |kv| {
            const gop = try self.class_kinds.getOrPut(self.allocator, root_b);
            if (!gop.found_existing) gop.value_ptr.* = .{};
            if (kv.value.atomic) gop.value_ptr.atomic = true;
            for (kv.value.heads.items) |head| {
                if (std.mem.indexOfScalar(
                    u32,
                    gop.value_ptr.heads.items,
                    head,
                ) == null) {
                    try gop.value_ptr.heads.append(self.allocator, head);
                }
            }
        }
        // The joined class may hold heads one side lacked.
        scan_cache.touchClassLists(self, root_b);
        // Proven-ness is a class property: carry the absorbed root's
        // fact to the new root (older fact wins a collision).
        if (self.proven.fetchRemove(root_a)) |kv| {
            const gop = try self.proven.getOrPut(self.allocator, root_b);
            if (!gop.found_existing or kv.value < gop.value_ptr.*) {
                gop.value_ptr.* = kv.value;
            }
        }
        const age = self.tick();
        try self.unions.append(self.allocator, .{
            .a = a,
            .b = b,
            .just = just,
        });
        const ends = justEndpoints(just);
        self.reRootExplanation(ends.a);
        self.expl_parent.items[ends.a] = .{
            .to = ends.b,
            .just = just,
            .forward = true,
            .age = age,
        };
        return true;
    }

    /// Keep one alternate edge per endpoint node-pair (first wins).
    fn recordAltEdge(self: *EGraph, just: Justification) !void {
        const ends = justEndpoints(just);
        if (ends.a == ends.b) return;
        const key = nodePairKey(ends.a, ends.b);
        const gop = try self.alt_seen.getOrPut(self.allocator, key);
        if (gop.found_existing) return;
        try self.alt_edges.append(self.allocator, .{
            .just = just,
            .age = self.clock,
        });
    }

    /// The date of what is being recorded now; the next gets a later one.
    fn tick(self: *EGraph) u32 {
        defer self.clock += 1;
        return self.clock;
    }

    /// Reverse the explanation-forest parent chain above `node` so it
    /// becomes the root of its tree (justifications flip direction).
    fn reRootExplanation(self: *EGraph, node: ENodeId) void {
        var current = node;
        var carried: ?ExplEdge = null;
        while (true) {
            const outgoing = self.expl_parent.items[current];
            self.expl_parent.items[current] = carried;
            const edge = outgoing orelse break;
            carried = .{
                .to = current,
                .just = edge.just,
                .forward = !edge.forward,
                .age = edge.age,
            };
            current = edge.to;
        }
    }

    /// Deferred congruence repair: re-canonicalize every stored node until
    /// fixpoint, unioning nodes that collapse to the same canonical shape
    /// when the congruence gate allows it. Reuses existing class ids
    /// (never makesets). Returns true when any union happened.
    ///
    /// Stable-shape invariant: a stored bag node's member MULTISET never
    /// changes after insert (member ids only move within their class and
    /// re-sort). When a member class acquires a same-head bag, the spliced
    /// canonical form is minted as a twin node in the same class, linked
    /// by a `.splice` explanation edge — explanation edges reference nodes
    /// recorded at union time, and re-splicing them in place would erase
    /// the shapes those edges render against.
    pub fn rebuild(self: *EGraph) !bool {
        // Valid again only once the passes complete.
        self.rebuilt_valid = false;
        var any = false;
        // Rebuild re-canonicalizes every node every pass; on large bag
        // graphs the member arrays are the dominant allocation, and most
        // nodes are already canonical. Canonicalize into a reusable
        // scratch arena and copy into the egraph arena only when the
        // canonical form actually changed.
        var scratch_state = ArenaAllocator.init(
            std.heap.page_allocator,
        );
        defer scratch_state.deinit();
        const scratch = scratch_state.allocator();
        while (true) {
            var changed = false;
            self.memo.clearRetainingCapacity();
            self.dup_groups.clearRetainingCapacity();
            _ = scratch_state.reset(.retain_capacity);
            try bag_index.refresh(self, scratch, null);
            var mints: std.ArrayListUnmanaged(PendingTwin) = .empty;
            var images: std.AutoHashMapUnmanaged(u64, ENodeId) = .{};
            for (self.nodes.items, 0..) |*stored, idx| {
                stored.class = self.find(stored.class);
                switch (stored.node) {
                    .bag => {
                        // Stored bag shapes are stable: find-update and
                        // re-sort only. When the full expansion view says
                        // a member class denotes a same-head bag, the
                        // flat form is minted as a twin instead.
                        try self.recanonicalizeBag(stored, scratch);
                        if (self.splice_twin.get(@intCast(idx)) == null and
                            !self.splice_capped_nodes.contains(
                                @intCast(idx),
                            ) and
                            self.bagMayExpand(stored.node.bag, stored.class))
                        {
                            // A capped expansion mints no twin: the flat
                            // form this node's congruent joins need would
                            // be over-budget, so the joins are skipped
                            // and the trip weakens any forced negative.
                            if (self.fullSplice(
                                stored.node.bag.term_id,
                                stored.node.bag.members,
                                stored.class,
                                scratch,
                            )) |full| {
                                if (full.bag.members.len !=
                                    stored.node.bag.members.len)
                                {
                                    try mints.append(scratch, .{
                                        .from = @intCast(idx),
                                        .flat = full,
                                        .just = try self.buildSpliceJust(
                                            @intCast(idx),
                                            &self.bag_node_index,
                                            stored.class,
                                            scratch,
                                        ),
                                    });
                                }
                            } else |err| switch (err) {
                                error.SpliceCapped => {
                                    self.ac_match_capped_total += 1;
                                    try self.splice_capped_nodes.put(
                                        self.allocator,
                                        @intCast(idx),
                                        {},
                                    );
                                },
                                error.OutOfMemory => {
                                    return error.OutOfMemory;
                                },
                            }
                        }
                    },
                    else => {
                        const canon = try self.canonicalizeOrCap(
                            stored.node,
                            stored.class,
                            scratch,
                        );
                        if (!nodeEql(canon, stored.node)) {
                            stored.node = try self.ownNode(canon);
                            scan_cache.touch(self, stored.class);
                        }
                    },
                }
                if (try self.joinImaged(@intCast(idx), &images, scratch)) {
                    // The join moved this node's argument class: its
                    // shape is settled by the next pass.
                    changed = true;
                    any = true;
                }
                const gop = try self.memo.getOrPut(
                    self.allocator,
                    stored.node,
                );
                if (!gop.found_existing) {
                    gop.value_ptr.* = @intCast(idx);
                    continue;
                }
                try self.noteDuplicate(gop.value_ptr.*, @intCast(idx));
                const other = self.nodes.items[gop.value_ptr.*];
                const other_class = self.find(other.class);
                if (other_class == stored.class) {
                    // Same-class duplicate shapes never union, but the
                    // congruent-twin link is an extraction detour around
                    // circular tree paths in self-containing classes.
                    if (self.congruenceAllowed(stored.node)) {
                        try self.recordAltEdge(.{ .congruence = .{
                            .left = gop.value_ptr.*,
                            .right = @intCast(idx),
                        } });
                    }
                    continue;
                }
                if (!self.congruenceAllowed(stored.node)) continue;
                _ = try self.merge(other_class, stored.class, .{
                    .congruence = .{
                        .left = gop.value_ptr.*,
                        .right = @intCast(idx),
                    },
                });
                changed = true;
                any = true;
            }
            for (mints.items) |mint| {
                try self.mintSpliceTwin(mint);
                changed = true;
            }
            if (!changed) break;
        }
        self.rebuilt_valid = true;
        self.rebuilt_mark = self.mark();
        return any;
    }

    /// `rebuild` for a graph the last rebuild left rebuilt and that has
    /// since only gained nodes and unions: the same passes, unions,
    /// alternate edges and twins in the same order, visiting only the
    /// nodes whose visit can do anything. A full pass visits every node in
    /// id order, and a visit is idle unless
    ///   - the node is new, or its shape changes (a child or member class
    ///     was absorbed since its last visit);
    ///   - it is a bag without a twin and a member class gained a
    ///     `bag_node_index` key at this pass's refresh (its splice may now
    ///     expand);
    ///   - the lowest node holding its shape changed (the memo hit it
    ///     collides with), or it was the later side of a union last pass
    ///     (that collision now records its alternate edge).
    /// Those nodes are visited in id order; a union reaches the parents of
    /// the absorbed class exactly as the full pass's in-place find
    /// updates do — later ones this pass, earlier ones the next. Graphs
    /// with image heads take the full rebuild.
    fn rebuildIncremental(self: *EGraph) !bool {
        // The parent index must list every node the last rebuild saw.
        if (!self.rebuilt_valid or self.image_heads.count() != 0 or
            self.parent_index_mark.nodes < self.rebuilt_mark.nodes)
        {
            return self.rebuild();
        }
        // The parent lists read below cover every union since the last
        // rebuild (see the absorbed-log walk).
        std.debug.assert(self.parent_index_mark.absorbed >= self.rebuilt_mark.absorbed);
        self.rebuilt_valid = false;
        var any = false;
        var scratch_state = ArenaAllocator.init(std.heap.page_allocator);
        defer scratch_state.deinit();
        var carry_state = ArenaAllocator.init(std.heap.page_allocator);
        defer carry_state.deinit();
        const carry = carry_state.allocator();
        var next: std.ArrayListUnmanaged(ENodeId) = .empty;
        // Parents of the classes absorbed since the last rebuild (a list
        // the parent index already moved falls back to the joined class's
        // list), and the nodes added since.
        for (
            self.absorbed.items[self.rebuilt_mark.absorbed..],
            self.rebuilt_mark.absorbed..,
        ) |gone, at| {
            const list = if (at >= self.parent_index_mark.absorbed)
                self.parent_index.get(gone)
            else
                self.parent_index.get(self.find(gone));
            if (list) |l| {
                try next.appendSlice(carry, l.items);
                try self.bag_dirty_nodes.appendSlice(self.allocator, l.items);
            }
        }
        for (self.rebuilt_mark.nodes..self.nodes.items.len) |node_id| {
            try next.append(carry, @intCast(node_id));
        }
        while (true) {
            var changed = false;
            _ = scratch_state.reset(.retain_capacity);
            const scratch = scratch_state.allocator();
            try self.parentIndexCatchUp();
            var new_keys: std.ArrayListUnmanaged(u64) = .empty;
            try bag_index.refreshIncremental(self, scratch, &new_keys);
            const n = self.nodes.items.len;
            var ps = PassState{
                .pending = try std.DynamicBitSetUnmanaged.initEmpty(scratch, n),
                .next = &next,
                .next_alloc = carry,
            };
            const seeds = try scratch.dupe(ENodeId, next.items);
            next.clearRetainingCapacity();
            for (seeds) |id| try ps.activate(id);
            for (new_keys.items) |key| {
                const head: u32 = @intCast(key >> 32);
                const list = self.parent_index.get(@truncate(key)) orelse continue;
                for (list.items) |id| {
                    const node = self.nodes.items[id].node;
                    if (node != .bag or node.bag.term_id != head) continue;
                    if (self.splice_twin.get(id) != null) continue;
                    if (self.splice_capped_nodes.contains(id)) continue;
                    try ps.activate(id);
                }
            }
            var mints: std.ArrayListUnmanaged(PendingTwin) = .empty;
            var from: usize = 0;
            while (ps.nextPending(from)) |idx| {
                ps.pos = @intCast(idx);
                from = idx + 1;
                if (try self.visitIncremental(@intCast(idx), &ps, &mints, scratch)) {
                    changed = true;
                    any = true;
                }
            }
            for (mints.items) |mint| {
                try self.mintSpliceTwin(mint);
                try next.append(carry, @intCast(self.nodes.items.len - 1));
                changed = true;
            }
            if (!changed) break;
        }
        for (self.nodes.items) |*stored| stored.class = self.find(stored.class);
        self.rebuilt_valid = true;
        self.rebuilt_mark = self.mark();
        return any;
    }

    /// The nodes one incremental rebuild pass still has to visit.
    const PassState = struct {
        pending: std.DynamicBitSetUnmanaged,
        next: *std.ArrayListUnmanaged(ENodeId),
        next_alloc: std.mem.Allocator,
        /// The node being visited; a node at or before it waits for the
        /// next pass, as the full pass would only reach it then.
        pos: ?ENodeId = null,

        fn activate(ps: *PassState, id: ENodeId) !void {
            if (ps.pos) |at| {
                if (id <= at) {
                    try ps.next.append(ps.next_alloc, id);
                    return;
                }
            }
            if (id < ps.pending.bit_length) ps.pending.set(id);
        }

        fn nextPending(ps: *const PassState, from: usize) ?usize {
            const Mask = std.DynamicBitSetUnmanaged.MaskInt;
            const bits = @bitSizeOf(Mask);
            if (from >= ps.pending.bit_length) return null;
            var word = from / bits;
            const words = (ps.pending.bit_length + bits - 1) / bits;
            var mask: Mask = ps.pending.masks[word] & (~@as(Mask, 0) << @intCast(from % bits));
            while (true) {
                if (mask != 0) return word * bits + @ctz(mask);
                word += 1;
                if (word >= words) return null;
                mask = ps.pending.masks[word];
            }
        }
    };

    /// One node's visit of an incremental rebuild pass: the full pass's
    /// loop body, with the memo kept across passes (`memo` names the
    /// lowest holder of each shape, `dup_groups` every holder of a shared
    /// one). True when a union happened.
    fn visitIncremental(
        self: *EGraph,
        idx: ENodeId,
        ps: *PassState,
        mints: *std.ArrayListUnmanaged(PendingTwin),
        scratch: std.mem.Allocator,
    ) !bool {
        const stored = &self.nodes.items[idx];
        stored.class = self.find(stored.class);
        const old = stored.node;
        switch (stored.node) {
            .bag => {
                try self.recanonicalizeBag(stored, scratch);
                if (self.splice_twin.get(idx) == null and
                    !self.splice_capped_nodes.contains(idx) and
                    self.bagMayExpand(stored.node.bag, stored.class))
                {
                    if (self.fullSplice(
                        stored.node.bag.term_id,
                        stored.node.bag.members,
                        stored.class,
                        scratch,
                    )) |full| {
                        if (full.bag.members.len != stored.node.bag.members.len) {
                            try mints.append(scratch, .{
                                .from = idx,
                                .flat = full,
                                .just = try self.buildSpliceJust(
                                    idx,
                                    &self.bag_node_index,
                                    stored.class,
                                    scratch,
                                ),
                            });
                        }
                    } else |err| switch (err) {
                        error.SpliceCapped => {
                            self.ac_match_capped_total += 1;
                            try self.splice_capped_nodes.put(self.allocator, idx, {});
                        },
                        error.OutOfMemory => return error.OutOfMemory,
                    }
                }
            },
            else => {
                const canon = try self.canonicalizeOrCap(stored.node, stored.class, scratch);
                if (!nodeEql(canon, stored.node)) {
                    stored.node = try self.ownNode(canon);
                    scan_cache.touch(self, stored.class);
                }
            },
        }
        const node = self.nodes.items[idx].node;
        if (!nodeEql(old, node) or !self.holdsShape(node, idx)) {
            try self.dropHolder(old, idx, ps);
            try self.addHolder(node, idx, ps);
        }
        const other_id = self.lowestHolderBelow(node, idx) orelse return false;
        const class = self.nodes.items[idx].class;
        const other_class = self.find(self.nodes.items[other_id].class);
        if (other_class == class) {
            if (self.congruenceAllowed(node)) {
                try self.recordAltEdge(.{ .congruence = .{
                    .left = other_id,
                    .right = idx,
                } });
            }
            return false;
        }
        if (!self.congruenceAllowed(node)) return false;
        const absorbed_before = self.absorbed.items.len;
        _ = try self.merge(other_class, class, .{ .congruence = .{
            .left = other_id,
            .right = idx,
        } });
        try ps.next.append(ps.next_alloc, idx);
        for (self.absorbed.items[absorbed_before..]) |gone| {
            const list = self.parent_index.get(gone) orelse continue;
            for (list.items) |id| try ps.activate(id);
            try self.bag_dirty_nodes.appendSlice(self.allocator, list.items);
        }
        try self.parentIndexCatchUp();
        return true;
    }

    fn holdsShape(self: *const EGraph, shape: ENode, idx: ENodeId) bool {
        if (self.dup_groups.get(shape)) |group| {
            return std.mem.indexOfScalar(ENodeId, group.items, idx) != null;
        }
        return self.memo.get(shape) == idx;
    }

    /// The full pass's memo hit at `idx`: the lowest holder of `shape`
    /// below it.
    fn lowestHolderBelow(self: *const EGraph, shape: ENode, idx: ENodeId) ?ENodeId {
        const lowest = if (self.dup_groups.get(shape)) |group|
            group.items[0]
        else
            self.memo.get(shape) orelse return null;
        return if (lowest < idx) lowest else null;
    }

    fn dropHolder(self: *EGraph, shape: ENode, idx: ENodeId, ps: *PassState) !void {
        if (self.dup_groups.getPtr(shape)) |group| {
            const at = std.mem.indexOfScalar(ENodeId, group.items, idx) orelse return;
            _ = group.orderedRemove(at);
            if (at == 0) {
                // The rest now meet a new lowest holder.
                self.memo.getPtr(shape).?.* = group.items[0];
                for (group.items) |id| try ps.activate(id);
            }
            if (group.items.len == 1) _ = self.dup_groups.swapRemove(shape);
            return;
        }
        if (self.memo.get(shape) == idx) _ = self.memo.swapRemove(shape);
    }

    fn addHolder(self: *EGraph, shape: ENode, idx: ENodeId, ps: *PassState) !void {
        const gop = try self.memo.getOrPut(self.allocator, shape);
        if (!gop.found_existing) {
            gop.value_ptr.* = idx;
            return;
        }
        const lowest = gop.value_ptr.*;
        if (lowest == idx) return;
        const group = try self.dup_groups.getOrPut(self.allocator, shape);
        if (!group.found_existing) {
            group.value_ptr.* = .empty;
            try group.value_ptr.append(self.allocator, lowest);
        }
        const list = group.value_ptr;
        var at: usize = 0;
        while (at < list.items.len and list.items[at] < idx) : (at += 1) {}
        if (at < list.items.len and list.items[at] == idx) return;
        try list.insert(self.allocator, at, idx);
        if (idx < lowest) {
            // Every other holder now meets this node first.
            gop.value_ptr.* = idx;
            for (list.items) |id| if (id != idx) try ps.activate(id);
        }
    }

    /// A stored bag's shape after find-update and re-sort (members only
    /// move within their class, so the multiset is stable); the common
    /// case, members already roots in order, allocates nothing.
    fn recanonicalizeBag(
        self: *EGraph,
        stored: *StoredNode,
        scratch: std.mem.Allocator,
    ) !void {
        const members = stored.node.bag.members;
        var canonical = true;
        for (members, 0..) |member, k| {
            if (self.parents.items[member] != member or
                (k > 0 and members[k - 1] > member))
            {
                canonical = false;
                break;
            }
        }
        if (canonical) return;
        const nosplice = try self.sortMembersOnly(stored.node.bag, scratch);
        if (!nodeEql(nosplice, stored.node)) {
            stored.node = try self.ownNode(nosplice);
            scan_cache.touch(self, stored.class);
        }
    }

    /// Whether the full-view splice of a stored bag can differ from the
    /// bag itself: some member other than the bag's own class denotes a
    /// same-head bag in `bag_node_index`, or the member count alone
    /// reaches the splice cap. Otherwise `fullSplice` would return the
    /// members unchanged and mint no twin.
    fn bagMayExpand(self: *const EGraph, bag: ENode.Bag, class: EClassId) bool {
        if (bag.members.len > max_splice_members) return true;
        const self_root = self.find(class);
        for (bag.members) |member| {
            const root = self.find(member);
            if (root == self_root) continue;
            if (self.bag_node_index.contains(bagKey(bag.term_id, root))) return true;
        }
        return false;
    }

    /// Record that `later` holds the shape `first` (the memo's node)
    /// holds; both ascend, so groups stay sorted.
    fn noteDuplicate(self: *EGraph, first: ENodeId, later: ENodeId) !void {
        const gop = try self.dup_groups.getOrPut(
            self.allocator,
            self.nodes.items[first].node,
        );
        if (!gop.found_existing) {
            gop.value_ptr.* = .empty;
            try gop.value_ptr.append(self.allocator, first);
        }
        try gop.value_ptr.append(self.allocator, later);
    }

    /// Join the argument of the image node `idx` with that of the first
    /// image node this pass saw under the same head in the same class
    /// (`seen`, by head and class root). True when a union happened. A
    /// key goes stale when its class is absorbed mid-pass; the pair it
    /// would have found meets in the next pass, which every union forces.
    fn joinImaged(
        self: *EGraph,
        idx: ENodeId,
        seen: *std.AutoHashMapUnmanaged(u64, ENodeId),
        scratch: std.mem.Allocator,
    ) !bool {
        if (self.image_heads.count() == 0) return false;
        const stored = self.nodes.items[idx];
        const head = switch (stored.node) {
            .app => |app| app.term_id,
            .leaf, .bag => return false,
        };
        if (!self.image_heads.contains(head)) return false;
        const arg = self.imageArg(idx) orelse return false;
        const gop = try seen.getOrPut(
            scratch,
            (@as(u64, head) << 32) | stored.class,
        );
        if (!gop.found_existing) {
            gop.value_ptr.* = idx;
            return false;
        }
        const other = gop.value_ptr.*;
        const other_arg = self.imageArg(other) orelse return false;
        if (self.find(other_arg) == self.find(arg)) return false;
        return try self.merge(other_arg, arg, .{ .image = .{
            .left = other,
            .right = idx,
            .left_arg = self.class_node.items[other_arg],
            .right_arg = self.class_node.items[arg],
            .fired_at = self.clock,
        } });
    }

    /// The class a node of one class argument was built over.
    pub fn imageArg(self: *const EGraph, idx: ENodeId) ?EClassId {
        const born = switch (self.nodes.items[idx].born) {
            .app => |app| app,
            .leaf, .bag => return null,
        };
        if (born.children.len != 1) return null;
        return switch (born.children[0]) {
            .class => |class| class,
            .bound => null,
        };
    }

    /// The node kinds one class holds: `atomic` when it has a leaf or a
    /// plain application; `heads` lists the distinct term ids of its
    /// applications and bags (an application's head never coincides with
    /// a bag's — AC heads intern as bags — so a head other than a given
    /// bag head is structure that bag's flat form would dissolve).
    pub const ClassKinds = struct {
        atomic: bool = false,
        heads: std.ArrayListUnmanaged(u32) = .empty,
    };

    fn noteNodeKind(
        self: *EGraph,
        root: EClassId,
        node: ENode,
    ) !void {
        const gop = try self.class_kinds.getOrPut(self.allocator, root);
        if (!gop.found_existing) gop.value_ptr.* = .{};
        const was_atomic = gop.value_ptr.atomic;
        const head: ?u32 = switch (node) {
            .leaf => null,
            .app => |app| app.term_id,
            .bag => |bag| bag.term_id,
        };
        if (node != .bag) gop.value_ptr.atomic = true;
        var grew = !was_atomic and gop.value_ptr.atomic;
        if (head) |h| if (std.mem.indexOfScalar(
            u32,
            gop.value_ptr.heads.items,
            h,
        ) == null) {
            try gop.value_ptr.heads.append(self.allocator, h);
            grew = true;
        };
        if (grew and gop.found_existing) {
            try self.kinds_changed.append(self.allocator, root);
        }
    }

    const PendingTwin = struct {
        from: ENodeId,
        /// Scratch-backed fully spliced shape.
        flat: ENode,
        /// Fully arena-backed justification (snapshots taken at detection
        /// time, before later merges in the same pass move any finds).
        just: Justification,
    };

    /// Find-update and re-sort a bag's members without splicing: the
    /// stable stored shape of a node whose spliced form lives in a twin.
    fn sortMembersOnly(
        self: *const EGraph,
        bag: ENode.Bag,
        alloc: std.mem.Allocator,
    ) !ENode {
        const members = try alloc.dupe(EClassId, bag.members);
        for (members) |*member| member.* = self.find(member.*);
        std.mem.sort(EClassId, members, {}, std.sort.asc(EClassId));
        return .{ .bag = .{ .term_id = bag.term_id, .members = members } };
    }

    /// Record the splice justification for `from` against `index` — the
    /// same view the splice being justified ran over (the full view for
    /// rebuild twins, the canonical one for intern-time twins) — seeding
    /// the cycle guard with `self_class` exactly as that splice did. All
    /// slices land in the egraph arena (the justification outlives the
    /// pass).
    fn buildSpliceJust(
        self: *EGraph,
        from: ENodeId,
        index: *const std.AutoArrayHashMapUnmanaged(u64, ENodeId),
        self_class: ?EClassId,
        scratch: std.mem.Allocator,
    ) !Justification {
        const bag = self.nodes.items[from].node.bag;
        var visited: std.ArrayListUnmanaged(EClassId) = .empty;
        if (self_class) |class| {
            try visited.append(scratch, self.find(class));
        }
        const members = try self.allocator.alloc(
            EClassId,
            bag.members.len,
        );
        const expansion = try self.allocator.alloc(
            ?*const SpliceExpansion,
            bag.members.len,
        );
        for (bag.members, 0..) |member, idx| {
            members[idx] = self.find(member);
            expansion[idx] = try self.buildSpliceExpansion(
                index,
                bag.term_id,
                members[idx],
                &visited,
                scratch,
            );
        }
        return .{
            .splice = .{
                .from = from,
                .to = undefined, // patched by mintSpliceTwin
                .members = members,
                .expansion = expansion,
            },
        };
    }

    /// Mirror of the full-view splice recursion, recording the expansion
    /// tree instead of the flat list. Null exactly where the expansion
    /// keeps the class atomic (no same-head bag, or the cycle guard).
    fn buildSpliceExpansion(
        self: *EGraph,
        index: *const std.AutoArrayHashMapUnmanaged(u64, ENodeId),
        term_id: u32,
        root: EClassId,
        visited: *std.ArrayListUnmanaged(EClassId),
        scratch: std.mem.Allocator,
    ) error{OutOfMemory}!?*const SpliceExpansion {
        const bag_node = index.get(bagKey(term_id, root)) orelse return null;
        if (std.mem.indexOfScalar(
            EClassId,
            visited.items,
            root,
        ) != null) return null;
        try visited.append(scratch, root);
        defer _ = visited.pop();
        const sub = self.nodes.items[bag_node].node.bag;
        const members = try self.allocator.alloc(
            EClassId,
            sub.members.len,
        );
        const entries = try self.allocator.alloc(
            ?*const SpliceExpansion,
            sub.members.len,
        );
        for (sub.members, 0..) |member, idx| {
            members[idx] = self.find(member);
            entries[idx] = try self.buildSpliceExpansion(
                index,
                term_id,
                members[idx],
                visited,
                scratch,
            );
        }
        const exp = try self.allocator.create(SpliceExpansion);
        exp.* = .{
            .node = bag_node,
            .members = members,
            .entries = entries,
        };
        return exp;
    }

    /// Append the flat twin node into `from`'s class and hang the splice
    /// edge off it (a fresh node is a leaf of the explanation forest, so
    /// no re-rooting is needed). The twin enters the memo on the next
    /// rebuild pass, where a shape collision with another class merges
    /// through the ordinary congruence path.
    fn mintSpliceTwin(self: *EGraph, mint: PendingTwin) !void {
        var just = mint.just;
        const node_id: ENodeId = @intCast(self.nodes.items.len);
        just.splice.to = node_id;
        const flat = try self.ownNode(mint.flat);
        try self.nodes.append(self.allocator, .{
            .node = flat,
            .class = self.find(self.nodes.items[mint.from].class),
            .born = flat,
            .built = self.clock,
        });
        try self.expl_parent.append(self.allocator, .{
            .to = mint.from,
            .just = just,
            // Semantic direction (from -> to) runs parent -> child along
            // this link, so the child -> parent traversal is reversed.
            .forward = false,
            .age = self.tick(),
        });
        try bag_index.ringInsert(self, node_id, self.nodes.items[node_id].class);
        try self.splice_twin.put(self.allocator, mint.from, node_id);
        try self.twin_of.put(self.allocator, node_id, mint.from);
    }

    fn addParent(self: *EGraph, class: EClassId, node: ENodeId) !void {
        const gop = try self.parent_index.getOrPut(self.allocator, self.find(class));
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        const list = gop.value_ptr;
        if (list.items.len != 0 and list.items[list.items.len - 1] == node) return;
        try list.append(self.allocator, node);
    }

    fn parentIndexCatchUp(self: *EGraph) !void {
        for (self.absorbed.items[self.parent_index_mark.absorbed..]) |gone| {
            const kv = self.parent_index.fetchRemove(gone) orelse continue;
            const gop = try self.parent_index.getOrPut(self.allocator, self.find(gone));
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.appendSlice(self.allocator, kv.value.items);
        }
        for (self.parent_index_mark.nodes..self.nodes.items.len) |node_id| {
            switch (self.nodes.items[node_id].node) {
                .leaf => {},
                .app => |app| for (app.children) |child| switch (child) {
                    .class => |c| try self.addParent(c, @intCast(node_id)),
                    .bound => {},
                },
                .bag => |bag| for (bag.members) |member| {
                    try self.addParent(member, @intCast(node_id));
                },
            }
        }
        self.parent_index_mark = self.mark();
    }

    /// Bring `fold_sizes` to the `computeFoldSizes` table of the
    /// current graph: since the last catch-up the graph only grew (nodes)
    /// and joined (unions), so sizes only fell, and relaxing from the
    /// change reaches the same least fixpoint the full table computes.
    fn foldSizesCatchUp(self: *EGraph, scratch: std.mem.Allocator) !void {
        try self.parentIndexCatchUp();
        var work: std.ArrayListUnmanaged(ENodeId) = .empty;
        for (self.absorbed.items[self.fold_sizes_mark.absorbed..]) |gone| {
            const into = self.find(gone);
            if (self.fold_sizes.fetchRemove(gone)) |kv| {
                const gop = try self.fold_sizes.getOrPut(self.allocator, into);
                if (!gop.found_existing or kv.value < gop.value_ptr.*) {
                    gop.value_ptr.* = kv.value;
                }
            }
            if (self.parent_index.get(into)) |list| {
                try work.appendSlice(scratch, list.items);
            }
        }
        for (self.fold_sizes_mark.nodes..self.nodes.items.len) |node_id| {
            try work.append(scratch, @intCast(node_id));
        }
        self.fold_sizes_mark = self.mark();
        relax: while (work.pop()) |node_id| {
            const stored = self.nodes.items[node_id];
            var cost: usize = 1;
            switch (stored.node) {
                .leaf => {},
                .app => |app| for (app.children) |child| switch (child) {
                    .bound => cost +|= 1,
                    .class => |c| {
                        cost +|= self.fold_sizes.get(self.find(c)) orelse
                            continue :relax;
                    },
                },
                .bag => |bag| for (bag.members) |member| {
                    cost +|= self.fold_sizes.get(self.find(member)) orelse
                        continue :relax;
                },
            }
            const root = self.find(stored.class);
            const gop = try self.fold_sizes.getOrPut(self.allocator, root);
            if (gop.found_existing and cost >= gop.value_ptr.*) continue;
            gop.value_ptr.* = cost;
            if (self.parent_index.get(root)) |list| {
                try work.appendSlice(scratch, list.items);
            }
        }
    }

    /// The oldest node of `node`'s splice-twin component (see `twin_of`).
    fn twinRoot(self: *const EGraph, node: ENodeId) ENodeId {
        var current = node;
        while (self.twin_of.get(current)) |older| current = older;
        return current;
    }

    pub fn classHasOtherHead(kinds: ClassKinds, term_id: u32) bool {
        for (kinds.heads.items) |head| {
            if (head != term_id) return true;
        }
        return false;
    }

    /// Equality saturation: batched match-then-instantiate per iteration,
    /// rebuild after each batch, until a fixpoint (no new node, no
    /// effective union) or a cap. Deterministic: node order, rule order,
    /// and class-member order are all insertion-ordered.
    pub fn saturate(
        self: *EGraph,
        rules: []const Rule,
        opts: SaturateOptions,
    ) !SaturateStats {
        var stats = SaturateStats{ .outcome = .iteration_capped };
        const capped_start = self.ac_match_capped_total;
        const cyclic_start = self.ac_cyclic_dropped_total;
        const pairs_start = self.alpha_pairs_compared_total;
        var has_compute = false;
        var has_alpha = false;
        for (rules) |rule| {
            if (rule.compute) has_compute = true;
            if (rule.alpha) has_alpha = true;
        }
        // Match-phase scratch: pattern pairs, substitution probes, and
        // candidate lists are garbage the moment one (node, rule) match
        // call returns. Left in the egraph arena they accumulate to
        // budget x (nodes x rules) allocations per iteration — gigabytes
        // on dense workloads — so they live in a reusable arena instead.
        // Escaping values (solution substs, extensions, sub-bag member
        // arrays) stay on `self.allocator`.
        var scratch_state = ArenaAllocator.init(
            std.heap.page_allocator,
        );
        defer scratch_state.deinit();
        const dedup = &self.match_dedup;
        // Quiet records hold for one rule list and per-call budget.
        {
            const inc = &self.scans;
            const same_rules = inc.rules.len == rules.len and for (inc.rules, rules) |a, b| {
                if (!std.meta.eql(a, b)) break false;
            } else true;
            if (!same_rules or inc.match_budget != opts.ac_match_budget) {
                inc.rules = try self.allocator.dupe(Rule, rules);
                inc.match_budget = opts.ac_match_budget;
                @memset(inc.quiet.items, null);
                @memset(inc.quiet_collect.items, null);
                inc.watchers.clearRetainingCapacity();
                inc.list_watchers.clearRetainingCapacity();
            }
        }
        var collect_arena = ArenaAllocator.init(std.heap.page_allocator);
        defer collect_arena.deinit();
        _ = try self.rebuild();
        while (stats.iterations < opts.max_iterations) {
            if (self.budget_fixpoint) {
                stats.outcome = .budget_fixpoint;
                return self.finishStats(stats, capped_start, cyclic_start, pairs_start);
            }
            stats.iterations += 1;
            dedup.iter.clearRetainingCapacity();
            const applied_before = dedup.applied.count();
            const nodes_before = self.nodes.items.len;

            var changed = false;
            var iter_capped = false;
            // `@compute` rules fold first: the directed pass consumes the
            // computation before the general loop's undirected matching
            // can breed its regroupings.
            if (has_compute) {
                const fold = try self.foldCompute(
                    rules,
                    opts,
                    dedup,
                    &collect_arena,
                    &scratch_state,
                    &stats,
                );
                if (fold.node_capped) {
                    _ = try self.rebuild();
                    stats.outcome = .node_capped;
                    return self.finishStats(stats, capped_start, cyclic_start, pairs_start);
                }
                if (fold.capped) iter_capped = true;
                if (fold.changed) changed = true;
                dedup.iter.clearRetainingCapacity();
            }
            try self.buildClassIndex();

            var matches: std.ArrayListUnmanaged(Match) = .empty;
            var iter_steps: usize = opts.ac_iter_step_budget;
            const matched_nodes = self.nodes.items.len;
            // Alpha scheduler first: it creates no nodes, only retained
            // matches. It draws from its OWN step pool (sized like the
            // general one) so heavy pairing scans can never starve the
            // ordinary rule loop of its whole iteration budget; a trip
            // still marks the iteration capped, keeping fixpoint claims
            // honest.
            if (has_alpha) {
                var alpha_steps: usize = opts.ac_iter_step_budget;
                _ = scratch_state.reset(.retain_capacity);
                try alpha_mod.collectAlphaMatches(
                    self,
                    rules,
                    opts,
                    &matches,
                    dedup,
                    &alpha_steps,
                    &iter_capped,
                    scratch_state.allocator(),
                );
            }
            collect: for (0..matched_nodes) |node_id| {
                // As in the fold scan: a node whose last collection added
                // nothing, with nothing it read touched since, would add
                // nothing again at the same cost — replay that cost.
                _ = collect_arena.reset(.retain_capacity);
                const node_scratch = collect_arena.allocator();
                const stored = self.nodes.items[node_id];
                var scan = try scan_cache.beginScan(self, &self.scans.quiet_collect, node_id, true, node_scratch);
                for (rules, 0..) |rule, rule_slot| {
                    if (rule.compute or rule.alpha) continue;
                    const pattern = rule.match_side.app;
                    switch (stored.node) {
                        .leaf => continue,
                        .app => |app| {
                            if (pattern.term_id != app.term_id) continue;
                            if (pattern.args.len != app.children.len) continue;
                        },
                        .bag => |bag| {
                            if (pattern.term_id != bag.term_id) continue;
                        },
                    }
                    const allotted = @min(
                        opts.ac_match_budget,
                        iter_steps,
                    );
                    if (allotted == 0) {
                        iter_capped = true;
                        self.ac_match_capped_total += 1;
                        break :collect;
                    }
                    if (try scan.replay(self, allotted, &iter_steps)) continue;
                    _ = scratch_state.reset(.retain_capacity);
                    _ = try scan.run(self, rule, rule_slot, &matches, dedup, scratch_state.allocator(), allotted, &iter_steps);
                }
                try scan.finish(self, &self.scans.quiet_collect);
                // Binder-subset matching materializes sub-bags via add();
                // hold that growth to the same node cap as the apply loop.
                if (self.nodes.items.len > opts.max_nodes) {
                    _ = try self.rebuild();
                    stats.outcome = .node_capped;
                    return self.finishStats(stats, capped_start, cyclic_start, pairs_start);
                }
                // Per-iteration retained-match budget: on a dense frontier
                // (AC bags, or AC-style laws enrolled as plain tree
                // rewrites) one unthrottled iteration can retain tens of
                // thousands of new-effect matches whose applied unions make
                // the NEXT frontier combinatorially worse. Stop collecting,
                // apply what we have, and let later iterations continue —
                // already-applied effects are deduped free, so every
                // iteration's budget goes to fresh unions.
                if (matches.items.len >= opts.ac_iter_match_budget) {
                    iter_capped = true;
                    self.ac_match_capped_total += 1;
                    break;
                }
            }

            var avoid_cache: AvoidCache = .{};
            for (matches.items) |m| {
                switch (try self.applyMatch(
                    rules,
                    m,
                    dedup,
                    &stats,
                    &avoid_cache,
                )) {
                    .merged => changed = true,
                    .noop,
                    .self_loop,
                    .dep_deferred,
                    .premise_deferred,
                    .instantiation_failed,
                    .regroup_deferred,
                    => {},
                }
                if (self.nodes.items.len > opts.max_nodes) {
                    _ = try self.rebuild();
                    stats.outcome = .node_capped;
                    return self.finishStats(stats, capped_start, cyclic_start, pairs_start);
                }
            }

            const grew = self.nodes.items.len != nodes_before;
            const congr_changed = try self.rebuild();
            // A capped collection pass is not a fixpoint claim: uncollected
            // matches may remain even when the collected ones all no-oped.
            if (!changed and !grew and !congr_changed and !iter_capped) {
                stats.outcome = .saturated;
                return self.finishStats(stats, capped_start, cyclic_start, pairs_start);
            }
            // Deterministic no-progress under a budget cap: nothing this
            // iteration changed — no union, no node, no congruence repair,
            // not even a newly recorded applied effect — yet collection
            // was capped. Collection is deterministic, so the next
            // iteration would re-enumerate the same capped frontier
            // bit-for-bit; stop instead of burning the remaining budget.
            if (!changed and !grew and !congr_changed and
                dedup.applied.count() == applied_before)
            {
                self.budget_fixpoint = true;
                stats.outcome = .budget_fixpoint;
                return self.finishStats(stats, capped_start, cyclic_start, pairs_start);
            }
        }
        return self.finishStats(stats, capped_start, cyclic_start, pairs_start);
    }

    fn finishStats(
        self: *const EGraph,
        stats: SaturateStats,
        capped_start: usize,
        cyclic_start: usize,
        pairs_start: usize,
    ) SaturateStats {
        var out = stats;
        out.ac_match_capped = self.ac_match_capped_total - capped_start;
        out.ac_cyclic_dropped = self.ac_cyclic_dropped_total - cyclic_start;
        out.alpha_filter_skips = self.alpha_filter_skips;
        out.alpha_pairs_compared =
            self.alpha_pairs_compared_total - pairs_start;
        return out;
    }

    const MatchApplyOutcome = enum {
        merged,
        noop,
        /// The (extension-wrapped) target interned to the matched node
        /// itself: bag canonicalization flattened the target's class
        /// through a same-head member — typically the pre-fire shape the
        /// class holds because an earlier fold put it there — so the
        /// union would unite a node with itself. Nothing was computed;
        /// the fold must not treat the redex as consumed. (The gate is a
        /// consequence of splicing through a designated same-head
        /// member: the wrapped target's canonical flat form can be the
        /// matched node's own shape — the pre-fire form the class already
        /// holds — so the union has nothing to add.)
        self_loop,
        dep_deferred,
        /// A conditional rule's premises did not all discharge.
        premise_deferred,
        instantiation_failed,
        /// The regrouped twin a sub-bag match anchors on already exists
        /// in ANOTHER class (interned there before the union that makes
        /// the two one). Not recorded; the next rebuild joins the classes
        /// through the twin's own flat form and the match is retried.
        regroup_deferred,
    };

    /// Apply one collected match: dep gate, target instantiation,
    /// extension rejoin, union, applied-ledger entry. Shared by the
    /// general apply loop and the fold scheduler so both record
    /// identical explanation edges and dedup state. The union holds after
    /// `merged`/`noop` (so identical-effect matches are dropped at
    /// collection from then on); dep-deferred, premise-deferred, and
    /// instantiation-failed matches are NOT recorded and stay eligible
    /// for retry. Node-cap policing stays with the callers.
    fn applyMatch(
        self: *EGraph,
        rules: []const Rule,
        m: Match,
        dedup: *MatchDedup,
        stats: *SaturateStats,
        avoid_cache: *AvoidCache,
    ) !MatchApplyOutcome {
        if (!try self.depGateAllows(
            rules[m.rule_slot],
            m.subst,
            avoid_cache,
        )) {
            stats.dep_deferred += 1;
            return .dep_deferred;
        }
        // Premises before the target: a deferred match must not mint the
        // target instance (it would count against the node cap and feed
        // congruence with an unlicensed term).
        const premises = (try self.dischargePremises(
            rules[m.rule_slot],
            m.subst,
        )) orelse {
            stats.premise_deferred += 1;
            return .premise_deferred;
        };
        const target = (try self.instantiate(
            rules[m.rule_slot].target_side,
            m.subst,
        )) orelse return .instantiation_failed;
        var to_class = target.class;
        var to_node = target.node;
        if (m.extension.len != 0) {
            // Extension semantics: the rewrite hit a sub-multiset of the
            // bag; the target rejoins the leftover members before the
            // union.
            const bag_term =
                self.nodes.items[m.root_node].node.bag.term_id;
            const members = try self.allocator.alloc(
                EClassId,
                m.extension.len + 1,
            );
            members[0] = target.class;
            @memcpy(members[1..], m.extension);
            const shape = ENode{ .bag = .{
                .term_id = bag_term,
                .members = members,
            } };
            to_class = try self.add(shape);
            to_node = (try self.lookupNode(shape)).?;
        }
        // A sub-bag match anchors on the regrouped twin: the node whose
        // member list shows the claimed classes as single members, which
        // is what the rule's match side was laid over.
        const anchor = if (m.subbags.len == 0)
            m.root_node
        else
            (try self.regroupTwin(m.root_node, m.subbags)) orelse {
                return .regroup_deferred;
            };
        // A bare-binder target with no extension is not built: its node
        // is the binding class's designated node, which can be the
        // matched node itself when the class already holds it (`x + 0`
        // after `add_zero` put `{x, 0}` in `x`'s class). That is not a
        // self-loop — the union already holds and the redex is reduced —
        // so it falls through to the no-op below and consumes the node.
        const target_built = m.extension.len != 0 or
            rules[m.rule_slot].target_side != .binder;
        if (!target_built) {
            // The instance says the matched term equals what it shows at
            // the binder. Any node of the binding's class may stand
            // there; the one the matched node was built over is the one
            // the instance can be read at with nothing else assumed.
            const born = self.bornBinding(
                anchor,
                rules[m.rule_slot].match_side,
                rules[m.rule_slot].target_side.binder,
                m.subst,
            ) orelse if (m.landing.len != 0)
                // Matched over a bag: the bag over the members the
                // binder took.
                try self.lookupNode(.{ .bag = .{
                    .term_id = self.nodes.items[m.root_node].node.bag.term_id,
                    .members = m.landing,
                } })
            else
                null;
            if (born) |shown| {
                const shown_class = self.nodes.items[shown].class;
                if (self.find(shown_class) == self.find(to_class)) {
                    to_node = shown;
                }
            }
        }
        if (to_node == anchor and target_built) {
            try dedup.applied.put(self.allocator, m.key, {});
            return .self_loop;
        }
        const from = self.find(self.nodes.items[m.root_node].class);
        const just: Justification = .{
            .rule = .{
                .rule_slot = m.rule_slot,
                .from_node = anchor,
                .to_node = to_node,
                .subst = m.subst,
                .extension = m.extension,
                .premises = premises,
                .fired_at = self.clock,
            },
        };
        const merged = try self.merge(from, to_class, just);
        if (merged) {
            stats.unions_applied += 1;
            if (rules[m.rule_slot].alpha) stats.alpha_applied += 1;
            if (m.subbags.len != 0) stats.subbag_applied += 1;
        }
        try dedup.applied.put(self.allocator, m.key, {});
        return if (merged) .merged else .noop;
    }

    /// The node standing where `pattern` first has `binder`, reading
    /// `node_id` as it was first built: each class below it by its
    /// creating node. A bag lays the pattern's same-head spine flat, so a
    /// binder on that spine stands at the member it took: the one in the
    /// binding's class (a binder that took several members has no such
    /// member). Null when the node was not built in the pattern's shape
    /// that far.
    fn bornBinding(
        self: *const EGraph,
        node_id: ENodeId,
        pattern: TemplateExpr,
        binder: usize,
        subst: []const ?Child,
    ) ?ENodeId {
        const pattern_app = switch (pattern) {
            .binder => |b| return if (b == binder) node_id else null,
            .app => |app| app,
        };
        switch (self.nodes.items[node_id].born) {
            .leaf => return null,
            .bag => |born| {
                if (born.term_id != pattern_app.term_id) return null;
                if (!binderOnSpine(pattern, born.term_id, binder)) return null;
                const want = switch (subst[binder] orelse return null) {
                    .class => |class| self.find(class),
                    .bound => return null,
                };
                for (born.members) |member| {
                    if (self.find(member) == want) return self.class_node.items[member];
                }
                return null;
            },
            .app => |born| {
                if (born.term_id != pattern_app.term_id) return null;
                if (born.children.len != pattern_app.args.len) return null;
                for (pattern_app.args, born.children) |arg, child| {
                    const class = switch (child) {
                        .class => |class| class,
                        .bound => continue,
                    };
                    if (self.bornBinding(
                        self.class_node.items[class],
                        arg,
                        binder,
                        subst,
                    )) |found| return found;
                }
                return null;
            },
        }
    }

    /// The nested twin a sub-bag match anchors on: `flat_id`'s members
    /// with each claim's covered positions folded back into the claimed
    /// class, minted into the node's class behind a splice edge whose
    /// expansion is exactly the claimed bag — one level, never the full
    /// view, because the twin must flatten to THIS node. A shape the
    /// graph already holds is reused when it sits in the class; one that
    /// lives elsewhere defers the match (null).
    fn regroupTwin(
        self: *EGraph,
        flat_id: ENodeId,
        claims: []const SubBagClaim,
    ) !?ENodeId {
        const flat = self.nodes.items[flat_id].node.bag;
        const flat_root = self.find(self.nodes.items[flat_id].class);
        var members: std.ArrayListUnmanaged(EClassId) = .empty;
        try members.ensureTotalCapacity(self.allocator, flat.members.len);
        for (flat.members) |member| {
            members.appendAssumeCapacity(self.find(member));
        }
        for (claims) |claim| {
            const sub = self.nodes.items[claim.node].node.bag;
            for (sub.members) |sub_member| {
                const at = std.mem.indexOfScalar(
                    EClassId,
                    members.items,
                    self.find(sub_member),
                ) orelse return null;
                _ = members.swapRemove(at);
            }
            try members.append(self.allocator, self.find(claim.class));
        }
        std.mem.sort(EClassId, members.items, {}, std.sort.asc(EClassId));
        const shape = ENode{ .bag = .{
            .term_id = flat.term_id,
            .members = members.items,
        } };
        if (self.memo.get(shape)) |existing| {
            const existing_root = self.find(self.nodes.items[existing].class);
            return if (existing_root == flat_root) existing else null;
        }
        // Expansion parallel to the sorted member list: each claimed
        // class expands through its claimed bag, with the bag's members
        // kept atomic.
        const expansion = try self.allocator.alloc(
            ?*const SpliceExpansion,
            members.items.len,
        );
        @memset(expansion, null);
        for (claims) |claim| {
            const root = self.find(claim.class);
            const slot = for (members.items, 0..) |member, idx| {
                if (expansion[idx] == null and member == root) break idx;
            } else return null;
            const sub = self.nodes.items[claim.node].node.bag;
            const sub_members = try self.allocator.alloc(
                EClassId,
                sub.members.len,
            );
            for (sub.members, 0..) |sub_member, idx| {
                sub_members[idx] = self.find(sub_member);
            }
            const entries = try self.allocator.alloc(
                ?*const SpliceExpansion,
                sub.members.len,
            );
            @memset(entries, null);
            const exp = try self.allocator.create(SpliceExpansion);
            exp.* = .{
                .node = claim.node,
                .members = sub_members,
                .entries = entries,
            };
            expansion[slot] = exp;
        }
        const nested = try self.insertNode(shape, flat_root);
        self.expl_parent.items[nested] = .{
            .to = flat_id,
            .just = .{ .splice = .{
                .from = nested,
                .to = flat_id,
                .members = self.nodes.items[nested].node.bag.members,
                .expansion = expansion,
            } },
            // Semantic direction nested -> flat runs along this link.
            .forward = true,
            .age = self.tick(),
        };
        try self.splice_twin.put(self.allocator, nested, flat_id);
        try self.twin_of.put(self.allocator, nested, flat_id);
        return nested;
    }

    /// Check a matched conditional rule's premises against the current
    /// graph. Every premise is instantiated under the substitution
    /// (adding its nodes — required, not incidental: a fact premise
    /// `P b` can only be found proven through the class a hypothesis
    /// `P a` lives in once rebuild congruence-merges the two, and that
    /// needs the `P b` node to exist). Returns the discharge records, or
    /// null when any premise is not (yet) established — the caller
    /// defers the match. An unconditional rule discharges trivially.
    fn dischargePremises(
        self: *EGraph,
        rule: Rule,
        subst: []const ?Child,
    ) !?[]const PremiseJust {
        if (rule.premises.len == 0) return &.{};
        const out = try self.allocator.alloc(PremiseJust, rule.premises.len);
        for (rule.premises, 0..) |premise, idx| {
            switch (premise.kind) {
                .equation => {
                    const app = premise.template.app;
                    const lhs = (try self.instantiate(
                        app.args[0],
                        subst,
                    )) orelse return null;
                    const rhs = (try self.instantiate(
                        app.args[1],
                        subst,
                    )) orelse return null;
                    if (self.find(lhs.class) != self.find(rhs.class)) {
                        return null;
                    }
                    out[idx] = .{ .equation = .{
                        .lhs_node = lhs.node,
                        .rhs_node = rhs.node,
                    } };
                },
                .fact => {
                    const inst = (try self.instantiate(
                        premise.template,
                        subst,
                    )) orelse return null;
                    const fact_node = if (premise.class_level)
                        self.proven.get(self.find(inst.class)) orelse {
                            return null;
                        }
                    else blk: {
                        if (!self.facts.contains(inst.node)) return null;
                        break :blk inst.node;
                    };
                    out[idx] = .{ .fact = .{
                        .premise_node = inst.node,
                        .fact_node = fact_node,
                    } };
                },
            }
        }
        return out;
    }

    const FoldOutcome = struct {
        changed: bool = false,
        capped: bool = false,
        node_capped: bool = false,
    };

    /// Per-round minimal rendered-size table for the fold scheduler's
    /// size-decreasing re-fire gate.
    const FoldSizes = std.AutoHashMapUnmanaged(EClassId, usize);

    /// A class none of whose members render finitely (every member is
    /// cyclic through the class itself) has no `FoldSizes` entry; matches
    /// binding it measure as this sentinel, so they can never pass the
    /// re-fire gate — but any later finite match beats them.
    const fold_unrenderable: usize = std.math.maxInt(usize);

    /// Minimal rendered term size per class root — the explain-side
    /// `ensureExtraction` fixpoint, sans avoid-masks. Well-founded by
    /// construction (a finite entry's children have strictly smaller
    /// cost). Allocated in the round scratch arena: roots move every
    /// round, so entries must not outlive one.
    fn computeFoldSizes(
        self: *EGraph,
        scratch: std.mem.Allocator,
    ) !FoldSizes {
        var sizes: FoldSizes = .{};
        while (true) {
            var changed = false;
            node_loop: for (self.nodes.items) |stored| {
                var cost: usize = 1;
                switch (stored.node) {
                    .leaf => {},
                    .app => |app| for (app.children) |child| switch (child) {
                        .bound => cost +|= 1,
                        .class => |c| {
                            cost +|= sizes.get(self.find(c)) orelse
                                continue :node_loop;
                        },
                    },
                    .bag => |bag| for (bag.members) |member| {
                        cost +|= sizes.get(self.find(member)) orelse
                            continue :node_loop;
                    },
                }
                const root = self.find(stored.class);
                const gop = try sizes.getOrPut(scratch, root);
                if (!gop.found_existing or cost < gop.value_ptr.*) {
                    gop.value_ptr.* = cost;
                    changed = true;
                }
            }
            if (!changed) break;
        }
        return sizes;
    }

    fn foldSizeOf(
        self: *EGraph,
        sizes: *const FoldSizes,
        class: EClassId,
    ) usize {
        return sizes.get(self.find(class)) orelse fold_unrenderable;
    }

    /// Rendered size of a collected fold match: the match side with every
    /// binder at its binding's minimal representative, plus (for AC
    /// matches) the leftover members the target rejoins. It measures the
    /// redex as a TERM, not the pattern, so measures are comparable
    /// across rules — a later-declared rule reading a reduced member
    /// beats an earlier rule's fire through an unreduced one.
    fn foldMatchMeasure(
        self: *EGraph,
        sizes: *const FoldSizes,
        rule: Rule,
        m: Match,
    ) usize {
        var total = self.foldTemplateSize(sizes, rule.match_side, m.subst);
        for (m.extension) |member| {
            total +|= self.foldSizeOf(sizes, member);
        }
        return total;
    }

    fn foldTemplateSize(
        self: *EGraph,
        sizes: *const FoldSizes,
        template: TemplateExpr,
        subst: []const ?Child,
    ) usize {
        switch (template) {
            .binder => |idx| {
                const child = subst[idx] orelse return 1;
                return switch (child) {
                    .bound => 1,
                    .class => |c| self.foldSizeOf(sizes, c),
                };
            },
            .app => |app| {
                var total: usize = 1;
                for (app.args) |arg| {
                    total +|= self.foldTemplateSize(sizes, arg, subst);
                }
                return total;
            },
        }
    }

    /// Cheapest redex ANY match rooted at `node` could render at current
    /// sizes: every binding lives inside the node's operand classes
    /// (bare binders bind the class itself; structured sub-patterns
    /// render a member, never below the class minimum), so one plus the
    /// children's minimal sizes bounds every measure from below. Lets
    /// the scan skip consumed nodes without re-matching when no strictly
    /// smaller redex can exist.
    fn foldNodeLowerBound(
        self: *EGraph,
        sizes: *const FoldSizes,
        node: ENode,
    ) usize {
        var total: usize = 1;
        switch (node) {
            .leaf => {},
            .app => |app| for (app.children) |child| switch (child) {
                .bound => total +|= 1,
                .class => |c| total +|= self.foldSizeOf(sizes, c),
            },
            .bag => |bag| for (bag.members) |member| {
                total +|= self.foldSizeOf(sizes, member);
            },
        }
        return total;
    }

    /// Directed folding for `@compute` rules. Undirected saturation is
    /// the wrong engine for computational rule sets (digit tables, carry
    /// cascades): every regrouping of a bag matches, every application
    /// order mints distinct intermediate classes, and the closure is
    /// exponential in what a rewrite engine computes in linearly many
    /// steps. This pass runs the compute subset as a normalization
    /// strategy instead:
    ///
    ///   - each node fires its designated redex — the first fresh match
    ///     in (rule, enumeration) order — and is consumed at that redex's
    ///     rendered size (`fold_consumed`, one entry per splice-twin
    ///     component: a twin is the same redex regrouped, and fires only
    ///     what its node cannot see): the cascade continues through
    ///     the result nodes the fold mints, and alternative pairings of a
    ///     consumed shape never fire — that closure is exactly what a
    ///     rewrite strategy exists to avoid. ONE relaxation: once fold
    ///     rounds reach fixpoint, RE-FIRE rounds let a consumed app node
    ///     fire again on a redex at most HALF its consumed size, which
    ///     happens when the original fire anchored on an operand member
    ///     that was later out-reduced (the reduced member did not exist
    ///     yet, or a later-declared rule reads it while an earlier rule
    ///     won on the unreduced one). Halving — not mere decrease — is
    ///     the junk filter: on a self-containing class (a vacuous-sb
    ///     member, Y-style unrolling) cycle artifacts shave only a node
    ///     or two off the rendering, while a genuinely reduced anchor
    ///     shrinks the redex substantially; geometric decrease also
    ///     bounds a node's re-fires to log(size). Bags never re-fire —
    ///     a bag's "smaller match" is a different sub-multiset pairing,
    ///     the regrouping the ledger exists to refuse. A re-fire whose
    ///     union already holds still records its rule edge as an
    ///     alternate, giving extraction the forward route through
    ///     reduced forms instead of a backward expansion through the
    ///     stale anchor (each backward step costs a `symm` line);
    ///   - per round, each class fires at most once, and nodes scan in
    ///     ASCENDING id order over a round-start snapshot — the general
    ///     apply loop's orientation, which keeps recorded rule edges
    ///     firing before their subterm results merge (extraction renders
    ///     rule endpoints from the recorded substitution, and an already-
    ///     merged binding class renders as a different representative
    ///     than the anchored after-node, a seam only the fold rule
    ///     itself could prove);
    ///   - rounds repeat to fixpoint under `fold_round_budget`, with one
    ///     `ac_iter_step_budget` pool across the whole pass.
    ///
    /// There is no groundness restriction: `conversion?` matches, it
    /// never narrows, so a theorem variable in a substitution is an
    /// inert constant and firing on it is ordinary evaluation over the
    /// extended signature (proving with fresh constants IS proving
    /// universally). Fold unions are ordinary rule unions (same
    /// justification, same dedup ledger), so extraction and lowering are
    /// unchanged. For a confluent compute set the strategy reaches the
    /// same normal forms as exhaustive saturation; a non-confluent set
    /// reaches SOME fold — never unsound, merely less complete, and
    /// every budget trip counts in `ac_match_capped` so a subsequent
    /// miss stays honest.
    fn foldCompute(
        self: *EGraph,
        rules: []const Rule,
        opts: SaturateOptions,
        dedup: *MatchDedup,
        collect_arena: *ArenaAllocator,
        scratch_state: *ArenaAllocator,
        stats: *SaturateStats,
    ) !FoldOutcome {
        var out = FoldOutcome{};
        var round_arena = ArenaAllocator.init(std.heap.page_allocator);
        defer round_arena.deinit();
        var fold_steps: usize = opts.ac_iter_step_budget;
        var dirty = false;
        var rounds: usize = 0;
        // Fold rounds run the primary computation exactly as always
        // (consumed nodes are skipped outright — no re-match cost while
        // the cascade is still spending its budget). Only once they reach
        // fixpoint do re-fire rounds sweep the consumed nodes for
        // half-size-or-smaller redexes, spending leftover budget; a
        // re-fire that MERGES can seed new designated fires, so it
        // drops the loop back into fold mode.
        var mode: enum { fold, refire } = .fold;
        const inc = &self.scans;
        round: while (rounds < opts.fold_round_budget) : (rounds += 1) {
            dedup.iter.clearRetainingCapacity();
            _ = round_arena.reset(.retain_capacity);
            const round_scratch = round_arena.allocator();
            // The matchers resolve structured pattern members through
            // `class_index`; every round's merges move nodes between
            // classes, so it must be fresh per round.
            try self.buildClassIndex();
            // Round-start size table for the re-fire gate; mid-round
            // fires leave it slightly stale, which only ever OVERSTATES a
            // recorded measure — the decreasing gate stays well-founded
            // either way.
            try self.foldSizesCatchUp(round_scratch);
            const sizes = &self.fold_sizes;
            var fired_classes: std.AutoHashMapUnmanaged(EClassId, void) = .{};
            var avoid_cache: AvoidCache = .{};
            var fired = false;
            var refired = false;
            // Round-start snapshot: nodes a fire mints wait for the next
            // round, so within one round every fire's binding classes are
            // in their pre-round state.
            const round_nodes = self.nodes.items.len;
            var node_id: usize = 0;
            scan: while (node_id < round_nodes) : (node_id += 1) {
                const stored = self.nodes.items[node_id];
                if (stored.node == .leaf) continue;
                // Effect keys are canonical-root-relative and refresh on
                // every merge, so without this structural ledger a node
                // would re-fire its consumed redex under a fresh key after
                // every union touching its class — re-deriving exactly the
                // regrouping junk the strategy avoids. Re-fire rounds
                // reconsider a consumed node only when its operand
                // classes prove a half-size redex could now render (the
                // cheap bound spares the expensive re-match in the
                // common case).
                const ledger_key = self.twinRoot(@intCast(node_id));
                const consumed = self.fold_consumed.get(ledger_key);
                if (consumed) |past| {
                    if (mode == .fold) continue;
                    // App redexes only: an app re-fire is the same
                    // structural redex evaluated on a more-reduced
                    // operand member. A bag's "smaller match" is a
                    // DIFFERENT sub-multiset pairing — the alternative
                    // regrouping the consumed ledger exists to refuse.
                    if (stored.node != .app) continue;
                    if (self.foldNodeLowerBound(sizes, stored.node) >
                        past / 2)
                        continue;
                }
                const root = self.find(stored.class);
                if (fired_classes.contains(root)) continue;
                var matches: std.ArrayListUnmanaged(Match) = .empty;
                // An unconsumed node whose last scan collected nothing,
                // with nothing it read touched since, would collect
                // nothing again at the same cost: replay that cost instead
                // (a call the budget would now cut short runs for real).
                _ = collect_arena.reset(.retain_capacity);
                var scan = try scan_cache.beginScan(self, &inc.quiet, node_id, consumed == null, collect_arena.allocator());
                for (rules, 0..) |rule, rule_slot| {
                    if (!rule.compute) continue;
                    const pattern = rule.match_side.app;
                    switch (stored.node) {
                        .leaf => unreachable,
                        .app => |app| {
                            if (pattern.term_id != app.term_id) continue;
                            if (pattern.args.len != app.children.len)
                                continue;
                        },
                        .bag => |bag| {
                            if (pattern.term_id != bag.term_id) continue;
                        },
                    }
                    const allotted = @min(opts.ac_match_budget, fold_steps);
                    if (allotted == 0) {
                        out.capped = true;
                        self.ac_match_capped_total += 1;
                        break :round;
                    }
                    if (try scan.replay(self, allotted, &fold_steps)) {
                        // The call it stands for builds nothing, but the
                        // graph may already be past the cap.
                        if (self.nodes.items.len > opts.max_nodes) {
                            out.node_capped = true;
                            return out;
                        }
                        continue;
                    }
                    matches.clearRetainingCapacity();
                    _ = scratch_state.reset(.retain_capacity);
                    if (try scan.run(self, rule, rule_slot, &matches, dedup, scratch_state.allocator(), allotted, &fold_steps)) {
                        out.capped = true;
                    }
                    // Binder-subset matching materializes sub-bags via
                    // add(); police that growth like the collect loop.
                    if (self.nodes.items.len > opts.max_nodes) {
                        out.node_capped = true;
                        return out;
                    }
                    if (matches.items.len == 0) continue;
                    // The node's designated redex: the first fresh match
                    // in (rule, enumeration) order — or, for a consumed
                    // node, the first one at most half the size of the
                    // fire already on the ledger.
                    for (matches.items) |m| {
                        const measure =
                            self.foldMatchMeasure(sizes, rule, m);
                        if (consumed) |past| {
                            // Halving, not mere decrease: a genuinely
                            // out-reduced anchor shrinks the redex
                            // substantially, while a self-containing
                            // class's cycle artifacts (a vacuous-sb or
                            // Y-unrolling member) only shave a node or
                            // two off the rendering. Geometric decrease
                            // also bounds a node's re-fires to
                            // log(size).
                            if (measure > past / 2) continue;
                        }
                        switch (try self.applyMatch(
                            rules,
                            m,
                            dedup,
                            stats,
                            &avoid_cache,
                        )) {
                            .merged => {
                                try self.fold_consumed.put(
                                    self.allocator,
                                    ledger_key,
                                    measure,
                                );
                                try fired_classes.put(round_scratch, root, {});
                                fired = true;
                                dirty = true;
                                out.changed = true;
                                stats.fold_applied += 1;
                                if (self.nodes.items.len > opts.max_nodes) {
                                    out.node_capped = true;
                                    return out;
                                }
                                continue :scan;
                            },
                            .noop => {
                                // The union already held: the redex is
                                // just as reduced as after a real merge.
                                try self.fold_consumed.put(
                                    self.allocator,
                                    ledger_key,
                                    measure,
                                );
                                // A no-op RE-fire still made progress —
                                // it recorded the forward rule edge as an
                                // alternate and shrank the ledger entry —
                                // so keep re-fire rounds alive for the
                                // even-smaller match it may have shadowed.
                                if (consumed != null) refired = true;
                                continue :scan;
                            },
                            // A self-loop is not a reduction: keep
                            // scanning this node's matches for one that
                            // actually rewrites (typically the residual
                            // sub-bag binding of the same rule).
                            .self_loop,
                            .dep_deferred,
                            .premise_deferred,
                            .instantiation_failed,
                            .regroup_deferred,
                            => continue,
                        }
                    }
                }
                try scan.finish(self, &inc.quiet);
            }
            if (out.capped) break;
            if (fired) {
                // A merge — fold or re-fire — can seed fresh designated
                // fires; run fold rounds again.
                mode = .fold;
                _ = try self.rebuildIncremental();
                dirty = false;
                if (self.nodes.items.len > opts.max_nodes) {
                    out.node_capped = true;
                    return out;
                }
                continue;
            }
            if (mode == .fold) {
                mode = .refire;
                continue;
            }
            if (!refired) break;
        }
        if (rounds >= opts.fold_round_budget) {
            out.capped = true;
            self.ac_match_capped_total += 1;
        }
        // Leave the graph congruence-repaired for the general collect
        // pass that follows (its matchers read the bag indexes rebuild
        // refreshes).
        if (dirty) {
            _ = try self.rebuildIncremental();
            if (self.nodes.items.len > opts.max_nodes) {
                out.node_capped = true;
            }
        }
        return out;
    }

    pub const AvoidCache = std.AutoArrayHashMapUnmanaged(LeafId, []const bool);

    /// Per-class snapshot of `avoidable(class, atom)`: the class can
    /// denote at least one term in which `atom` does not occur. Monotone
    /// in graph growth (members only accumulate under adds and merges),
    /// so a stale false only defers a match to a later iteration — it
    /// never admits a bad one.
    /// A leaf denotes a term free of `atom` unless it IS the atom or its
    /// declared dependencies include it.
    pub fn leafAvoids(self: *const EGraph, leaf: LeafId, atom: LeafId) bool {
        if (leaf == atom) return false;
        if (self.leaf_deps.get(leaf)) |deps| {
            for (deps) |dep| if (dep == atom) return false;
        }
        return true;
    }

    fn computeAvoidable(self: *EGraph, atom: LeafId) ![]const bool {
        const avoid = try self.allocator.alloc(bool, self.parents.items.len);
        @memset(avoid, false);
        while (true) {
            var changed = false;
            node_loop: for (self.nodes.items) |stored| {
                const root = self.find(stored.class);
                if (avoid[root]) continue;
                switch (stored.node) {
                    .leaf => |leaf| if (!self.leafAvoids(leaf, atom)) {
                        continue :node_loop;
                    },
                    .app => |app| for (app.children) |child| switch (child) {
                        .bound => |leaf| if (leaf == atom) {
                            continue :node_loop;
                        },
                        .class => |c| {
                            const child_root = self.find(c);
                            if (child_root >= avoid.len or
                                !avoid[child_root])
                            {
                                continue :node_loop;
                            }
                        },
                    },
                    // A bag is a wide application with regular positions
                    // only: avoidable iff every member is.
                    .bag => |bag| for (bag.members) |member| {
                        const member_root = self.find(member);
                        if (member_root >= avoid.len or
                            !avoid[member_root])
                        {
                            continue :node_loop;
                        }
                    },
                }
                avoid[root] = true;
                changed = true;
            }
            if (!changed) break;
        }
        return avoid;
    }

    /// The dep gate: admit a match only when the instance the lowering
    /// will emit can satisfy the verifier's disjointness conditions —
    /// bound binders map to pairwise-distinct atoms, and each restricted
    /// term binder's class can denote a term avoiding the paired atom
    /// (extraction then picks such a representative). A refusal defers
    /// the match, not the union: matching reruns every iteration and
    /// avoidability only grows, so gating loses no valid union — only
    /// unprovable ones.
    pub fn depGateAllows(
        self: *EGraph,
        rule: Rule,
        subst: []const ?Child,
        cache: *AvoidCache,
    ) !bool {
        if (rule.bound_slots.len == 0) return true;
        for (rule.bound_slots, 0..) |slot, idx| {
            const binding = subst[slot] orelse continue;
            // A bound binder matched only in term positions binds a
            // class; the instance needs a concrete atom, which
            // extraction cannot conjure. Defer.
            if (binding != .bound) return false;
            for (rule.bound_slots[0..idx]) |prev_slot| {
                const prev = subst[prev_slot] orelse continue;
                if (prev == .bound and prev.bound == binding.bound) {
                    return false;
                }
            }
        }
        for (rule.restrictions) |restriction| {
            const bound_binding = subst[restriction.bound_slot] orelse {
                continue;
            };
            const atom = switch (bound_binding) {
                .bound => |leaf| leaf,
                .class => return false,
            };
            const term_binding = subst[restriction.term_slot] orelse continue;
            switch (term_binding) {
                .bound => |leaf| if (leaf == atom) return false,
                .class => |c| {
                    if (!try self.classAvoids(self.find(c), atom, cache)) {
                        return false;
                    }
                },
            }
        }
        return true;
    }

    /// Cached `avoidable(class, atom)` lookup (see `computeAvoidable`).
    /// `root` must be a canonical class id.
    pub fn classAvoids(
        self: *EGraph,
        root: EClassId,
        atom: LeafId,
        cache: *AvoidCache,
    ) !bool {
        const gop = try cache.getOrPut(self.allocator, atom);
        if (!gop.found_existing) {
            gop.value_ptr.* = try self.computeAvoidable(atom);
        }
        const avoid = gop.value_ptr.*;
        return root < avoid.len and avoid[root];
    }

    fn canonicalize(self: *const EGraph, node: ENode) !ENode {
        return self.canonicalizeInto(node, null, self.allocator, .splice);
    }

    fn canonicalizeWith(
        self: *const EGraph,
        node: ENode,
        self_class: ?EClassId,
    ) SpliceError!ENode {
        return self.canonicalizeInto(node, self_class, self.allocator, .splice);
    }

    /// `.no_splice` is the fallback shape after a `SpliceCapped` trip:
    /// members are find-updated and sorted but member classes denoting
    /// same-head bags stay atomic, so equal multisets may intern as
    /// distinct shapes. Callers count the trip in `ac_match_capped_total`
    /// (missed congruent joins weaken a forced negative).
    const SpliceMode = enum { splice, no_splice };

    /// Canonicalize a node into `alloc`. `self_class` (the node's own
    /// class, when re-canonicalizing a stored node) seeds the splice
    /// cycle guard so a cyclic class stays an atomic member of its own
    /// bag. Callers that only probe the memo pass a scratch allocator;
    /// storage paths pass the egraph arena (or own the result).
    fn canonicalizeInto(
        self: *const EGraph,
        node: ENode,
        self_class: ?EClassId,
        alloc: std.mem.Allocator,
        mode: SpliceMode,
    ) SpliceError!ENode {
        switch (node) {
            .leaf => return node,
            .app => |app| {
                // An AC-policied binary application interns as a bag.
                if (app.children.len == 2 and
                    app.children[0] == .class and
                    app.children[1] == .class and
                    self.ac_heads.contains(app.term_id))
                {
                    const members: [2]EClassId = .{
                        app.children[0].class,
                        app.children[1].class,
                    };
                    return switch (mode) {
                        .splice => try self.canonicalBag(
                            app.term_id,
                            &members,
                            self_class,
                            alloc,
                        ),
                        .no_splice => try self.sortMembersOnly(.{
                            .term_id = app.term_id,
                            .members = &members,
                        }, alloc),
                    };
                }
                const children = try alloc.alloc(
                    Child,
                    app.children.len,
                );
                for (app.children, 0..) |child, idx| {
                    children[idx] = switch (child) {
                        .class => |id| .{ .class = self.find(id) },
                        .bound => child,
                    };
                }
                return .{ .app = .{
                    .term_id = app.term_id,
                    .children = children,
                } };
            },
            .bag => |bag| return switch (mode) {
                .splice => try self.canonicalBag(
                    bag.term_id,
                    bag.members,
                    self_class,
                    alloc,
                ),
                .no_splice => try self.sortMembersOnly(bag, alloc),
            },
        }
    }

    pub fn bagKey(term_id: u32, root: EClassId) u64 {
        return (@as(u64, term_id) << 32) | root;
    }

    /// Splice, canonicalize, and sort bag members: any member class that
    /// denotes a same-head bag contributes its members instead of itself
    /// (recursively), so every grouping of the same multiset interns to
    /// one shape. Uses the canonical (exempted) index.
    const SpliceError = error{ OutOfMemory, SpliceCapped };

    fn canonicalBag(
        self: *const EGraph,
        term_id: u32,
        members: []const EClassId,
        self_class: ?EClassId,
        alloc: std.mem.Allocator,
    ) SpliceError!ENode {
        return try self.spliceBag(
            &self.bag_in_class,
            term_id,
            members,
            self_class,
            alloc,
        );
    }

    /// `canonicalBag` over the FULL (unexempted) view — the shape a
    /// splice twin carries so flat arrivals congruence-join the class
    /// even where the canonical form keeps an atomic member.
    fn fullSplice(
        self: *const EGraph,
        term_id: u32,
        members: []const EClassId,
        self_class: ?EClassId,
        alloc: std.mem.Allocator,
    ) SpliceError!ENode {
        return try self.spliceBag(
            &self.bag_node_index,
            term_id,
            members,
            self_class,
            alloc,
        );
    }

    fn spliceBag(
        self: *const EGraph,
        index: *const std.AutoArrayHashMapUnmanaged(u64, ENodeId),
        term_id: u32,
        members: []const EClassId,
        self_class: ?EClassId,
        alloc: std.mem.Allocator,
    ) SpliceError!ENode {
        var out: std.ArrayListUnmanaged(EClassId) = .empty;
        var visited: std.ArrayListUnmanaged(EClassId) = .empty;
        if (self_class) |class| {
            try visited.append(alloc, self.find(class));
        }
        for (members) |member| {
            try self.spliceInto(
                index,
                term_id,
                self.find(member),
                &out,
                &visited,
                alloc,
            );
        }
        std.mem.sort(EClassId, out.items, {}, std.sort.asc(EClassId));
        return .{ .bag = .{ .term_id = term_id, .members = out.items } };
    }

    /// Append `root` to `out`, expanding through its bag node when the
    /// class denotes one in `index`. `visited` is the ancestor set of the
    /// current expansion: re-entering a class keeps it atomic, so bags
    /// over cyclic classes (absorption-style unions) stay finite. The
    /// cost is full canonicality in that corner — strictly better than
    /// the unbounded minting the same corner causes in tree
    /// representation. The guard is per-path, though, so shared classes
    /// still expand once per reference and the flat form can outgrow the
    /// node graph exponentially; `max_splice_members` abandons such an
    /// expansion whole (see the constant's doc).
    fn spliceInto(
        self: *const EGraph,
        index: *const std.AutoArrayHashMapUnmanaged(u64, ENodeId),
        term_id: u32,
        root: EClassId,
        out: *std.ArrayListUnmanaged(EClassId),
        visited: *std.ArrayListUnmanaged(EClassId),
        alloc: std.mem.Allocator,
    ) SpliceError!void {
        if (out.items.len >= max_splice_members) return error.SpliceCapped;
        try scan_cache.noteRead(self, root);
        const bag_node = index.get(bagKey(term_id, root)) orelse {
            try out.append(alloc, root);
            return;
        };
        if (std.mem.indexOfScalar(EClassId, visited.items, root) != null) {
            try out.append(alloc, root);
            return;
        }
        try visited.append(alloc, root);
        defer _ = visited.pop();
        const members = self.nodes.items[bag_node].node.bag.members;
        for (members) |member| {
            try self.spliceInto(
                index,
                term_id,
                self.find(member),
                out,
                visited,
                alloc,
            );
        }
    }

    pub fn congruenceAllowed(self: *const EGraph, node: ENode) bool {
        return switch (node) {
            // Distinct leaves never share a canonical shape, and one leaf
            // is deduped at add time; defensive false.
            .leaf => false,
            .app => |app| self.congr_heads.contains(app.term_id) or
                self.image_heads.contains(app.term_id),
            .bag => |bag| self.congr_heads.contains(bag.term_id),
        };
    }

    /// Bring `class_index` up to date: each absorbed root's list merges
    /// into its new root's (both ascending, so the merge is too), then the
    /// nodes added since the last build append under their roots (their
    /// ids exceed every listed one). The result is exactly the index a
    /// scan of every node would build. Old lists are abandoned to the
    /// arena. The classes whose lists change are touched first: recorded
    /// scans read these lists.
    fn buildClassIndex(self: *EGraph) !void {
        // The lists of the classes that grew or joined change: scans that
        // read them run again.
        scan_cache.touchSince(self);
        for (self.absorbed.items[self.index_mark.absorbed..]) |gone| {
            const kv = self.class_index.fetchSwapRemove(gone) orelse continue;
            const gop = try self.class_index.getOrPut(
                self.allocator,
                self.find(gone),
            );
            if (!gop.found_existing) {
                gop.value_ptr.* = kv.value;
                continue;
            }
            const a = gop.value_ptr.items;
            const b = kv.value.items;
            var merged = try std.ArrayListUnmanaged(ENodeId).initCapacity(
                self.allocator,
                a.len + b.len,
            );
            var i: usize = 0;
            var j: usize = 0;
            while (i < a.len or j < b.len) {
                if (j == b.len or (i < a.len and a[i] < b[j])) {
                    merged.appendAssumeCapacity(a[i]);
                    i += 1;
                } else {
                    merged.appendAssumeCapacity(b[j]);
                    j += 1;
                }
            }
            gop.value_ptr.* = merged;
        }
        for (self.index_mark.nodes..self.nodes.items.len) |node_id| {
            const root = self.find(self.nodes.items[node_id].class);
            const gop = try self.class_index.getOrPut(self.allocator, root);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(self.allocator, @intCast(node_id));
        }
        self.index_mark = self.mark();
    }

    /// Test support: every structure the graph keeps up to date between
    /// rounds equals what a full recomputation gives from the current
    /// graph — the class index, the parent index's coverage, the fold
    /// size table, the bag indexes and sub-bag lists, and the rebuild (a
    /// full rebuild of a graph the last rebuild left rebuilt finds
    /// nothing to do and keeps the same memo). Leaves the graph fully
    /// rebuilt and refreshed.
    pub fn expectIncrementalMatchesFull(self: *EGraph) !void {
        const testing = std.testing;
        var scratch_state = ArenaAllocator.init(testing.allocator);
        defer scratch_state.deinit();
        const scratch = scratch_state.allocator();

        // Class index: every node under its root, ascending.
        try self.buildClassIndex();
        var listed: usize = 0;
        for (self.class_index.keys(), self.class_index.values()) |root, list| {
            try testing.expectEqual(self.find(root), root);
            for (list.items, 0..) |node, k| {
                try testing.expectEqual(root, self.find(self.nodes.items[node].class));
                if (k > 0) try testing.expect(list.items[k - 1] < node);
            }
            listed += list.items.len;
        }
        try testing.expectEqual(self.nodes.items.len, listed);

        // Parent index: every child or member edge is listed under the
        // child's root.
        try self.parentIndexCatchUp();
        for (self.nodes.items, 0..) |stored, id| {
            const children: []const EClassId = switch (stored.node) {
                .leaf => &.{},
                .bag => |bag| bag.members,
                .app => |app| blk: {
                    var classes: std.ArrayListUnmanaged(EClassId) = .empty;
                    for (app.children) |child| switch (child) {
                        .class => |c| try classes.append(scratch, c),
                        .bound => {},
                    };
                    break :blk classes.items;
                },
            };
            for (children) |child| {
                const list = self.parent_index.get(self.find(child)) orelse return error.TestExpectedEqual;
                try testing.expect(std.mem.indexOfScalar(ENodeId, list.items, @intCast(id)) != null);
            }
        }

        // Fold sizes.
        try self.foldSizesCatchUp(scratch);
        const sizes = try self.computeFoldSizes(scratch);
        try testing.expectEqual(sizes.count(), self.fold_sizes.count());
        var size_it = sizes.iterator();
        while (size_it.next()) |entry| {
            try testing.expectEqual(entry.value_ptr.*, self.fold_sizes.get(entry.key_ptr.*).?);
        }

        // Bag indexes and sub-bag lists against a full refresh.
        if (self.bagidx_valid) {
            try bag_index.refreshIncremental(self, scratch, null);
            const node_index = try self.bag_node_index.clone(scratch);
            const in_class = try self.bag_in_class.clone(scratch);
            const all = try self.bag_all.clone(scratch);
            const cyclic = try self.bag_cyclic.clone(scratch);
            const dropped = self.ac_cyclic_dropped_total;
            self.bagidx_valid = false;
            try bag_index.refresh(self, scratch, null);
            self.ac_cyclic_dropped_total = dropped;
            try expectSameEntries(self.bag_node_index, node_index);
            try expectSameEntries(self.bag_in_class, in_class);
            try expectSameEntries(self.bag_all, all);
            try expectSameEntries(self.bag_cyclic, cyclic);
        }
        var in_lists: usize = 0;
        for (self.nodes.items, 0..) |_, id| {
            const key = bag_index.subbagKeyFor(self, @intCast(id));
            try testing.expectEqual(key, self.subbag_key_of.items[id]);
            const k = key orelse continue;
            const list = self.subbag_lists.get(k) orelse return error.TestExpectedEqual;
            try testing.expect(std.mem.indexOfScalar(ENodeId, list.items, @intCast(id)) != null);
            in_lists += 1;
        }
        var listed_subbags: usize = 0;
        for (self.subbag_lists.values()) |list| {
            for (list.items, 0..) |node, k| {
                if (k > 0) try testing.expect(list.items[k - 1] < node);
            }
            listed_subbags += list.items.len;
        }
        try testing.expectEqual(in_lists, listed_subbags);

        // Rebuild: nothing left for a full rebuild to do.
        if (self.rebuilt_valid) {
            const nodes = self.nodes.items.len;
            const unions = self.unions.items.len;
            const alt_edges = self.alt_edges.items.len;
            const memo = try self.memo.clone(scratch);
            var groups: std.ArrayListUnmanaged(struct { shape: ENode, holders: []const ENodeId }) = .empty;
            for (self.dup_groups.keys(), self.dup_groups.values()) |shape, holders| {
                try groups.append(scratch, .{ .shape = shape, .holders = try scratch.dupe(ENodeId, holders.items) });
            }
            try testing.expect(!try self.rebuild());
            try testing.expectEqual(nodes, self.nodes.items.len);
            try testing.expectEqual(unions, self.unions.items.len);
            try testing.expectEqual(alt_edges, self.alt_edges.items.len);
            try testing.expectEqual(memo.count(), self.memo.count());
            for (memo.keys(), memo.values()) |shape, node| {
                try testing.expectEqual(node, self.memo.get(shape).?);
            }
            try testing.expectEqual(groups.items.len, self.dup_groups.count());
            for (groups.items) |group| {
                const now = self.dup_groups.get(group.shape) orelse return error.TestExpectedEqual;
                try testing.expectEqualSlices(ENodeId, group.holders, now.items);
            }
        }
    }

    fn expectSameEntries(want: anytype, got: anytype) !void {
        try std.testing.expectEqual(want.count(), got.count());
        var it = want.iterator();
        while (it.next()) |entry| {
            const value = got.get(entry.key_ptr.*) orelse return error.TestExpectedEqual;
            try std.testing.expectEqual(entry.value_ptr.*, value);
        }
    }

    pub const Match = struct {
        rule_slot: u32,
        root_node: ENodeId,
        subst: []const ?Child,
        /// Unmatched bag members (canonical roots at match time) of an AC
        /// match; the apply loop wraps the target with them.
        extension: []const EClassId = &.{},
        /// Sub-bag claims of an AC match (see `assignSubBagMember`); the
        /// apply loop anchors the union on the regrouped twin they name.
        subbags: []const SubBagClaim = &.{},
        /// For an AC match of a rule whose target is a bare binder that
        /// took several members: those members. The bag over them is the
        /// node the instance lands on.
        landing: []const EClassId = &.{},
        /// Effect key at collection time (see `matchEffectKey`).
        key: u64,
    };

    /// Content key of a match's effect: the union it applies is fully
    /// determined by the rule, the matched class, the canonical
    /// substitution, and the extension multiset. Two matches sharing a key
    /// are interchangeable — once either is applied the other is a no-op —
    /// so collection retains only the first (which is also the one the
    /// pre-dedup apply order would have recorded the explanation edge for).
    pub fn matchEffectKey(
        self: *EGraph,
        rule_slot: u32,
        root_node: ENodeId,
        subst: []const ?Child,
        extension: []const EClassId,
    ) u64 {
        var h = std.hash.Wyhash.init(0x0136);
        h.update(std.mem.asBytes(&rule_slot));
        const root = self.find(self.nodes.items[root_node].class);
        h.update(std.mem.asBytes(&root));
        for (subst) |entry| {
            var tag: u8 = 0;
            var value: u64 = 0;
            if (entry) |child| switch (child) {
                .class => |id| {
                    tag = 1;
                    value = self.find(id);
                },
                .bound => |leaf| {
                    tag = 2;
                    value = leaf;
                },
            };
            h.update(std.mem.asBytes(&tag));
            h.update(std.mem.asBytes(&value));
        }
        // Extension entries are canonical roots in member order; members
        // are kept sorted by root, so the order is stable across nodes of
        // one class. (An unsorted slice would only weaken dedup, never
        // conflate distinct effects.)
        h.update(std.mem.sliceAsBytes(extension));
        return h.final();
    }

    /// Match dedup state for the egraph's lifetime (see the `match_dedup`
    /// field). `applied` persists across iterations AND `saturate` calls: a
    /// key goes in only once its union has actually been applied
    /// (union-find merges are monotone, so an identical later match is
    /// guaranteed a no-op). Dep-deferred matches are NOT recorded, so
    /// they are re-collected and retried next iteration. `iter` additionally
    /// collapses same-effect matches within one collection pass. Maps live
    /// on the egraph arena like every other egraph structure.
    pub const MatchDedup = struct {
        applied: std.AutoHashMapUnmanaged(u64, void) = .{},
        iter: std.AutoHashMapUnmanaged(u64, void) = .{},
    };

    /// Anchor of a `matchRule` call in progress (see `match_anchor`).
    const MatchAnchor = struct { root: EClassId, node: ENodeId };

    pub fn matchRule(
        self: *EGraph,
        rule: Rule,
        rule_slot: u32,
        root_node: ENodeId,
        matches: *std.ArrayListUnmanaged(Match),
        dedup: *MatchDedup,
        scratch: std.mem.Allocator,
    ) !void {
        const pattern = rule.match_side.app;
        const node = self.nodes.items[root_node].node.app;
        self.ac_active_target = rule.target_side;
        defer self.ac_active_target = null;
        self.match_anchor = .{
            .root = self.find(self.nodes.items[root_node].class),
            .node = root_node,
        };
        defer self.match_anchor = null;
        const pairs = try scratch.alloc(PatternPair, pattern.args.len);
        for (pattern.args, node.children, 0..) |p, c, idx| {
            pairs[idx] = .{ .pattern = p, .child = c };
        }
        const subst = try scratch.alloc(?Child, rule.num_binders);
        @memset(subst, null);

        // Solutions stage in scratch; only new-effect ones are copied into
        // the run allocator and retained.
        var solutions: std.ArrayListUnmanaged([]const ?Child) = .empty;
        try self.solvePairs(pairs, 0, subst, &solutions, scratch, scratch);
        for (solutions.items) |solution| {
            const key = self.matchEffectKey(rule_slot, root_node, solution, &.{});
            if (dedup.applied.contains(key)) continue;
            const gop = try dedup.iter.getOrPut(self.allocator, key);
            if (gop.found_existing) {
                self.scans.iter_skipped = true;
                continue;
            }
            try matches.append(self.allocator, .{
                .rule_slot = rule_slot,
                .root_node = root_node,
                .subst = try self.allocator.dupe(?Child, solution),
                .key = key,
            });
        }
    }

    pub const PatternPair = struct {
        pattern: TemplateExpr,
        child: Child,
    };

    const BagSolution = struct {
        subst: []const ?Child,
        extension: []const EClassId,
        subbags: []const SubBagClaim = &.{},
        landing: []const EClassId = &.{},
    };

    /// Flatten a rule side over an AC head into its member patterns:
    /// nested same-head applications splice (mirroring bag interning);
    /// binders and other-headed applications are members.
    pub fn flattenPattern(
        self: *EGraph,
        alloc: std.mem.Allocator,
        term_id: u32,
        pattern: TemplateExpr,
        out: *std.ArrayListUnmanaged(TemplateExpr),
    ) error{OutOfMemory}!void {
        if (pattern == .app and pattern.app.term_id == term_id and
            pattern.app.args.len == 2)
        {
            try self.flattenPattern(alloc, term_id, pattern.app.args[0], out);
            try self.flattenPattern(alloc, term_id, pattern.app.args[1], out);
            return;
        }
        try out.append(alloc, pattern);
    }

    /// Structured members sort before binder members: they pin bindings
    /// cheaply before the binders enumerate sub-multisets.
    fn structuredFirst(_: void, a: TemplateExpr, b: TemplateExpr) bool {
        return a == .app and b == .binder;
    }

    /// True when binding this binder to any sub-multiset and rejoining the
    /// leftover as extension splices to the same flat bag as binding the
    /// full residual: the binder is absent from the rule's target side, or
    /// every occurrence lies on the target's same-head spine (the target
    /// IS the binder, or the binder sits directly under the AC head).
    /// Unit and annihilator rules (x+0→x, x·0→0) are the archetypes —
    /// without this cut their subset enumeration mints one sub-bag and one
    /// union per sub-multiset of every matching bag, an exponential
    /// attractor of derivable-but-useless facts.
    fn binderResidualOnly(
        self: *const EGraph,
        term_id: u32,
        binder_idx: u32,
    ) bool {
        const target = self.ac_active_target orelse return false;
        return !binderOccursStructurally(target, term_id, binder_idx, true);
    }

    /// E-matching modulo AC: match a rule whose match side is headed by
    /// the bag's operator against one bag node. Pattern members assign to
    /// distinct member positions (structured members one each, binder
    /// members any nonempty sub-multiset); leftover members become the
    /// match's extension. Enumeration is bounded by the caller-set
    /// `ac_budget_remaining` (trips reported via `ac_match_capped`).
    pub fn matchRuleBag(
        self: *EGraph,
        rule: Rule,
        rule_slot: u32,
        root_node: ENodeId,
        matches: *std.ArrayListUnmanaged(Match),
        dedup: *MatchDedup,
        scratch: std.mem.Allocator,
    ) !void {
        const bag = self.nodes.items[root_node].node.bag;
        self.ac_active_target = rule.target_side;
        defer self.ac_active_target = null;
        self.subbag_stack.clearRetainingCapacity();
        self.copy_stack.clearRetainingCapacity();
        self.match_bag = root_node;
        defer self.match_bag = null;
        var pattern_members: std.ArrayListUnmanaged(TemplateExpr) = .empty;
        try self.flattenPattern(
            scratch,
            bag.term_id,
            rule.match_side,
            &pattern_members,
        );
        if (pattern_members.items.len > bag.members.len) return;
        std.mem.sort(
            TemplateExpr,
            pattern_members.items,
            {},
            structuredFirst,
        );

        const subst = try scratch.alloc(?Child, rule.num_binders);
        @memset(subst, null);
        const used = try scratch.alloc(bool, bag.members.len);
        @memset(used, false);
        var solutions: std.ArrayListUnmanaged(BagSolution) = .empty;
        try self.assignBagMembers(
            bag,
            pattern_members.items,
            0,
            subst,
            used,
            true,
            &solutions,
            scratch,
            scratch,
        );
        for (solutions.items) |solution| {
            const key = self.matchEffectKey(
                rule_slot,
                root_node,
                solution.subst,
                solution.extension,
            );
            if (dedup.applied.contains(key)) continue;
            const gop = try dedup.iter.getOrPut(self.allocator, key);
            if (gop.found_existing) {
                self.scans.iter_skipped = true;
                continue;
            }
            try matches.append(self.allocator, .{
                .rule_slot = rule_slot,
                .root_node = root_node,
                .subst = try self.allocator.dupe(?Child, solution.subst),
                .extension = try self.allocator.dupe(
                    EClassId,
                    solution.extension,
                ),
                .subbags = try self.allocator.dupe(
                    SubBagClaim,
                    solution.subbags,
                ),
                .landing = try self.allocator.dupe(
                    EClassId,
                    solution.landing,
                ),
                .key = key,
            });
        }
    }

    /// Recursive assignment of pattern members to bag member positions.
    /// `subst` and `used` thread through with backtracking; solutions
    /// carry copies owned by `dest` (the caller's escape allocator);
    /// every intermediate probe lives in `scratch`.
    fn assignBagMembers(
        self: *EGraph,
        bag: ENode.Bag,
        pattern_members: []const TemplateExpr,
        p_idx: usize,
        subst: []?Child,
        used: []bool,
        allow_extension: bool,
        solutions: *std.ArrayListUnmanaged(BagSolution),
        dest: std.mem.Allocator,
        scratch: std.mem.Allocator,
    ) error{OutOfMemory}!void {
        // Entry charge, completions included: it bounds calls, solutions,
        // and recursion depth alike. The flag distinguishes a genuine
        // early-out from an enumeration that finished exactly on its last
        // budget unit (only the former weakens a forced negative).
        if (self.ac_budget_remaining == 0) {
            self.ac_budget_hit = true;
            return;
        }
        self.ac_budget_remaining -= 1;
        if (p_idx == pattern_members.len) {
            var extension: std.ArrayListUnmanaged(EClassId) = .empty;
            for (bag.members, used) |member, is_used| {
                if (!is_used) {
                    try extension.append(scratch, self.find(member));
                }
            }
            if (extension.items.len != 0 and !allow_extension) return;
            try solutions.append(dest, .{
                .subst = try dest.dupe(?Child, subst),
                .extension = try dest.dupe(EClassId, extension.items),
                // Claims belong to the top-level assignment (an exact-cover
                // sub-assignment never makes any, see the `.app` arm).
                .subbags = if (allow_extension)
                    try dest.dupe(SubBagClaim, self.subbag_stack.items)
                else
                    &.{},
                .landing = if (allow_extension)
                    try dest.dupe(EClassId, self.ac_landing)
                else
                    &.{},
            });
            return;
        }
        switch (pattern_members[p_idx]) {
            .app => {
                for (bag.members, 0..) |member, idx| {
                    if (used[idx]) continue;
                    // Occurrence dedup: members are sorted by canonical
                    // root, so equal-class occurrences are adjacent; claim
                    // only the leftmost unused one. Any occurrence of the
                    // same class yields the same substitution and the same
                    // extension multiset, so the others are pure duplicates.
                    if (idx > 0 and !used[idx - 1] and
                        self.find(bag.members[idx - 1]) == self.find(member))
                    {
                        continue;
                    }
                    // Solve the structured pattern against this member
                    // class, then continue assigning under each solution.
                    const pairs = try scratch.alloc(PatternPair, 1);
                    pairs[0] = .{
                        .pattern = pattern_members[p_idx],
                        .child = .{ .class = member },
                    };
                    const probe = try scratch.dupe(?Child, subst);
                    var partial: std.ArrayListUnmanaged(
                        []const ?Child,
                    ) = .empty;
                    try self.solvePairs(
                        pairs,
                        0,
                        probe,
                        &partial,
                        scratch,
                        scratch,
                    );
                    used[idx] = true;
                    for (partial.items) |candidate| {
                        const next = try scratch.dupe(
                            ?Child,
                            candidate,
                        );
                        try self.assignBagMembers(
                            bag,
                            pattern_members,
                            p_idx + 1,
                            next,
                            used,
                            allow_extension,
                            solutions,
                            dest,
                            scratch,
                        );
                    }
                    used[idx] = false;
                }
                // Then the members a splice dissolved: only at the
                // top level, where the claim can be folded back into
                // the matched node itself (an exact-cover sub-assignment
                // has no node of its own to regroup).
                if (allow_extension) {
                    try self.assignSubBagMember(
                        bag,
                        pattern_members,
                        p_idx,
                        subst,
                        used,
                        solutions,
                        dest,
                        scratch,
                    );
                }
            },
            .binder => |binder_idx| {
                // A binder the structured members already bound can only
                // take a sub-multiset that denotes its class: enumerate
                // those from the class itself rather than every subset
                // (each of which would be materialized just to be
                // rejected — exponential node growth on long sums).
                if (subst[binder_idx]) |existing| {
                    try self.assignPreboundBinder(
                        bag,
                        pattern_members,
                        p_idx,
                        subst,
                        used,
                        allow_extension,
                        solutions,
                        binder_idx,
                        existing,
                        dest,
                        scratch,
                    );
                    return;
                }
                // A sole trailing unbound binder takes the full residual
                // outright when subset choices are provably redundant: an
                // exact-cover match (no extension) leaves it no other
                // option, and a residual-only binder makes every
                // subset/extension split splice-equivalent to the full
                // residual (see binderResidualOnly).
                if (p_idx == pattern_members.len - 1 and
                    subst[binder_idx] == null and
                    (!allow_extension or
                        self.binderResidualOnly(
                            bag.term_id,
                            @intCast(binder_idx),
                        )))
                {
                    var residual: std.ArrayListUnmanaged(usize) = .empty;
                    for (used, 0..) |is_used, i| {
                        if (!is_used) try residual.append(scratch, i);
                    }
                    if (residual.items.len == 0) return;
                    for (residual.items) |i| used[i] = true;
                    defer for (residual.items) |i| {
                        used[i] = false;
                    };
                    try self.applyBinderSubset(
                        bag,
                        pattern_members,
                        p_idx,
                        subst,
                        used,
                        allow_extension,
                        solutions,
                        binder_idx,
                        residual.items,
                        dest,
                        scratch,
                    );
                    return;
                }
                var chosen: std.ArrayListUnmanaged(usize) = .empty;
                try self.enumerateBinderSubsets(
                    bag,
                    pattern_members,
                    p_idx,
                    subst,
                    used,
                    allow_extension,
                    solutions,
                    binder_idx,
                    0,
                    &chosen,
                    dest,
                    scratch,
                );
            },
        }
    }

    /// Assign a binder member whose binding is already fixed. A single
    /// unused member matches when its class is compatible; a multi-member
    /// sub-multiset matches only when the bound class already holds a
    /// same-head bag node over exactly those members (a sub-bag not yet
    /// in the graph cannot be equal to anything), so the candidates are
    /// the bound class's bag nodes, covered from the unused positions.
    /// `class_index` is round-start state: a candidate minted mid-round
    /// is simply picked up next round.
    fn assignPreboundBinder(
        self: *EGraph,
        bag: ENode.Bag,
        pattern_members: []const TemplateExpr,
        p_idx: usize,
        subst: []?Child,
        used: []bool,
        allow_extension: bool,
        solutions: *std.ArrayListUnmanaged(BagSolution),
        binder_idx: usize,
        existing: Child,
        dest: std.mem.Allocator,
        scratch: std.mem.Allocator,
    ) error{OutOfMemory}!void {
        for (0..bag.members.len) |idx| {
            if (used[idx]) continue;
            // Occurrence dedup, as in enumerateBinderSubsets.
            if (idx > 0 and !used[idx - 1] and
                self.find(bag.members[idx - 1]) == self.find(bag.members[idx]))
            {
                continue;
            }
            if (!self.bindingsCompatible(
                existing,
                .{ .class = bag.members[idx] },
            )) continue;
            if (self.ac_budget_remaining == 0) {
                self.ac_budget_hit = true;
                return;
            }
            self.ac_budget_remaining -= 1;
            used[idx] = true;
            defer used[idx] = false;
            try self.applyBinderSubset(
                bag,
                pattern_members,
                p_idx,
                subst,
                used,
                allow_extension,
                solutions,
                binder_idx,
                &.{idx},
                dest,
                scratch,
            );
        }
        const class = switch (existing) {
            .class => |c| c,
            .bound => return,
        };
        try scan_cache.noteRead(self, class);
        const candidates = self.class_index.get(self.find(class)) orelse
            return;
        for (candidates.items) |node_id| {
            const sub = switch (self.nodes.items[node_id].node) {
                .bag => |b| b,
                else => continue,
            };
            if (sub.term_id != bag.term_id) continue;
            if (sub.members.len < 2 or sub.members.len > bag.members.len)
                continue;
            var chosen: std.ArrayListUnmanaged(usize) = .empty;
            defer for (chosen.items) |idx| {
                used[idx] = false;
            };
            var covered = true;
            for (sub.members) |sub_member| {
                try scan_cache.noteRead(self, sub_member);
                const want = self.find(sub_member);
                var found = false;
                for (0..bag.members.len) |idx| {
                    if (used[idx]) continue;
                    if (self.find(bag.members[idx]) != want) continue;
                    used[idx] = true;
                    try chosen.append(scratch, idx);
                    found = true;
                    break;
                }
                if (!found) {
                    covered = false;
                    break;
                }
            }
            if (!covered) continue;
            if (self.ac_budget_remaining == 0) {
                self.ac_budget_hit = true;
                return;
            }
            self.ac_budget_remaining -= 1;
            // The rule instance shows every copy of the binder as one
            // term. A copy over other members than the binder's first
            // multi-member copy is another bag of the class (`1 + x` and
            // `1 + y` with `x`, `y` apart): the matched node cannot show
            // the instance, so the claim regroups into one member of the
            // node's nested twin, as a dissolved member's does.
            const roots = try self.sortedRoots(scratch, sub.members);
            const copied = self.copy_stack.items.len;
            const claimed = self.subbag_stack.items.len;
            defer self.copy_stack.shrinkRetainingCapacity(copied);
            defer self.subbag_stack.shrinkRetainingCapacity(claimed);
            if (self.firstCopy(binder_idx)) |first| {
                if (allow_extension and !std.mem.eql(EClassId, first, roots)) {
                    try self.subbag_stack.append(self.allocator, .{
                        .class = self.find(class),
                        .node = node_id,
                    });
                }
            } else {
                try self.copy_stack.append(self.allocator, .{
                    .binder = binder_idx,
                    .roots = roots,
                });
            }
            try self.applyBinderSubset(
                bag,
                pattern_members,
                p_idx,
                subst,
                used,
                allow_extension,
                solutions,
                binder_idx,
                chosen.items,
                dest,
                scratch,
            );
        }
    }

    const Slot = struct {
        root: EClassId,
        pos: usize,

        fn less(_: void, a: Slot, b: Slot) bool {
            if (a.root != b.root) return a.root < b.root;
            return a.pos < b.pos;
        }
    };

    /// Leftmost unused position of `root` in a root-sorted slot table.
    fn firstUnusedSlot(slots: []const Slot, root: EClassId, used: []const bool) ?usize {
        var lo: usize = 0;
        var hi: usize = slots.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (slots[mid].root < root) lo = mid + 1 else hi = mid;
        }
        while (lo < slots.len and slots[lo].root == root) : (lo += 1) {
            if (!used[slots[lo].pos]) return slots[lo].pos;
        }
        return null;
    }

    /// The match-time dual of splicing. Interning dissolves a member
    /// class's same-head bag into the enclosing bag, so a structured
    /// pattern member no longer sees that class as ONE member: with the
    /// hypothesis `x + y = -w` over the seeded sum `x + y + w + v`, `-a`
    /// of `a + -a = 0` has nothing to match although the class of
    /// `x + y` holds `-w`. Here the member may instead claim a
    /// sub-multiset of the unused positions that covers a same-head bag
    /// of such a class and match the pattern against the class. The
    /// candidates are the graph's own bags (`subbag_lists`: classes that
    /// also hold other structure, the ones `nestedView` keeps a nested
    /// node for), never an enumeration of subsets; a class that holds
    /// no application or bag of the pattern head is skipped before any
    /// solve, and each remaining candidate is charged like any other
    /// assignment step. The claim is recorded with the
    /// solution; `applyMatch` folds it back into the matched node's
    /// nested twin and anchors the union there, so the explanation reads
    /// exactly as for a rule fired on a nested node the intern kept.
    fn assignSubBagMember(
        self: *EGraph,
        bag: ENode.Bag,
        pattern_members: []const TemplateExpr,
        p_idx: usize,
        subst: []?Child,
        used: []bool,
        solutions: *std.ArrayListUnmanaged(BagSolution),
        dest: std.mem.Allocator,
        scratch: std.mem.Allocator,
    ) error{OutOfMemory}!void {
        const pattern = pattern_members[p_idx];
        const head = pattern.app.term_id;
        // Unused positions by root (root-sorted, positions ascending
        // within a root): a candidate's cover is a lookup per member
        // instead of a member scan, and the leftmost unused occurrence
        // of each root — the one the direct arm's dedup claims — is the
        // first entry of its run.
        var slots: std.ArrayListUnmanaged(Slot) = .empty;
        for (bag.members, 0..) |member, idx| {
            if (used[idx]) continue;
            try slots.append(scratch, .{
                .root = self.find(member),
                .pos = idx,
            });
        }
        if (slots.items.len < 2) return;
        std.mem.sort(Slot, slots.items, {}, Slot.less);
        const bag_root: ?EClassId = if (self.match_bag) |node_id|
            self.find(self.nodes.items[node_id].class)
        else
            null;
        var run_start: usize = 0;
        while (run_start < slots.items.len) {
            const root = slots.items[run_start].root;
            var run_end = run_start + 1;
            while (run_end < slots.items.len and
                slots.items[run_end].root == root) : (run_end += 1)
            {}
            defer run_start = run_end;
            // A candidate is listed under its least member root, so it
            // is visited once, at that root's run.
            try scan_cache.noteRead(self, root);
            try scan_cache.noteList(self, scan_cache.listToken(bagKey(bag.term_id, root), head));
            const list = self.subbag_lists.get(
                bagKey(bag.term_id, root),
            ) orelse continue;
            for (list.items) |cand_id| {
                const sub = self.nodes.items[cand_id].node.bag;
                if (sub.members.len > slots.items.len) continue;
                const cand_root = self.find(self.nodes.items[cand_id].class);
                // Folding the bag into a member of its own class would
                // make the twin self-containing — the mirror image of
                // the cyclic entries the splice index drops. (Classes only
                // join, so this refusal stands: no read to record.)
                if (cand_root == bag_root) continue;
                // The class must hold an application or a bag of the
                // pattern head, or the solve below cannot succeed.
                const kinds = self.class_kinds.get(cand_root) orelse continue;
                if (std.mem.indexOfScalar(
                    u32,
                    kinds.heads.items,
                    head,
                ) == null) continue;
                if (self.ac_budget_remaining == 0) {
                    self.ac_budget_hit = true;
                    return;
                }
                self.ac_budget_remaining -= 1;
                // Cover the candidate's members from the unused positions.
                var chosen: std.ArrayListUnmanaged(usize) = .empty;
                defer for (chosen.items) |i| {
                    used[i] = false;
                };
                var covered = true;
                for (sub.members) |sub_member| {
                    try scan_cache.noteRead(self, sub_member);
                    const want = self.find(sub_member);
                    const pos = firstUnusedSlot(slots.items, want, used) orelse {
                        covered = false;
                        break;
                    };
                    used[pos] = true;
                    try chosen.append(scratch, pos);
                }
                if (!covered) continue;
                const pairs = try scratch.alloc(PatternPair, 1);
                pairs[0] = .{
                    .pattern = pattern,
                    .child = .{ .class = cand_root },
                };
                const probe = try scratch.dupe(?Child, subst);
                var partial: std.ArrayListUnmanaged([]const ?Child) = .empty;
                try self.solvePairs(
                    pairs,
                    0,
                    probe,
                    &partial,
                    scratch,
                    scratch,
                );
                if (partial.items.len == 0) continue;
                try self.subbag_stack.append(self.allocator, .{
                    .class = cand_root,
                    .node = cand_id,
                });
                defer _ = self.subbag_stack.pop();
                for (partial.items) |candidate| {
                    const next = try scratch.dupe(?Child, candidate);
                    try self.assignBagMembers(
                        bag,
                        pattern_members,
                        p_idx + 1,
                        next,
                        used,
                        true,
                        solutions,
                        dest,
                        scratch,
                    );
                }
            }
        }
    }

    /// Enumerate nonempty sub-multisets of unused members (in position
    /// order) for one binder member: each subset is tried both as the
    /// binder's binding and as a prefix of a larger subset.
    fn enumerateBinderSubsets(
        self: *EGraph,
        bag: ENode.Bag,
        pattern_members: []const TemplateExpr,
        p_idx: usize,
        subst: []?Child,
        used: []bool,
        allow_extension: bool,
        solutions: *std.ArrayListUnmanaged(BagSolution),
        binder_idx: usize,
        start: usize,
        chosen: *std.ArrayListUnmanaged(usize),
        dest: std.mem.Allocator,
        scratch: std.mem.Allocator,
    ) error{OutOfMemory}!void {
        for (start..bag.members.len) |idx| {
            if (used[idx]) continue;
            // Occurrence dedup (see the structured-member arm): a subset
            // may pick a later occurrence of a class only when every
            // earlier equal-class occurrence is already used, so each
            // distinct class sub-multiset is enumerated exactly once.
            if (idx > 0 and !used[idx - 1] and
                self.find(bag.members[idx - 1]) == self.find(bag.members[idx]))
            {
                continue;
            }
            if (self.ac_budget_remaining == 0) {
                self.ac_budget_hit = true;
                return;
            }
            self.ac_budget_remaining -= 1;
            try chosen.append(scratch, idx);
            used[idx] = true;
            try self.applyBinderSubset(
                bag,
                pattern_members,
                p_idx,
                subst,
                used,
                allow_extension,
                solutions,
                binder_idx,
                chosen.items,
                dest,
                scratch,
            );
            try self.enumerateBinderSubsets(
                bag,
                pattern_members,
                p_idx,
                subst,
                used,
                allow_extension,
                solutions,
                binder_idx,
                idx + 1,
                chosen,
                dest,
                scratch,
            );
            used[idx] = false;
            _ = chosen.pop();
        }
    }

    /// The member roots of `binder`'s first multi-member copy in the bag
    /// assignment in progress; null before it has one.
    fn firstCopy(self: *const EGraph, binder: usize) ?[]const EClassId {
        for (self.copy_stack.items) |copy| {
            if (copy.binder == binder) return copy.roots;
        }
        return null;
    }

    fn sortedRoots(
        self: *const EGraph,
        scratch: std.mem.Allocator,
        members: []const EClassId,
    ) ![]const EClassId {
        const roots = try scratch.alloc(EClassId, members.len);
        for (members, roots) |member, *root| root.* = self.find(member);
        std.mem.sort(EClassId, roots, {}, std.sort.asc(EClassId));
        return roots;
    }

    /// Bind one binder member to the chosen sub-multiset: the member's
    /// class for a singleton, a lazily-materialized sub-bag class
    /// otherwise. Continues the assignment on success.
    fn applyBinderSubset(
        self: *EGraph,
        bag: ENode.Bag,
        pattern_members: []const TemplateExpr,
        p_idx: usize,
        subst: []?Child,
        used: []bool,
        allow_extension: bool,
        solutions: *std.ArrayListUnmanaged(BagSolution),
        binder_idx: usize,
        chosen: []const usize,
        dest: std.mem.Allocator,
        scratch: std.mem.Allocator,
    ) error{OutOfMemory}!void {
        const binding: Child = if (chosen.len == 1)
            .{ .class = bag.members[chosen[0]] }
        else blk: {
            // Scratch-backed shape: addWith copies the canonical members
            // into the egraph arena only if the sub-bag is actually new.
            const members = try scratch.alloc(EClassId, chosen.len);
            for (chosen, 0..) |member_idx, i| {
                members[i] = bag.members[member_idx];
            }
            const shape = ENode{ .bag = .{
                .term_id = bag.term_id,
                .members = members,
            } };
            const sub_class = try self.addWith(shape, scratch);
            try scan_cache.noteRead(self, sub_class);
            break :blk .{ .class = sub_class };
        };
        if (subst[binder_idx]) |existing| {
            if (!self.bindingsCompatible(existing, binding)) return;
            try self.assignBagMembers(
                bag,
                pattern_members,
                p_idx + 1,
                subst,
                used,
                allow_extension,
                solutions,
                dest,
                scratch,
            );
        } else {
            subst[binder_idx] = self.normalizeBinding(binding);
            defer subst[binder_idx] = null;
            const copied = self.copy_stack.items.len;
            defer self.copy_stack.shrinkRetainingCapacity(copied);
            if (chosen.len > 1) {
                const members = try scratch.alloc(EClassId, chosen.len);
                for (chosen, 0..) |member_idx, i| members[i] = bag.members[member_idx];
                try self.copy_stack.append(self.allocator, .{
                    .binder = binder_idx,
                    .roots = try self.sortedRoots(scratch, members),
                });
            }
            const saved_landing = self.ac_landing;
            defer self.ac_landing = saved_landing;
            if (allow_extension and chosen.len > 1) {
                if (self.ac_active_target) |target| {
                    if (target == .binder and target.binder == binder_idx) {
                        const members = try scratch.alloc(EClassId, chosen.len);
                        for (chosen, 0..) |member_idx, i| {
                            members[i] = bag.members[member_idx];
                        }
                        self.ac_landing = members;
                    }
                }
            }
            try self.assignBagMembers(
                bag,
                pattern_members,
                p_idx + 1,
                subst,
                used,
                allow_extension,
                solutions,
                dest,
                scratch,
            );
        }
    }

    /// Top-down e-matching with substitution threading (microegg's
    /// starting point). Binders bind classes (canonical) or bound atoms;
    /// an application pattern against a class child branches over the
    /// class's member nodes with a re-stacked worklist.
    pub fn solvePairs(
        self: *EGraph,
        pairs: []const PatternPair,
        idx: usize,
        subst: []?Child,
        solutions: *std.ArrayListUnmanaged([]const ?Child),
        dest: std.mem.Allocator,
        scratch: std.mem.Allocator,
    ) !void {
        if (idx == pairs.len) {
            const copy = try dest.dupe(?Child, subst);
            try solutions.append(dest, copy);
            return;
        }
        const pair = pairs[idx];
        try scan_cache.noteChildRead(self, pair.child);
        switch (pair.pattern) {
            .binder => |binder_idx| {
                if (subst[binder_idx]) |existing| {
                    if (!self.bindingsCompatible(existing, pair.child)) {
                        return;
                    }
                    try self.solvePairs(
                        pairs,
                        idx + 1,
                        subst,
                        solutions,
                        dest,
                        scratch,
                    );
                } else {
                    subst[binder_idx] = self.normalizeBinding(pair.child);
                    try self.solvePairs(
                        pairs,
                        idx + 1,
                        subst,
                        solutions,
                        dest,
                        scratch,
                    );
                    subst[binder_idx] = null;
                }
            },
            .app => |pattern_app| switch (pair.child) {
                .bound => return,
                .class => |class| {
                    const root = self.find(class);
                    // Cycle guard: a structured subpattern descending
                    // into the ANCHOR's own class is matching the
                    // anchor inside itself — only possible once a class
                    // contains a node built over the class (a vacuous
                    // substitution image `[x/z]p ~ p`, or a pool
                    // equation merging a term with its own subterm).
                    // Such a class can still hold finite members that
                    // legitimately match, so the descent proceeds — but
                    // only over members OLDER than the anchor node.
                    // Anything the current saturation's own fires mint
                    // through this anchor is appended later, so the age
                    // filter breaks the debris loop where each pass
                    // re-derives a one-level-deeper image of the
                    // previous mint (the mint outruns the collapse that
                    // proves it redundant by one iteration). Skipping a
                    // younger candidate is conservative, so it counts
                    // as a budget-style trip against forced negatives.
                    const anchor_cap: ?ENodeId = cap: {
                        const anchor = self.match_anchor orelse
                            break :cap null;
                        break :cap if (root == anchor.root)
                            anchor.node
                        else
                            null;
                    };
                    const members = self.class_index.get(root) orelse return;
                    for (members.items) |member_id| {
                        switch (self.nodes.items[member_id].node) {
                            .leaf => continue,
                            .app => |member| {
                                if (member.term_id != pattern_app.term_id) {
                                    continue;
                                }
                                if (member.children.len !=
                                    pattern_app.args.len)
                                {
                                    continue;
                                }
                                if (anchor_cap) |cap_node| {
                                    if (member_id >= cap_node) {
                                        self.ac_match_capped_total += 1;
                                        continue;
                                    }
                                }
                                // Per-candidate charge (the tree analogue
                                // of the bag arms' enumeration charges):
                                // a nested pattern against merge-heavy
                                // classes branches here, members ^ depth
                                // worklist allocations that all live until
                                // the (rule, node) call returns. Every
                                // solution and every recursion passes
                                // through a charged candidate, so this
                                // bounds the whole tree enumeration.
                                if (self.ac_budget_remaining == 0) {
                                    self.ac_budget_hit = true;
                                    return;
                                }
                                self.ac_budget_remaining -= 1;
                                const extended = try scratch.alloc(
                                    PatternPair,
                                    pattern_app.args.len +
                                        (pairs.len - idx - 1),
                                );
                                for (
                                    pattern_app.args,
                                    member.children,
                                    0..,
                                ) |p, c, i| {
                                    extended[i] = .{
                                        .pattern = p,
                                        .child = c,
                                    };
                                }
                                @memcpy(
                                    extended[pattern_app.args.len..],
                                    pairs[idx + 1 ..],
                                );
                                try self.solvePairs(
                                    extended,
                                    0,
                                    subst,
                                    solutions,
                                    dest,
                                    scratch,
                                );
                            },
                            // A same-head sub-pattern against a bag
                            // member: AC match with exact cover (no
                            // extension below the rewrite root), then
                            // chain the rest of the worklist under each
                            // solution.
                            .bag => |member_bag| {
                                if (member_bag.term_id !=
                                    pattern_app.term_id)
                                {
                                    continue;
                                }
                                for (member_bag.members) |m| try scan_cache.noteRead(self, m);
                                if (anchor_cap) |cap_node| {
                                    if (member_id >= cap_node) {
                                        self.ac_match_capped_total += 1;
                                        continue;
                                    }
                                }
                                // Same per-candidate charge as the app
                                // arm; the bag assignment below charges
                                // its own enumeration on top.
                                if (self.ac_budget_remaining == 0) {
                                    self.ac_budget_hit = true;
                                    return;
                                }
                                self.ac_budget_remaining -= 1;
                                var flat: std.ArrayListUnmanaged(
                                    TemplateExpr,
                                ) = .empty;
                                try self.flattenPattern(
                                    scratch,
                                    member_bag.term_id,
                                    pair.pattern,
                                    &flat,
                                );
                                if (flat.items.len >
                                    member_bag.members.len)
                                {
                                    continue;
                                }
                                std.mem.sort(
                                    TemplateExpr,
                                    flat.items,
                                    {},
                                    structuredFirst,
                                );
                                const probe = try scratch.dupe(
                                    ?Child,
                                    subst,
                                );
                                const used = try scratch.alloc(
                                    bool,
                                    member_bag.members.len,
                                );
                                @memset(used, false);
                                var bag_solutions: std.ArrayListUnmanaged(
                                    BagSolution,
                                ) = .empty;
                                try self.assignBagMembers(
                                    member_bag,
                                    flat.items,
                                    0,
                                    probe,
                                    used,
                                    false,
                                    &bag_solutions,
                                    scratch,
                                    scratch,
                                );
                                for (bag_solutions.items) |solution| {
                                    const next = try scratch.dupe(
                                        ?Child,
                                        solution.subst,
                                    );
                                    try self.solvePairs(
                                        pairs[idx + 1 ..],
                                        0,
                                        next,
                                        solutions,
                                        dest,
                                        scratch,
                                    );
                                }
                            },
                        }
                    }
                },
            },
        }
    }

    fn normalizeBinding(self: *const EGraph, child: Child) Child {
        return switch (child) {
            .class => |id| .{ .class = self.find(id) },
            .bound => child,
        };
    }

    pub fn bindingsCompatible(self: *const EGraph, a: Child, b: Child) bool {
        switch (a) {
            .class => |ac| switch (b) {
                .class => |bc| return self.find(ac) == self.find(bc),
                .bound => |leaf| return self.leafMatchesClass(leaf, ac),
            },
            .bound => |leaf| switch (b) {
                .class => |bc| return self.leafMatchesClass(leaf, bc),
                .bound => |bl| return leaf == bl,
            },
        }
    }

    fn leafMatchesClass(
        self: *const EGraph,
        leaf: LeafId,
        class: EClassId,
    ) bool {
        const leaf_class = self.leaf_classes.get(leaf) orelse return false;
        return self.find(leaf_class) == self.find(class);
    }

    const Instantiated = struct {
        class: EClassId,
        /// A member node anchoring the instance in the explanation forest:
        /// the instance node itself for an application target, the class's
        /// creating node for a bare binder target.
        node: ENodeId,
    };

    /// Instantiate a rule's target side over a substitution, adding the
    /// nodes it denotes. Returns null when the rule instance is ill-formed
    /// here (bound position without an atom binding); the match is skipped.
    pub fn instantiate(
        self: *EGraph,
        pattern: TemplateExpr,
        subst: []const ?Child,
    ) !?Instantiated {
        switch (pattern) {
            .binder => |binder_idx| {
                const binding = subst[binder_idx] orelse return null;
                const class = switch (binding) {
                    .class => |id| self.find(id),
                    .bound => |leaf| try self.leafClass(leaf),
                };
                const root = self.find(class);
                return .{ .class = root, .node = self.class_node.items[root] };
            },
            .app => |app| {
                if (app.args.len == 2 and self.ac_heads.contains(app.term_id)) {
                    // An AC-headed target is a bag pattern: its same-head
                    // spine flattens (as `flattenPattern` does for the
                    // matched side), and the instance is the bag of the
                    // flattened members' instances — the pattern-shaped
                    // node explain lays the pattern back over. Spine-
                    // internal applications are not subterms in the bag
                    // view and get no node of their own.
                    var flat: std.ArrayListUnmanaged(TemplateExpr) = .empty;
                    try self.flattenPattern(
                        self.allocator,
                        app.term_id,
                        pattern,
                        &flat,
                    );
                    const members = try self.allocator.alloc(
                        EClassId,
                        flat.items.len,
                    );
                    for (flat.items, 0..) |member, idx| {
                        const inst = (try self.instantiate(
                            member,
                            subst,
                        )) orelse return null;
                        members[idx] = inst.class;
                    }
                    const shape = ENode{ .bag = .{
                        .term_id = app.term_id,
                        .members = members,
                    } };
                    const class = try self.add(shape);
                    const node = (try self.lookupNode(shape)).?;
                    return .{ .class = class, .node = node };
                }
                const mask = self.bound_masks.get(app.term_id) orelse 0;
                const children = try self.allocator.alloc(
                    Child,
                    app.args.len,
                );
                for (app.args, 0..) |arg, idx| {
                    const is_bound = idx < 64 and
                        (mask >> @intCast(idx)) & 1 == 1;
                    if (is_bound) {
                        const binder_idx = switch (arg) {
                            .binder => |b| b,
                            .app => return null,
                        };
                        const binding = subst[binder_idx] orelse return null;
                        switch (binding) {
                            .bound => |leaf| {
                                children[idx] = .{ .bound = leaf };
                            },
                            .class => return null,
                        }
                    } else {
                        const inst = (try self.instantiate(
                            arg,
                            subst,
                        )) orelse return null;
                        children[idx] = .{ .class = inst.class };
                    }
                }
                const shape = ENode{ .app = .{
                    .term_id = app.term_id,
                    .children = children,
                } };
                const class = try self.add(shape);
                const node = (try self.lookupNode(shape)).?;
                return .{ .class = class, .node = node };
            },
        }
    }

    /// Class of a leaf atom used in a regular (term) position, creating it
    /// on first use.
    fn leafClass(self: *EGraph, leaf: LeafId) !EClassId {
        if (self.leaf_classes.get(leaf)) |class| return self.find(class);
        return try self.add(.{ .leaf = leaf });
    }

    /// The graph's `History`, worked out again only when the graph has
    /// changed since: the driver asks for many proofs of one graph.
    fn historyNow(self: *EGraph) error{OutOfMemory}!*History {
        const stamp = HistoryStamp{
            .clock = self.clock,
            .nodes = self.nodes.items.len,
            .alt_edges = self.alt_edges.items.len,
        };
        if (self.history) |kept| {
            if (std.meta.eql(kept.stamp, stamp)) return kept.history;
        }
        const history = try self.allocator.create(History);
        history.* = try History.init(self);
        self.history = .{ .stamp = stamp, .history = history };
        return history;
    }

    /// Produce the term-level conversion path from `from` to `to` (both
    /// resolved terms over graph nodes, typically the two seed formulas):
    /// a sequence of single-rule rewrite steps at positions whose
    /// sequential application transforms `from` into exactly `to`. Returns
    /// null when the two terms are not in one class or the explanation
    /// exceeds the caps (a clean miss for the caller, never a wrong path).
    /// `rules` must be the slice passed to `saturate`.
    pub fn explain(
        self: *EGraph,
        rules: []const Rule,
        from: *const Term,
        to: *const Term,
        opts: ExplainOptions,
    ) !?[]const Step {
        self.explain_blocked = null;
        self.explain_out_of_scope = null;
        const from_class = self.nodes.items[from.node].class;
        const to_class = self.nodes.items[to.node].class;
        if (!self.sameClass(from_class, to_class)) return null;
        try self.buildClassIndex();
        var ctx = explain_mod.ExplainCtx{
            .eg = self,
            .rules = rules,
            .opts = opts,
            .history = try self.historyNow(),
        };
        if (!try ctx.explainTerms(from, to, &.{})) return null;
        return ctx.steps.items;
    }

    /// Re-pair a seed-time term's bag children with its nodes' current
    /// member order (members re-sort as unions land). Children are
    /// reused verbatim; only the bag-level pairing moves. Null when no
    /// pairing exists. The driver refreshes the goal and pool seed terms
    /// once saturation stops, so that extraction and lowering both start
    /// from the same aligned term. (Re-adding the written formula instead
    /// would intern straight to canonical form and lose the written tree
    /// whenever a member's class has meanwhile acquired a same-head bag.)
    pub fn refreshTerm(
        self: *EGraph,
        term: *const Term,
    ) error{OutOfMemory}!?*const Term {
        return try explain_mod.refreshTerm(self, term);
    }
};

test "incremental bag refresh sees an edge lost to a class absorbed later in the same batch" {
    var arena_state = ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    const sum_t: u32 = 1;
    try eg.ac_heads.put(eg.allocator, sum_t, {});
    try eg.congr_heads.put(eg.allocator, sum_t, {});
    const build = struct {
        fn leaf(g: *EGraph, id: LeafId) !EClassId {
            return g.add(.{ .leaf = id });
        }
        fn sum(g: *EGraph, a: EClassId, b: EClassId) !EClassId {
            return g.add(.{ .app = .{ .term_id = sum_t, .children = &.{
                .{ .class = a },
                .{ .class = b },
            } } });
        }
    };
    const just: Justification = .{ .congruence = .{ .left = 0, .right = 0 } };

    // A's sum is the oldest, so it is the node A keeps when B joins it.
    const a = try build.sum(&eg, try build.leaf(&eg, 1), try build.leaf(&eg, 2));
    // B, M and C hold sums with members M, C and B: a cycle of three.
    const b0 = try build.leaf(&eg, 3);
    const m0 = try build.leaf(&eg, 4);
    const c0 = try build.leaf(&eg, 5);
    const b = try build.sum(&eg, m0, try build.leaf(&eg, 6));
    const m = try build.sum(&eg, c0, try build.leaf(&eg, 7));
    const c = try build.sum(&eg, b0, try build.leaf(&eg, 8));
    _ = try eg.merge(b0, b, just);
    _ = try eg.merge(m0, m, just);
    _ = try eg.merge(c0, c, just);
    const r = try build.leaf(&eg, 9);
    _ = try eg.rebuild();
    try eg.parentIndexCatchUp();
    try std.testing.expect(eg.bag_cyclic.contains(EGraph.bagKey(sum_t, eg.find(c))));

    // One batch of unions breaks the cycle: B joins A, whose sum lacks
    // B's edge to M, and then M joins R, which holds no sum. C's sum
    // never moves, yet it must leave the cyclic set.
    _ = try eg.merge(eg.find(b), eg.find(a), just);
    _ = try eg.merge(eg.find(m), r, just);
    _ = try eg.rebuildIncremental();
    try std.testing.expect(!eg.bag_cyclic.contains(EGraph.bagKey(sum_t, eg.find(c))));
    try eg.expectIncrementalMatchesFull();
}

test "incremental rebuilds after single unions match a full rebuild at every step" {
    var arena_state = ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    const sum_t: u32 = 1;
    const f_t: u32 = 2;
    try eg.ac_heads.put(eg.allocator, sum_t, {});
    try eg.congr_heads.put(eg.allocator, sum_t, {});
    try eg.congr_heads.put(eg.allocator, f_t, {});
    const build = struct {
        fn leaf(g: *EGraph, id: LeafId) !EClassId {
            return g.add(.{ .leaf = id });
        }
        fn app(g: *EGraph, head: u32, a: EClassId, b: EClassId) !EClassId {
            return g.add(.{ .app = .{ .term_id = head, .children = &.{
                .{ .class = a },
                .{ .class = b },
            } } });
        }
    };
    const just: Justification = .{ .congruence = .{ .left = 0, .right = 0 } };

    // Leaves, sums over them, applications over the sums, and sums over
    // those: unions below propagate by congruence, splice sums into
    // sums, and close cycles through sums.
    var leaves: [6]EClassId = undefined;
    for (&leaves, 0..) |*leaf, i| leaf.* = try build.leaf(&eg, @intCast(i + 1));
    const s01 = try build.app(&eg, sum_t, leaves[0], leaves[1]);
    const s23 = try build.app(&eg, sum_t, leaves[2], leaves[3]);
    const s45 = try build.app(&eg, sum_t, leaves[4], leaves[5]);
    const f1 = try build.app(&eg, f_t, s01, leaves[2]);
    const f2 = try build.app(&eg, f_t, s23, leaves[2]);
    const t1 = try build.app(&eg, sum_t, f1, s45);
    const t2 = try build.app(&eg, sum_t, f2, leaves[4]);
    _ = try build.app(&eg, sum_t, t1, leaves[0]);
    _ = try eg.rebuild();

    // Each union, then the incremental rebuild, then the check (which
    // leaves the graph fully rebuilt for the next step).
    const steps = [_][2]EClassId{
        .{ s01, s23 }, // f1 ~ f2 by congruence
        .{ leaves[5], t2 }, // s45 now holds t2's sum: a splice
        .{ leaves[1], t1 }, // s01's member is t1, whose sum reaches s01: a cycle
        .{ leaves[3], leaves[4] },
        .{ s45, leaves[0] }, // the cycle's sums meet a leaf
    };
    for (steps) |pair| {
        try eg.parentIndexCatchUp();
        _ = try eg.merge(pair[0], pair[1], just);
        _ = try eg.rebuildIncremental();
        try eg.expectIncrementalMatchesFull();
    }
}

test {
    _ = @import("egraph/tests.zig");
}
