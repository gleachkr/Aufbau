const std = @import("std");
const ArenaAllocator = @import("../arena_allocator.zig").ArenaAllocator;
const GlobalEnv = @import("../env.zig").GlobalEnv;
const ExprId = @import("../expr.zig").ExprId;
const TheoremContext = @import("../expr.zig").TheoremContext;
const PureReprKey = @import("../expr.zig").PureReprKey;
const DefCacheKey = @import("../expr.zig").DefCacheKey;
const RewriteRegistry = @import("../rewrite_registry.zig").RewriteRegistry;
const Canonicalizer = @import("../normalizer.zig").Canonicalizer;
const PackedKeyMap = @import("../containers.zig").PackedKeyMap;
const Types = @import("./types.zig");
const SymbolicExpr = Types.SymbolicExpr;

/// Structural equality of two `SymbolicExpr` values, comparing `app` children
/// by *pointer*. This is exact when children are themselves interned (the
/// bottom-up construction in `allocSymbolic` guarantees canonical children in
/// the common case): interned children make structural equality equivalent to
/// pointer equality. When a child is not interned (e.g. a tree cloned in from a
/// seed via `cloneSymbolicExpr`), pointer comparison merely under-dedupes — it
/// keeps the two nodes distinct, which is always sound (never a false merge).
fn symbolicShallowEql(a: SymbolicExpr, b: SymbolicExpr) bool {
    return switch (a) {
        .binder => |x| b == .binder and b.binder == x,
        .fixed => |x| b == .fixed and b.fixed == x,
        .dummy => |x| b == .dummy and b.dummy == x,
        .app => |ax| b == .app and ax.term_id == b.app.term_id and
            ax.args.len == b.app.args.len and blk: {
            for (ax.args, b.app.args) |pa, pb| {
                if (pa != pb) break :blk false;
            }
            break :blk true;
        },
    };
}

/// Hash-cons table over the context's scratch-arena `SymbolicExpr` nodes.
/// Keyed by the interned node pointer; hash is the node's cached structural
/// hash (`Types.symbolicHash`, O(1) for `app`). See `internSymbolic`.
const SymbolicInternContext = struct {
    pub fn hash(_: SymbolicInternContext, key: *const SymbolicExpr) u64 {
        return Types.symbolicHash(key);
    }
    pub fn eql(
        _: SymbolicInternContext,
        a: *const SymbolicExpr,
        b: *const SymbolicExpr,
    ) bool {
        return symbolicShallowEql(a.*, b.*);
    }
};

/// Adapter letting `getOrPutAdapted` probe the intern table with a by-value
/// `SymbolicExpr` (the candidate node) without allocating it first, so a hit
/// costs zero arena bytes.
const SymbolicInternAdapter = struct {
    pub fn hash(_: SymbolicInternAdapter, key: SymbolicExpr) u64 {
        return Types.symbolicHash(&key);
    }
    pub fn eql(
        _: SymbolicInternAdapter,
        key: SymbolicExpr,
        stored: *const SymbolicExpr,
    ) bool {
        return symbolicShallowEql(key, stored.*);
    }
};

/// The value is the node's memoized `transparent_match.fixedSymbolicDeps`,
/// null until first asked.
const SymbolicInternMap = std.HashMapUnmanaged(
    *const SymbolicExpr,
    ?u55,
    SymbolicInternContext,
    std.hash_map.default_max_load_percentage,
);

/// Key for the whole-template expansion memo: identity of a STABLE
/// `TemplateExpr` app node (its args slice ptr/len — templates live in
/// env/registry/view storage for the context lifetime) plus the subst's
/// interned child pointers. `symbolicFromTemplateSubst` is a pure function of
/// exactly these inputs (it reads no session state — fresh-dummy minting
/// happens in its callers, BEFORE the subst is built), and its output is the
/// canonical interned node, so key-equal returns the pointer-identical result
/// a rebuild would produce. Fresh dummy slots recur deterministically across
/// snapshot restores (`restoreMatchSnapshot` truncates
/// `symbolic_dummy_infos`), so recurring expansions carry the same `.dummy`
/// subst pointers and hit; diverging slots change the key and miss — no
/// up-to-alpha reasoning involved (that refuted lever is unrelated).
pub const TemplateSubstMemoKey = struct {
    template_args_ptr: usize,
    template_args_len: usize,
    term_id: u32,
    subst: []const *const SymbolicExpr,

    fn computeHash(self: TemplateSubstMemoKey) u64 {
        var h = Types.mixHash(0x7E3A_9D4C_51B6_0F27, self.template_args_ptr);
        h = Types.mixHash(h, self.template_args_len);
        h = Types.mixHash(h, self.term_id);
        for (self.subst) |child| {
            h = Types.mixHash(h, @intFromPtr(child));
        }
        return h;
    }
};

const TemplateSubstMemoContext = struct {
    pub fn hash(_: TemplateSubstMemoContext, key: TemplateSubstMemoKey) u64 {
        return key.computeHash();
    }
    pub fn eql(
        _: TemplateSubstMemoContext,
        a: TemplateSubstMemoKey,
        b: TemplateSubstMemoKey,
    ) bool {
        if (a.template_args_ptr != b.template_args_ptr) return false;
        if (a.template_args_len != b.template_args_len) return false;
        if (a.term_id != b.term_id) return false;
        if (a.subst.len != b.subst.len) return false;
        for (a.subst, b.subst) |x, y| {
            if (x != y) return false;
        }
        return true;
    }
};

const TemplateSubstMemoMap = std.HashMapUnmanaged(
    TemplateSubstMemoKey,
    *const SymbolicExpr,
    TemplateSubstMemoContext,
    std.hash_map.default_max_load_percentage,
);

pub const SharedContext = struct {
    /// Caller-owned allocator. Used for results that escape this context
    /// (interner-owned arrays, and slices the caller frees itself, e.g.
    /// `RuleMatchSession.materializeOptionalBindings`). Do NOT route throwaway
    /// `SymbolicExpr` trees here — use `scratch()`.
    allocator: std.mem.Allocator,
    /// Per-context scratch arena for throwaway intermediate allocations (the
    /// `SymbolicExpr` nodes built during a match attempt). These never escape a
    /// `def_ops.Context` and are never freed individually, so they accumulate
    /// for the whole search under the caller's request arena. Routing them
    /// through this arena reclaims them at `deinit`, bounding peak memory.
    ///
    /// Stored by value: the arena holds no self-pointers until `allocator()` is
    /// called, and that is only ever called fresh via a stable `*SharedContext`
    /// (never captured before the construction-time copies settle), so copying
    /// the empty arena during `Context.init` is safe.
    scratch_arena: ArenaAllocator,
    /// Hash-cons table for scratch-arena `SymbolicExpr` nodes (see
    /// `internSymbolic`). Backing store lives on `allocator`; the interned
    /// nodes themselves live in `scratch_arena`. Empty at construction, so the
    /// by-value copy in `Context.init` is safe for the same reason the arena is
    /// (no self-pointers until first use via a stable `*SharedContext`).
    symbolic_intern: SymbolicInternMap = .empty,
    /// Whole-template expansion memo (see `TemplateSubstMemoKey` and
    /// `transparent_match.symbolicFromStableTemplateSubst`). Backing store on
    /// `allocator`, stored subst copies in `scratch_arena` — same lifetime
    /// discipline as the intern table. Empty at construction, so the by-value
    /// copy in `Context.init` is safe (no self-pointers until first use).
    template_subst_memo: TemplateSubstMemoMap = .empty,
    /// The plan `transparent_match.compareTransparent` found for each pair
    /// it proved convertible. A term may name a subterm twice (`pr a a`), so
    /// one comparison can meet a pair many times; each is planned once, and
    /// the plan that meets it again is the same node, which emission writes
    /// once. Plans live on `allocator`, so they outlive the map. Empty at
    /// construction, so the by-value copy in `Context.init` is safe.
    transparent_plans: PackedKeyMap(DefCacheKey, *const Types.ConversionPlan) = .empty,
    /// A meta in an actual expression matches any template part and fixes
    /// nothing (`transparent_match.holeyActual`): for a holey proof line, and
    /// for a goal read for the hints it gives inline minors. Off everywhere
    /// else, so search's metas keep their meaning.
    holes_match_anything: bool = false,
    /// One canonicalizer for every representative this context rebuilds,
    /// so the normal form of a subterm found under one ancestor serves the
    /// next. Created on first use; see `canonicalize`.
    canonicalizer: ?*Canonicalizer = null,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: ?*RewriteRegistry,

    pub fn init(
        allocator: std.mem.Allocator,
        theorem: *TheoremContext,
        env: *const GlobalEnv,
    ) SharedContext {
        return .{
            .allocator = allocator,
            .scratch_arena = ArenaAllocator.init(allocator),
            .theorem = theorem,
            .env = env,
            .registry = null,
        };
    }

    pub fn initWithRegistry(
        allocator: std.mem.Allocator,
        theorem: *TheoremContext,
        env: *const GlobalEnv,
        registry: *RewriteRegistry,
    ) SharedContext {
        return .{
            .allocator = allocator,
            .scratch_arena = ArenaAllocator.init(allocator),
            .theorem = theorem,
            .env = env,
            .registry = registry,
        };
    }

    /// The registry's normal form of `expr_id`, as a fresh `Canonicalizer`
    /// computes it. Only for a context with a registry.
    pub fn canonicalize(self: *SharedContext, expr_id: ExprId) !ExprId {
        const canonicalizer = try self.sharedCanonicalizer();
        return try canonicalizer.canonicalizeWithFreshBudget(expr_id);
    }

    /// Whether `lhs` and `rhs` differ only in the order, grouping and
    /// repeats of ACUI members; without a registry, whether they are equal.
    pub fn isRearrangement(
        self: *SharedContext,
        lhs: ExprId,
        rhs: ExprId,
    ) !bool {
        if (self.registry == null) return lhs == rhs;
        const canonicalizer = try self.sharedCanonicalizer();
        return try (try canonicalizer.support()).isRearrangement(lhs, rhs);
    }

    /// Whether two normal forms meet once defs are unfolded where they
    /// differ: the common-target search conversion uses, without its proof.
    /// Normal forms settle the ACUI laws and congruence, so two that differ
    /// meet only through a def. A def-headed bag member also sorts apart
    /// from its unfolding: `hyp (mono f) , hyp a` against
    /// `hyp (A. x ...) , hyp a` pairs differently placed members.
    /// Only for a context with a registry.
    pub fn meetThroughDefs(
        self: *SharedContext,
        lhs: ExprId,
        rhs: ExprId,
    ) !bool {
        const canonicalizer = try self.sharedCanonicalizer();
        const support = try canonicalizer.support();
        if (!support.isDefBearing(lhs) and !support.isDefBearing(rhs)) {
            return false;
        }
        return (try canonicalizer.buildCommonTargetWithFreshBudget(lhs, rhs)) != null;
    }

    /// `matched` when `other` only reorders its ACUI members: a binder
    /// matched up to the order of ACUI members keeps the order it was
    /// matched at. A representative or a normal form sorts them, and every
    /// proof between the two orders then pays for the sort.
    pub fn keepMatchedOrder(
        self: *SharedContext,
        matched: ExprId,
        other: ExprId,
    ) !ExprId {
        if (other != matched and try self.isRearrangement(matched, other)) {
            return matched;
        }
        return other;
    }

    fn sharedCanonicalizer(self: *SharedContext) !*Canonicalizer {
        if (self.canonicalizer) |canonicalizer| return canonicalizer;
        const created = try self.allocator.create(Canonicalizer);
        created.* = Canonicalizer.init(self.allocator, self.theorem, self.registry.?, self.env, {});
        self.canonicalizer = created;
        return created;
    }

    /// Allocator for throwaway intermediate `SymbolicExpr` trees. Reclaimed at
    /// `deinit`. Must only back allocations that do not escape this context.
    pub fn scratch(self: *SharedContext) std.mem.Allocator {
        return self.scratch_arena.allocator();
    }

    /// Hash-cons a `SymbolicExpr`: return the canonical scratch-arena node for
    /// this structure, allocating it only on first sight. Callers pass a fully
    /// built node value whose `app` children are themselves interned pointers
    /// and whose `app.hash` is already populated (see `allocSymbolic`), so the
    /// lookup is O(arity) with an O(1) hash.
    ///
    /// Sound to share across match sessions in this context because
    /// `SymbolicExpr` nodes are immutable, index-based values carrying no
    /// session-specific identity: `binder`/`dummy` are bare indices resolved
    /// against whichever session is currently matching, `fixed` is a stable
    /// interner `ExprId`, `app` is `term_id` + child pointers. (Contrast the
    /// materialized-representative cache, which embeds freshly minted theorem
    /// atoms and therefore cannot be shared — see the design note.)
    pub fn internSymbolic(
        self: *SharedContext,
        value: SymbolicExpr,
    ) !*const SymbolicExpr {
        const gop = try self.symbolic_intern.getOrPutAdapted(
            self.allocator,
            value,
            SymbolicInternAdapter{},
        );
        if (gop.found_existing) return gop.key_ptr.*;
        const node = try self.scratch().create(SymbolicExpr);
        node.* = value;
        gop.key_ptr.* = node;
        gop.value_ptr.* = null;
        return node;
    }

    /// Hash-cons an `app` node from a *borrowed* args slice (e.g. a caller's
    /// stack buffer). The args array is copied into the scratch arena only on a
    /// miss — so a hit costs zero arena bytes, unlike passing a pre-allocated
    /// scratch args slice to `internSymbolic` (which leaks that slice on a hit).
    /// The copied children are the same interned pointers, so the node's cached
    /// hash and pointer-based structural equality are unaffected.
    pub fn internSymbolicApp(
        self: *SharedContext,
        term_id: u32,
        args: []const *const SymbolicExpr,
    ) !*const SymbolicExpr {
        const hash = Types.computeAppHash(term_id, args);
        const probe = SymbolicExpr{ .app = .{
            .term_id = term_id,
            .args = args,
            .hash = hash,
        } };
        const gop = try self.symbolic_intern.getOrPutAdapted(
            self.allocator,
            probe,
            SymbolicInternAdapter{},
        );
        if (gop.found_existing) return gop.key_ptr.*;
        const owned = try self.scratch().dupe(*const SymbolicExpr, args);
        const node = try self.scratch().create(SymbolicExpr);
        node.* = .{ .app = .{
            .term_id = term_id,
            .args = owned,
            .hash = hash,
            .mentions = Types.computeAppMentions(args),
        } };
        gop.key_ptr.* = node;
        gop.value_ptr.* = null;
        return node;
    }

    /// The `fixedSymbolicDeps` memo slot of the interned node structurally
    /// equal to `node`, or null when there is none (a node cloned in from a
    /// seed). Looked up by content, not by pointer, so the key is always an
    /// arena node that lives as long as this context.
    pub fn fixedDepsSlot(self: *SharedContext, node: *const SymbolicExpr) ?*?u55 {
        return self.symbolic_intern.getPtrAdapted(node.*, SymbolicInternAdapter{});
    }

    /// Expansion-memo probe. Returns the memoized canonical node for this
    /// (stable template, subst) call, if the identical call was built before.
    pub fn templateSubstMemoGet(
        self: *const SharedContext,
        key: TemplateSubstMemoKey,
    ) ?*const SymbolicExpr {
        return self.template_subst_memo.get(key);
    }

    /// Record an expansion result. Copies the borrowed subst slice into the
    /// scratch arena so the stored key owns its pointers for the context
    /// lifetime (the caller's slice is a stack buffer or per-call scratch).
    pub fn templateSubstMemoPut(
        self: *SharedContext,
        key: TemplateSubstMemoKey,
        result: *const SymbolicExpr,
    ) !void {
        var owned = key;
        owned.subst = try self.scratch().dupe(*const SymbolicExpr, key.subst);
        try self.template_subst_memo.put(self.allocator, owned, result);
    }

    /// Session-independent representative memo, kept on the theorem so it
    /// outlives this context: in the memo the theorem shares with its clones
    /// (`TheoremContext.SharedMemo`) when both ids resolve in the root of the
    /// clone chain, else in `TheoremContext.pure_reprs`. Populated
    /// only when the input is placeholder-free and the computed
    /// representative came out plain (`.fixed`): then the whole rebuild →
    /// canonicalize → def-compress computation never reads match-session
    /// state (witnesses, bindings, dummy slots all enter only through
    /// placeholder resymbolization), so the entry is valid for every session
    /// on the theorem and survives `invalidateRepresentativeCaches`, which
    /// wipes the per-session caches on every binder assignment.
    fn pureReprKey(
        self: *const SharedContext,
        mode: Types.BindingMode,
        expr_id: ExprId,
    ) PureReprKey {
        return .{
            .expr = expr_id,
            .normalized = switch (mode) {
                .exact => unreachable,
                .transparent => false,
                .normalized => true,
            },
            .has_registry = self.registry != null,
        };
    }

    pub fn assertCacheIdentity(self: *const SharedContext) void {
        const registry_addr: usize = if (self.registry) |registry|
            @intFromPtr(registry)
        else
            0;
        self.theorem.assertDefOpsCacheIdentity(
            @intFromPtr(self.env),
            registry_addr,
        );
    }

    fn registryAddr(self: *const SharedContext) usize {
        return if (self.registry) |registry| @intFromPtr(registry) else 0;
    }

    pub fn pureRepresentativeGet(
        self: *SharedContext,
        mode: Types.BindingMode,
        expr_id: ExprId,
    ) ?ExprId {
        self.assertCacheIdentity();
        const key = self.pureReprKey(mode, expr_id);
        if (self.theorem.pure_reprs.get(key)) |repr| return repr;
        return self.theorem.sharedPureReprGet(key, @intFromPtr(self.env), self.registryAddr());
    }

    pub fn pureRepresentativePut(
        self: *SharedContext,
        mode: Types.BindingMode,
        expr_id: ExprId,
        repr: ExprId,
    ) !void {
        self.assertCacheIdentity();
        const key = self.pureReprKey(mode, expr_id);
        if (try self.theorem.sharedPureReprPut(
            key,
            repr,
            @intFromPtr(self.env),
            self.registryAddr(),
        )) return;
        try self.theorem.pure_reprs.put(self.theorem.allocator, key, repr);
    }

    pub fn exprIsPlaceholderFree(self: *SharedContext, expr_id: ExprId) bool {
        return self.theorem.firstPlaceholder(expr_id) == null;
    }

    pub fn deinit(self: *SharedContext) void {
        self.symbolic_intern.deinit(self.allocator);
        self.template_subst_memo.deinit(self.allocator);
        self.transparent_plans.deinit(self.allocator);
        if (self.canonicalizer) |canonicalizer| {
            canonicalizer.deinit();
            self.allocator.destroy(canonicalizer);
        }
        self.scratch_arena.deinit();
        self.* = undefined;
    }
};
