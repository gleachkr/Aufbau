const std = @import("std");
const ArenaAllocator = @import("../arena_allocator.zig").ArenaAllocator;
const expr_mod = @import("../expr.zig");
const ExprId = @import("../expr.zig").ExprId;
const PlaceholderId = @import("../expr.zig").PlaceholderId;
const TheoremContext = @import("../expr.zig").TheoremContext;
const GlobalEnv = @import("../env.zig").GlobalEnv;
const ParseRecovery = @import("../parse_recovery.zig");
const AssertionStmt = ParseRecovery.AssertionStmt;
const MM0Parser = ParseRecovery.MM0Parser;
const Expr = @import("../parsed_expr.zig").Expr;
const ProofScript = @import("../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
pub const Span = ProofScript.Span;
const RewriteRegistry = @import("../rewrite_registry.zig").RewriteRegistry;
const MetaStore = @import("./meta_store.zig").MetaStore;
const RuleCatalog = @import("../compiler/rule_catalog.zig");
const CompilerViews = @import("../views.zig");
const FreshSelect = @import("../compiler/fresh_select.zig");
const CompilerDiag = @import("../diag.zig");
const CheckedIr = @import("../checked_ir.zig");
const CheckedLines = CheckedIr.CheckedLines;
const Inference = @import("../compiler/inference.zig");
const Check = @import("../compiler/check.zig");
const Analyze = @import("../compiler/pipeline/analyze.zig");
const CompilerVars = @import("../compiler/vars.zig");
const ProviderStates = @import("./api.zig").States;

pub const NameExprMap = Check.NameExprMap;
pub const LabelIndexMap = Check.LabelIndexMap;
pub const FreshDecl = FreshSelect.FreshDecl;
pub const FreshenDecl = FreshSelect.FreshenDecl;
pub const ViewDecl = CompilerViews.ViewDecl;
pub const SortVarRegistry = CompilerVars.SortVarRegistry;

pub const Goal = union(enum) {
    concrete: ExprId,
    holey: *const Expr,
    implicit_whole_conclusion: ?ExprId,

    /// The goal as a line assertion checked in `theorem`, a holey goal
    /// interned there with its line holes.
    pub fn lineAssertion(
        self: Goal,
        theorem: *TheoremContext,
        env: *const GlobalEnv,
    ) !Check.LineAssertion {
        return switch (self) {
            .concrete => |expr| .{ .concrete = expr },
            .holey => |expr| .{ .holey = try Check.HoleyLine.init(theorem, env, expr, null) },
            .implicit_whole_conclusion => .implicit_whole_conclusion,
        };
    }

    pub fn expectedHint(self: Goal) ?ExprId {
        return switch (self) {
            .implicit_whole_conclusion => |hint| hint,
            else => null,
        };
    }

    /// The concrete goal expression, or the whole-conclusion hint when the goal
    /// is implicit. Null for a holey goal or a hintless implicit goal. Callers
    /// that must bail on those cases spell it `goal.concreteOrHint() orelse ...`.
    pub fn concreteOrHint(self: Goal) ?ExprId {
        return switch (self) {
            .concrete => |expr| expr,
            .implicit_whole_conclusion => |hint| hint,
            .holey => null,
        };
    }
};

pub const Context = struct {
    allocator: std.mem.Allocator,
    parser: *MM0Parser,
    env: *const GlobalEnv,
    registry: *RewriteRegistry,
    /// What the providers' directives recorded (`AutoRules.of`,
    /// `ConversionRules.of`).
    provider_states: *const ProviderStates,
    rule_catalog: *RuleCatalog.Catalog,
    fresh_bindings: *const std.AutoHashMap(u32, []const FreshDecl),
    freshen_bindings: *const std.AutoHashMap(u32, []const FreshenDecl),
    views: *const std.AutoHashMap(u32, ViewDecl),
    sort_vars: *const SortVarRegistry,
    assertion: AssertionStmt,
    labels: *const LabelIndexMap,
    checked: *CheckedLines,
    diag_scratch: *CompilerDiag.Scratch,
    rule_unify_cache: *Inference.RuleUnifyCache,
    /// The walk's named unknowns, as the checker reads them in explicit
    /// bindings.
    unknowns: ?*Check.Unknowns,
    available_rule_count: usize,

    /// Build the trusted checker's `RuleApplyContext` from this search context.
    /// `allocator` and `checked` vary per caller (probes run against a scratch
    /// checked-line buffer); every other field forwards verbatim. Keeping the
    /// mapping here means a new `RuleApplyContext` field is a one-line change,
    /// not a silent three-way drift across the search call sites.
    pub fn ruleApplyContext(
        self: *const Context,
        allocator: std.mem.Allocator,
        checked: *CheckedLines,
    ) Check.RuleApplyContext {
        return .{
            .allocator = allocator,
            .parser = self.parser,
            .env = self.env,
            .registry = self.registry,
            .rule_catalog = self.rule_catalog,
            .fresh_bindings = self.fresh_bindings,
            .freshen_bindings = self.freshen_bindings,
            .views = self.views,
            .sort_vars = self.sort_vars,
            .assertion = self.assertion,
            .labels = self.labels,
            .checked = checked,
            .diag_scratch = self.diag_scratch,
            .rule_unify_cache = self.rule_unify_cache,
            .unknowns = self.unknowns,
        };
    }
};

pub const AttemptOptions = struct {
    line_label: []const u8 = "<search>",
    assertion_span: Span = .{ .start = 0, .end = 0 },
    diagnostic_span: ?Span = null,
    counters: ?*SearchCounters = null,
};

pub const UnresolvedHypothesis = Check.UnresolvedHypothesis;

pub const ApplyCandidate = struct {
    allocator: std.mem.Allocator,
    rule_id: u32,
    rule_name: []const u8,
    declaration_order: usize,
    theorem: TheoremContext,
    /// The theorem's variables with those the probe named (a `@fresh`
    /// binder's pick from its `@vars` pool).
    theorem_vars: NameExprMap,
    bindings: []const ?ExprId,
    conclusion: ExprId,
    unresolved_hyps: []const UnresolvedHypothesis,

    pub fn deinit(self: *ApplyCandidate) void {
        self.allocator.free(self.bindings);
        self.allocator.free(self.unresolved_hyps);
        self.theorem_vars.deinit();
        self.theorem.deinit();
        self.* = undefined;
    }
};

pub const ApplyResults = struct {
    allocator: std.mem.Allocator,
    candidates: []ApplyCandidate,

    pub fn deinit(self: *ApplyResults) void {
        for (self.candidates) |*candidate| {
            candidate.deinit();
        }
        self.allocator.free(self.candidates);
        self.* = undefined;
    }
};

/// Name storage inside the `SearchCounters` block, which the bench copies BY
/// VALUE out of the search (`runFrontierSearch` returns it inside
/// `FrontierRun`) and prints only after `suggestionsAtSourceOffset` has freed
/// its per-call `work_arena`, which owns the names. Borrowing the arena slice
/// was a use-after-free that crashed `--counters` mode (task #63), so the name
/// bytes are copied inline. Longer names truncate, which only affects display.
pub const InlineName = struct {
    pub const cap: usize = 64;

    buf: [cap]u8 = undefined,
    len: usize = 0,

    pub fn set(self: *InlineName, name: []const u8) void {
        const n = @min(name.len, cap);
        @memcpy(self.buf[0..n], name[0..n]);
        self.len = n;
    }

    pub fn slice(self: *const InlineName) []const u8 {
        return self.buf[0..self.len];
    }
};

/// A sort whose `@vars` pool ran out during a search
/// (`SearchCounters.vars_pool_exhausted`).
pub const VarsPoolExhaustion = struct {
    sort_name: InlineName = .{},
    pool_size: usize = 0,

    pub fn of(sort_name: []const u8, pool_size: usize) VarsPoolExhaustion {
        var out: VarsPoolExhaustion = .{ .pool_size = pool_size };
        out.sort_name.set(sort_name);
        return out;
    }
};

/// How a search core run that found no proof ended
/// (`SearchCounters.core_end`).
pub const CoreEnd = enum {
    /// It searched every depth up to `max_depth`, so the proof may be
    /// deeper.
    depth_limit,
    /// It ran out of alternatives at every depth, with and without the
    /// limits on a passed cut: no limit hid a proof from it.
    exhausted,
    budget,
    /// One branch nested deeper than the nesting guard, or than the checker
    /// could check, which stopped the run (`SearchGuards.nesting`).
    nesting,
    /// The run held more than the memory guard, which stopped it
    /// (`SearchGuards.memory`).
    memory,
};

/// The search core's safety bounds (`GenerateOptions.guards`). A run that
/// passes one stops with an honest report. They are no search parameters:
/// no call raises them, and they are overridable only for tests.
pub const SearchGuards = struct {
    /// How many goals deep one branch of a proof may nest (a goal's
    /// premises are one deeper than the goal). The logical bound
    /// (`max_depth`) does not bound the nesting, since safe steps are
    /// depth-exempt and a call with a budget deepens until the budget runs
    /// out. The search keeps what a branch has open on the heap
    /// (`core/prover.zig` `Choice`), but what it does with the goals above
    /// a goal and the proof beneath it grows with the nesting: the path
    /// each goal is checked against for a repeat, the proofs it remembers,
    /// each with its whole subproof, and the recursive walks of the proof
    /// record. On wasm a recursion too deep is a trap that kills the
    /// instance. A proof the run takes from memory counts with the depth
    /// of its record. The checker checks a nested application recursively
    /// too and has a limit of its own, which comes first, at some hundreds of
    /// steps (in wasm some 200, `check_stack_guard_bytes`): a proof it refuses for its nesting stops the run
    /// the same way. Sized far above what real proofs reach: the deepest
    /// branch of the Pelletier battery's searches nests 27 goals.
    nesting: usize = 512,
    /// How many bytes the run may hold in the records of the branch it is
    /// on and in what it remembers (`Prover.records`, `Prover.arena`). A
    /// branch keeps each goal it has entered, with the steps left to try
    /// for it, until the run goes back past the goal: about 2 KB a goal.
    /// And the run copies each proof it remembers, with its whole subproof.
    /// The budget bounds neither to what a browser tab has: a failing
    /// search of a wide proof held 4.6 GB within the default budget. The
    /// goals of the Pelletier battery's searches hold some hundreds of KB.
    memory: usize = 256 * 1024 * 1024,
};

/// Why the search core left a goal unsearched
/// (`SearchCounters.core_declined`).
pub const CoreDeclined = enum {
    /// The goal holds a bound variable that a definition hides: a slot's
    /// goal, read off a line that unfolds the definition, where alone the
    /// variable has a name.
    hidden_variable,
    /// The goal, or the outline its line gives, holds something else the
    /// core does not read (`core/terms.zig` `supported`).
    unread,
    /// A slot whose line fixes no goal for it.
    no_goal,
    /// A `ref?` that is a line's whole proof, which must apply a rule.
    line,
};

/// Search statistics: a value-only observation sink. Every field is a plain
/// count, flag, or duration; nothing the search DOES depends on this block,
/// and it holds no pointers, so
/// a caller may keep one block across calls or pass none at all. A test pins
/// the no-pointer property.
pub const SearchCounters = struct {
    /// When false, the per-candidate `tryCandidate` timers are skipped. It
    /// only gates observability. The bench sets it, and so do the editor and
    /// `abc search`.
    collect: bool = false,
    /// Times index builds, shape emission and reference/rule lookups into
    /// the `*_build_ns`, `shape_emission_ns` and `*_lookup_ns` fields. Those
    /// clocks run on every lookup, so they stay off outside the bench's
    /// `--counters` and scenario reports (#446).
    timing: bool = false,
    cold_setup_ns: u64 = 0,
    warm_search_ns: u64 = 0,
    /// The part of `warm_search_ns` spent trimming a suggestion's bindings
    /// (`source/trim.zig:trimBindings`): checker runs, never ticks.
    trim_ns: u64 = 0,
    /// Suggestions that came back with every binding the search chose,
    /// because the `BindingOracle` check failed (`source/trim.zig:trimBindings`).
    /// The bench, and tests that go through the `tests/helpers.zig` calls,
    /// fail on any.
    untrimmed: u32 = 0,
    /// Work ticks consumed by the whole `auto?` call — the raw counts behind
    /// the per-call `GlobalBudget`'s weighted cost. Zero when the call never
    /// searched. See `expr.zig` `work_ticks` /
    /// `work_ticks_sym`. `gen_core_ticks` is already weighted, as
    /// `work_ticks_core` is.
    gen_work_ticks: u64 = 0,
    gen_sym_ticks: u64 = 0,
    gen_core_ticks: u64 = 0,
    gen_walk_ticks: u64 = 0,
    /// Set when the per-call `GlobalBudget` ran out.
    work_budget_exhausted: bool = false,
    /// The search core ran on an `auto?` goal (it did not abstain), and the
    /// depth it found the proof at, or the last depth it started on a miss.
    core_ran: bool = false,
    gen_last_depth: usize = 0,
    /// The search core searched one step (`exact?`, or an `auto?` that
    /// could do no more), spending ticks as a deepening search does.
    one_step_ran: bool = false,
    /// The search core (`core/`): goals it
    /// expanded, finished proofs the checker rejected at close-out, and
    /// bridge rules it did not try at a goal because no fact there fits a
    /// premise (`Prover.bridgeMayClose`).
    core_nodes: usize = 0,
    core_rejects: usize = 0,
    core_bridges_skipped: usize = 0,
    /// How the search core's run ended without a proof; null when it did
    /// not run, abstained, or found one. Read by `miss.MissReport`.
    core_end: ?CoreEnd = null,
    /// The search core searched without the limits on a passed cut: the
    /// call asked for that (`GenerateOptions.relaxed`), or the search
    /// under them ran out of alternatives. Read by `miss.MissReport`.
    core_relaxed: bool = false,
    /// Why the search core left the call's goal unsearched; null when it
    /// searched it. Read by the miss report.
    core_declined: ?CoreDeclined = null,
    /// An `auto?` in a slot whose goal the rest of its line leaves open was
    /// searched alone, for proofs of one step: the core could not search
    /// its line whole.
    open_slot_alone: bool = false,
    /// `auto?` searched its line whole, to the outline with a hole at each
    /// marker like it: the line's other such markers search the same.
    line_searched: bool = false,
    rule_index_build_ns: u64 = 0,
    ref_index_build_ns: u64 = 0,
    shape_emission_ns: u64 = 0,
    /// Number of query-side `ShapeSet` builds (one per `lookupTemplate*`/goal
    /// lookup). Paired with `shape_emission_ns` to gauge per-lookup shape cost
    /// and redundancy across a search.
    shape_emissions: usize = 0,
    /// Subset of `shape_emissions` from the rule-index (goal-shape) path; the
    /// remainder are ref-index (template-shape) lookups.
    rule_shape_emissions: usize = 0,
    /// Content-keyed query-shape cache (`ref_index.ShapeCache`): template
    /// lookups served from the memo vs. built fresh. Hits + misses ≤
    /// `shape_emissions` (uncacheable and non-template lookups bypass it).
    shape_cache_hits: usize = 0,
    shape_cache_misses: usize = 0,
    rule_lookup_ns: u64 = 0,
    ref_lookup_ns: u64 = 0,
    tc_clone_ns: u64 = 0,
    tc_apply_ns: u64 = 0,
    candidate_rules_before_conclusion_validation: usize = 0,
    conclusion_probes: usize = 0,
    ref_pool_size: usize = 0,
    full_try_candidate_calls: usize = 0,
    /// The proof lines checked to see whether a proof found suits the rest
    /// of its proof (`core/root.zig` `Accept`), each charged as a
    /// candidate.
    rest_check_lines: usize = 0,
    /// The last `@vars` pool fill that found no variable it could use: every
    /// pool name was already taken by the instance or rejected for the meta.
    /// No limit reaches a branch that dies there, so the miss report names
    /// the pool (`source/report.zig`).
    vars_pool_exhausted: ?VarsPoolExhaustion = null,
    accepted_candidates: usize = 0,
    rejected_candidates_after_validation: usize = 0,
    universal_metas_created: usize = 0,
    meta_assignments: usize = 0,
    meta_rollbacks: usize = 0,
    derived_ref_count: usize = 0,
    /// The goal contexts the core gave facts of their own beyond the
    /// pool's (`core/root.zig` `Seeder`), and the work that took.
    seeded_contexts: usize = 0,
    seed_ticks: u64 = 0,
    forward_rule_attempts: usize = 0,
    forward_match_tuples: usize = 0,
    forward_layers_run: usize = 0,
    /// Set when forward saturation stopped at a budget rather than reaching a
    /// fixpoint (exhaustion is reported separately from a
    /// clean no-result).
    forward_saturation_exhausted: bool = false,

    pub fn timingOn(counters: ?*const SearchCounters) bool {
        const actual = counters orelse return false;
        return actual.timing;
    }
};

pub const ApplyOptions = struct {
    max_results: ?usize = null,
    counters: ?*SearchCounters = null,
    /// Per-call work budget: each rule probe spends a candidate from it,
    /// and when it runs out the remaining rules are not probed.
    budget: ?*GlobalBudget = null,
    /// The refs written on an open goal (`? [l1, ?, l5]`), when there are
    /// any: they are the first premises, so only rules with at least that
    /// many are probed, and the rest are open. Each fact cited constrains
    /// the rule's bindings as the checker's ref would.
    premises: ?[]const ProofScript.Ref = null,
};

/// Cost-weighted budget for one whole search call (`exact?`, `auto?` or an
/// open goal's rule probe): forward saturation and the search core. The cost
/// unit is the interner work tick (`expr.zig` `work_ticks`): one per intern attempt,
/// everywhere on the thread. Unlike a `tryCandidate` count, tick
/// consumption tracks how *expensive* each candidate's validation cascade
/// actually was (cheap syntactic rejects vs. the full def/ACUI/normalization
/// fallback differ ~100x), so a tick ceiling bounds wall-clock latency far
/// more tightly than a candidate-count ceiling can. Deterministic: tick counts
/// depend only on the operations performed, never on time or machine.
///
/// Checked at candidate granularity (each `spendCandidate`, and each goal the
/// core expands), so exhaustion ends the search with
/// `error.SearchBudgetExhausted`. The one
/// sub-candidate poll is the inference solver's (`expr.zig` `WorkBudget`,
/// installed on the `CompilerContext` for the call): its branch fan-out is
/// the only per-candidate work with no bound of its own, so a solve that
/// explodes aborts at the budget and the candidate counts as a reject.
/// Relative unit costs of the tick populations (see `expr.zig`) plus a fixed
/// per-candidate charge (each `spendCandidate` — a `tryCandidate` — carries fixed
/// overhead: theorem/vars clones, session setup/hash — that no per-node tick
/// sees). A check of a whole proof (`core/root.zig` `Accept`) is charged as
/// a candidate per line: measured on proofs of 13 to 78 lines, that and the
/// ticks come within a third of its wall time. Calibrated on the full depth
/// corpus by regressing per-call wall
/// time on the counts; units are ≈nanoseconds of calibrated wall, so a
/// budget limit reads as "estimated ns of search work" (4e9 ≈ 4s). The counts
/// themselves are machine-independent, so capped behavior is deterministic
/// even though the ns calibration is machine-specific.
pub const intern_tick_weight: u64 = 150;
pub const sym_tick_weight: u64 = 48;
pub const walk_tick_weight: u64 = 28;
pub const candidate_weight: u64 = 25_000;
/// The search core's work per visit, from the same regression: a comparison
/// that may stop at the first differing head, a matcher step, a walk over
/// wvars, a walk that builds a memo key. Each site adds its weight to
/// `expr.work_ticks_core` directly, a threadlocal per kind being more than one
/// sum needs.
pub const core_compare_weight: u64 = 14;
pub const core_match_weight: u64 = 31;
pub const core_wvar_weight: u64 = 9;
pub const core_key_weight: u64 = 5;
/// Forward saturation's work beyond the interning it does: matching one
/// premise against one source, deriving a fact from a matched tuple, and
/// the rest of that per byte of the fact's shape key (the size of its
/// statement, context included). Fit on chains of 2 to 24 steps under
/// contexts of 1 to 42 members and on a rule that pairs every two facts,
/// within a factor of two of 1.2 ns a tick.
pub const forward_attempt_weight: u64 = 80;
pub const forward_tuple_weight: u64 = 800;
pub const forward_shape_weight: u64 = 6;
/// The bag work, fit on searches over long sums and products (Cardano),
/// where it is most of the cost: resolving an expression under the current
/// bindings, which mostly finds it ground, and reading a member of a bag.
pub const core_resolve_weight: u64 = 7;
pub const core_member_weight: u64 = 12;
/// A round of `conversion?`: per node of its graph, and per step of matching
/// a pattern to a bag. Within a factor of three for the conversions of the
/// proof cases (low for those that fold, `@compute`). No limit of its own
/// reads this, only that of a script which tries conversions.
pub const conversion_node_weight: u64 = 3000;
pub const conversion_step_weight: u64 = 25;

/// The budget's cost unit: weighted ticks.
pub fn weightedTicks(
    intern_ticks: u64,
    sym_ticks: u64,
    walk_ticks: u64,
    candidates: u64,
    core_ticks: u64,
) u64 {
    return intern_ticks *% intern_tick_weight +%
        sym_ticks *% sym_tick_weight +%
        walk_ticks *% walk_tick_weight +%
        candidates *% candidate_weight +%
        core_ticks;
}

/// The `expr.work_ticks*` counters at one moment. `restore` sets them
/// back to it, so that work done over again since then is charged once.
pub const Ticks = struct {
    counts: [4]u64,

    pub fn now() Ticks {
        return .{ .counts = .{ expr_mod.work_ticks, expr_mod.work_ticks_sym, expr_mod.work_ticks_walk, expr_mod.work_ticks_core } };
    }

    pub fn restore(self: Ticks) void {
        expr_mod.work_ticks = self.counts[0];
        expr_mod.work_ticks_sym = self.counts[1];
        expr_mod.work_ticks_walk = self.counts[2];
        expr_mod.work_ticks_core = self.counts[3];
    }
};

pub const GlobalBudget = struct {
    /// Weighted-tick ceiling for the whole call.
    limit: u64,
    /// `expr.work_ticks*` snapshots at driver entry.
    start_intern: u64,
    start_sym: u64,
    start_walk: u64,
    start_core: u64,
    /// Candidates spent so far (counted here, not threadlocally).
    candidates: u64 = 0,
    /// Set once exhausted; observability for the driver/bench.
    exhausted: bool = false,
    /// `expr.work_ticks*` when `pause` was called; null while charging.
    paused_at: ?[4]u64 = null,
    /// The budget of the work this is part of: spent, it ends this too.
    within: ?expr_mod.WorkBudget = null,

    pub fn init(limit: u64) GlobalBudget {
        return .{
            .limit = limit,
            .start_intern = expr_mod.work_ticks,
            .start_sym = expr_mod.work_ticks_sym,
            .start_walk = expr_mod.work_ticks_walk,
            .start_core = expr_mod.work_ticks_core,
        };
    }

    /// A budget that charges nothing until `unpause`.
    pub fn initPaused(limit: u64) GlobalBudget {
        var budget = init(limit);
        budget.pause();
        return budget;
    }

    /// Stop charging the work done from now until `unpause`.
    pub fn pause(self: *GlobalBudget) void {
        std.debug.assert(self.paused_at == null);
        self.paused_at = ticksNow();
    }

    pub fn unpause(self: *GlobalBudget) void {
        const at = self.paused_at.?;
        const now = ticksNow();
        self.start_intern +%= now[0] -% at[0];
        self.start_sym +%= now[1] -% at[1];
        self.start_walk +%= now[2] -% at[2];
        self.start_core +%= now[3] -% at[3];
        self.paused_at = null;
    }

    fn ticksNow() [4]u64 {
        return .{ expr_mod.work_ticks, expr_mod.work_ticks_sym, expr_mod.work_ticks_walk, expr_mod.work_ticks_core };
    }

    pub fn spent(self: *const GlobalBudget) u64 {
        const now = self.paused_at orelse ticksNow();
        return weightedTicks(
            now[0] -% self.start_intern,
            now[1] -% self.start_sym,
            now[2] -% self.start_walk,
            self.candidates,
            now[3] -% self.start_core,
        );
    }

    pub fn check(self: *GlobalBudget) error{SearchBudgetExhausted}!void {
        if (self.spent() > self.limit) {
            self.exhausted = true;
            return error.SearchBudgetExhausted;
        }
        if (self.within) |outer| outer.check() catch |err| {
            self.exhausted = true;
            return err;
        };
    }

    /// The ceiling as the interface sub-candidate work polls (`expr.zig`
    /// `WorkBudget`).
    pub fn workBudget(self: *GlobalBudget) expr_mod.WorkBudget {
        return .{ .ctx = @ptrCast(self), .check_fn = checkOpaque };
    }

    fn checkOpaque(ctx: *anyopaque) error{SearchBudgetExhausted}!void {
        const self: *GlobalBudget = @ptrCast(@alignCast(ctx));
        return self.check();
    }

    pub fn spendCandidate(self: *GlobalBudget) error{SearchBudgetExhausted}!void {
        return self.spendCandidates(1);
    }

    /// Charge `count` candidates at once: a check of that many proof lines,
    /// each with a candidate's fixed overhead.
    pub fn spendCandidates(self: *GlobalBudget, count: u64) error{SearchBudgetExhausted}!void {
        self.candidates += count;
        try self.check();
    }
};

/// A solved (or universal-meta-deferred) rule-binder value carried by a
/// derived forward ref's proof recipe. Values live in the search
/// driver's work theorem; meta leaves are dereferenced through the pool's
/// store at materialize time.
pub const DerivedRefBinding = struct {
    arg_index: usize,
    value: ExprId,
};

/// A universal meta of a *nested* derived source that a forward join grounded
/// to a concrete witness *within this recipe* (e.g. `mp` joining the family
/// `P ?t → Q ?t` with `P c` pins the family's `?t := c` to produce `Q c`). The
/// family fact stays general; this pin is re-applied transiently when *this*
/// fact is materialized, so the nested source re-instantiates at the witness
/// this derivation used. Empty for every fact whose sources carry no grounded
/// meta (the common case).
pub const MetaAssignment = struct {
    meta: PlaceholderId,
    value: ExprId,
};

/// One premise source in a derived ref's proof recipe. A derived
/// source points at an earlier entry of the same `DerivedPool` (strictly
/// lower index, so recipes are acyclic); its recipe is materialized in place
/// as a nested inline application at use time.
pub const DerivedSource = union(enum) {
    pool: ProofScript.Ref,
    derived: usize,
};

/// One bounded forward-saturation fact: a rule applied to pool refs and/or
/// earlier derived refs, with any instantiation witness left as a universal
/// metavariable. The derived ref is a search *hint*,
/// never trusted on its own — its recipe is spliced in as a nested
/// `RuleApplication` and re-checked by `tryCandidate` at the point of use.
pub const DerivedRef = struct {
    rule_id: u32,
    rule_name: []const u8,
    declaration_order: usize,
    /// One recipe source per rule hypothesis, in hypothesis order.
    sources: []const DerivedSource,
    /// The `@recover`-derived applied surface: the concrete matrix from the
    /// forward premise match with the recover hole structurally replaced by
    /// the universal meta — NOT the rule's raw conclusion, and NOT produced
    /// by normalization. Matching a goal against this IS the `@recover`
    /// solve: where the shape has the meta, the goal shows the witness.
    shape: ExprId,
    /// Rule-binder values for rendering explicit bindings, ascending by
    /// `arg_index`.
    bindings: []const DerivedRefBinding,
    /// Every unsolved universal meta the recipe needs solved at use time:
    /// this layer's binding values plus every derived source's, recursively.
    /// Derivation guarantees these all occur in `shape`, so the use-time
    /// shape match solves the whole (possibly multi-layer) recipe — shared
    /// holes across layers are literally the same store meta.
    required_metas: []const PlaceholderId,
    /// Nested-source universals grounded to concrete witnesses by the forward
    /// join that produced this fact (see `MetaAssignment`). Layered over the
    /// pool store in a scoped overlay while this recipe is resolved at
    /// materialize time; a nested layer's pin of the same family meta shadows
    /// this one within that layer's subtree (`forward.resolveRecipeValues`).
    pinned_metas: []const MetaAssignment = &.{},
    has_universal_meta: bool,
    /// 1 for a fact derived from pool refs only; 1 + max(source depths)
    /// otherwise (the saturation layer that produced it).
    source_depth: usize = 1,
    /// How many facts in a row on this one's derivation, ending with it,
    /// state something that does not occur among the pool sources
    /// (`forward_occurs.zig`). 0 for a fact whose statement occurs.
    new_run: usize = 0,
};

/// What ends forward saturation. A derived fact whose statement does not
/// already occur among the pool sources is kept only while at most this
/// many such facts come in a row on its derivation; a fact whose statement
/// occurs starts the count again. Ten leaves room for the longest such run
/// a benchmark proof needs (nine, in Pelletier 47); the limit is for rules
/// that feed their own results back to themselves. `auto?` takes it as its
/// `new:` parameter.
pub const ForwardOptions = struct {
    max_new_in_row: usize = 10,
};

/// Branch-shared pool of derived refs plus the metavariable store their
/// universal holes live in. Use-time discipline: a use transiently assigns
/// the holes, materializes the concrete recipe, then rolls the assignments back, so the same derived ref can be
/// selected twice in one proof at two different witnesses.
pub const DerivedPool = struct {
    arena: ArenaAllocator,
    store: MetaStore,
    refs: []const DerivedRef = &.{},
    /// Saturation layers actually run (a layer that derives nothing ends the
    /// loop early — a clean fixpoint).
    layers_run: usize = 0,
    /// True when the search call's budget ran out before saturation
    /// reached a fixpoint. Distinct from a clean no-result: an absent
    /// derived fact is inconclusive when this is set.
    budget_exhausted: bool = false,

    pub fn deinit(self: *DerivedPool) void {
        self.store.deinit();
        self.arena.deinit();
        self.* = undefined;
    }
};

pub const SourceSuggestion = struct {
    title: []const u8,
    replacement: []const u8,
    replace_span: Span,
    /// Where in `replacement` the editor puts the cursor after the edit: on
    /// the first open goal `?` it adds, so the next action can follow.
    cursor: ?usize = null,
};

/// How a source-offset search concluded, for surfacing to the user (LSP
/// diagnostics). Purely informational — derived after the fact from the
/// results and the counters' exhaustion flags, never consulted by the search.
pub const SearchStatus = enum {
    /// At least one suggestion was produced.
    found,
    /// The search ran its candidate set to completion without a result: no
    /// proof exists within the configured search space.
    miss,
    /// A budget (the per-call global budget, a guard of the search core, or a
    /// forward-saturation bound) truncated the search before it completed —
    /// an empty result is inconclusive, a proof may still exist.
    budget_exhausted,
};

/// How a search that found nothing ended, for a program to read (the
/// language server's diagnostic `data`, `abc search --json`): whether more
/// room could have found a proof, and the limit it reached. Like
/// `SearchStatus`, derived after the fact and never consulted by the search.
pub const SearchEnd = struct {
    /// It was exhaustive: no limit hid a proof from it, so larger
    /// limits would not help. A proof, if there is one, needs a rule the
    /// search cannot use.
    exhaustive: bool = false,
    /// The limit it reached, if any; on several, the one that ended it.
    stop: ?Stop = null,

    pub const Stop = enum {
        /// The depth limit (`depth:`).
        depth,
        /// A work budget: `auto?`'s (`budget:`), or the one each
        /// `conversion?` round matches within.
        budget,
        /// The nesting guard, which no parameter raises.
        nesting,
        /// The memory guard, which no parameter raises.
        memory,
        /// Forward saturation's bounds, before a fixpoint.
        forward,
        /// The work a script may do (`work:`).
        work,
        /// `conversion?`'s iteration cap (`iters:`).
        iters,
        /// `conversion?`'s node cap (`nodes:`).
        nodes,
    };
};

/// What a tactic's search cost. A tactic fills in what it measures.
pub const Cost = struct {
    /// Weighted work ticks (`weightedTicks`), which a work budget charges.
    /// Unlike wall time they repeat from run to run.
    ticks: u64 = 0,
    /// Rule applications validated.
    candidates: usize = 0,
    /// Whether a search with a depth ran, and the depth it found the proof
    /// at, or the last one it started on a miss.
    searched: bool = false,
    depth: usize = 0,
    /// Suggestions offered with bindings the checker could have inferred;
    /// any is an oracle gap. Counted by the framework, as is the wall
    /// time spent trimming bindings.
    untrimmed: u32 = 0,
    trim_ns: u64 = 0,
    /// Wall time building the call's context, and from there to the
    /// result.
    setup_ns: u64 = 0,
    search_ns: u64 = 0,
};

/// A parameter a host gives every marker of one tactic that does not set
/// it itself.
pub const ParamDefault = struct {
    /// The tactic as written: `auto?`.
    tactic: []const u8,
    param: ProofScript.SearchParam,
};

pub const SourceSuggestions = struct {
    allocator: std.mem.Allocator,
    items: []const SourceSuggestion,
    /// The source span of the placeholder these suggestions resolve to — the
    /// catchment region in which any cursor offset maps to this same search
    /// target. `null` when no search placeholder was found at the offset.
    /// Callers (the LSP cache) use it to serve every offset within one
    /// placeholder from a single computed result. Purely informational; does
    /// not affect the suggestions themselves.
    target_span: ?Span = null,
    /// How the search concluded (see `SearchStatus`). Meaningful only when
    /// `target_span` is set, `target_kind` is `.search` and `blocked_by` is
    /// null (a placeholder was actually searched); the other returns leave
    /// the default.
    status: SearchStatus = .miss,
    /// How a `.miss`/`.budget_exhausted` ended (see `SearchEnd`).
    end: SearchEnd = .{},
    /// Set instead of searching when an earlier line of the placeholder's
    /// block does not check: that line's label span.
    blocked_by: ?Span = null,
    /// Human-readable elaboration of a `.miss`/`.budget_exhausted` status —
    /// which bound truncated the search, how far it got, what to tune. Only
    /// built when `SourceSuggestionOptions.status_detail` is set (the LSP
    /// path); null otherwise. Owned by `allocator` when present.
    status_detail: ?[]const u8 = null,
    /// After an `auto?` miss that larger limits might fix: the edit that
    /// rewrites the placeholder's parameters to the raised values (see
    /// `miss.retryFor`). Built alongside `status_detail`; null otherwise.
    /// Owned by `allocator` when present.
    retry: ?SourceSuggestion = null,
    /// What stood at the offset: a search placeholder, whose outcome backs
    /// its status diagnostic, or an open goal, which runs no search.
    target_kind: TargetKind = .search,
    /// What the call cost.
    cost: Cost = .{},
    /// The search was of the placeholder's line whole, to the outline with
    /// a hole at each marker written like it: while the line stands as it
    /// is, those markers search the same (`SearchCounters.line_searched`).
    line_searched: bool = false,

    pub const TargetKind = enum { search, open_goal };

    pub fn deinit(self: *SourceSuggestions) void {
        for (self.items) |item| {
            self.allocator.free(item.title);
            self.allocator.free(item.replacement);
        }
        self.allocator.free(self.items);
        if (self.status_detail) |detail| self.allocator.free(detail);
        if (self.retry) |retry| {
            self.allocator.free(retry.title);
            self.allocator.free(retry.replacement);
        }
        self.* = undefined;
    }
};

/// The work budget of one call that sets none: about 2.3 s of search (see
/// `GenerateOptions.global_budget`).
pub const default_work_budget: u64 = 2_300_000_000;

/// What a host asks of a call at a source offset. Nothing here belongs to
/// one tactic: a tactic's own settings reach it as parameters, or through
/// the provider the host registered (`tactic.Registry`).
pub const SourceSuggestionOptions = struct {
    /// The most suggestions a search tactic or the completion filter
    /// returns. An open goal lists every rule that applies.
    max_results: usize = 5,
    /// Probe every rule against the goal of the ordinary rule application
    /// under the requested source offset, and return the names of those
    /// whose conclusion matches (the completion filter). The default needs
    /// a search placeholder or an open goal there.
    apply_at_offset: bool = false,
    /// Optional tighter cap for a tactic, which an editor wants one best
    /// result from, leaving the completion filter's rules on the full
    /// `max_results`. `null` = use `max_results` for every mode.
    tactic_result_limit: ?usize = null,
    /// The host's tactics; null stands for those compiled in
    /// (`tactic.Registry.initBuiltin`).
    tactics: ?*const @import("./api.zig").Registry = null,
    /// Parameters for markers that do not set them. A marker's own win.
    param_defaults: []const ParamDefault = &.{},
    /// The work budget of the editor's own actions: an open goal's rule
    /// probe and the completion filter. A tactic's budget is its own
    /// parameter. Null disables the cap.
    work_budget: ?u64 = default_work_budget,
    /// Receives what the editor's own actions counted. Observe-only, for
    /// tests; a tactic counts into its provider's block.
    counters: ?*SearchCounters = null,
    /// Build a human-readable `status_detail` string for failed searches
    /// (see `SourceSuggestions.status_detail`). Off by default so
    /// programmatic callers pay nothing.
    status_detail: bool = false,
    /// Backs the search's working memory, which it frees as it goes; null
    /// uses the caller's allocator. A caller whose allocator is an arena (the
    /// LSP's per-request one) passes the allocator under it here, or the
    /// search's frees reclaim nothing until the request ends.
    work_allocator: ?std.mem.Allocator = null,
    /// The block `ProofScript.blockTouching` finds at the requested offset
    /// of the same proof source, for a caller that has it already; null
    /// parses the source for it. Any other block gives wrong targets.
    block: ?ProofScript.ProofBlock = null,
    /// Bodies of the proof source the walk to the target may pass over.
    known_bodies: ?ProofScript.KnownBodies = null,
    /// Where the analysis walk reaches the block of the requested offset
    /// (`Analyze.visitBlocks`), for a caller that walks to many; null
    /// walks to it. The call uses the theory and leaves it as it was.
    point: ?Analyze.BlockPoint = null,
};
