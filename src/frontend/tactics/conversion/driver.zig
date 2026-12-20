//! `conversion?` driver: seed an egraph from the goal line and the
//! reference pool, saturate the `@conversion` rules, and — when the goal is
//! convertible to a pool formula — lower the extracted explanation into
//! ordinary proof lines (rule instance + `@congr` lifting + `refl`/`trans`/
//! `symm` chaining + a final `transport` citing the pool ref). See
//! `docs/design_notes/conversion_egraph.md`.
//!
//! Everything here is per-search-call and allocated on the caller's work
//! arena; nothing outlives the call.

const std = @import("std");
const egraph = @import("./egraph.zig");
const types = @import("../../tactic/types.zig");
const Refs = @import("../../tactic/refs.zig");
const ProofScript = @import("../../proof_script.zig");
const expr_mod = @import("../../expr.zig");
const ExprId = expr_mod.ExprId;
const VarId = expr_mod.VarId;
const TheoremContext = expr_mod.TheoremContext;
const tactic = @import("../../tactic/api.zig");
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const ArgInfo = @import("../../parse_recovery.zig").ArgInfo;
const Context = types.Context;
const NameExprMap = types.NameExprMap;
const lowering = @import("./lowerer.zig");
const ConversionRules = @import("./rules.zig").ConversionRules;
const ConversionRule = @import("./rules.zig").ConversionRule;
const Lowerer = lowering.Lowerer;
const CongrMap = lowering.CongrMap;
const AcuiBag = @import("../../acui_bag.zig");

/// The certificates backing one AC-absorbed operator: the `@conversion
/// comm`/`assoc` theorems the lowering cites for re-treeing chains.
pub const AcCert = struct {
    comm_rule_id: u32,
    assoc_rule_id: u32,
    /// True when the assoc certificate's conclusion reads
    /// `rel(t(t(a,b), c), t(a, t(b,c)))` — left-nested match side.
    assoc_forward: bool,
};

pub const AcCertMap = std.AutoArrayHashMapUnmanaged(u32, AcCert);

/// Whether a call in `frame` saturates with `conv`: a rule stated in
/// that frame, or, in a frame, a bare `@rewrite` rule over a sort the
/// frame relates. The checker's normalizer replays such a rewrite on any
/// line, so a line in the frame may state its result with no line citing
/// the rule (see `Lowerer.replayed`).
pub fn joinsCall(
    context: *const Context,
    frame: u32,
    conv: ConversionRule,
) bool {
    if (conv.frame == frame) return true;
    if (conv.frame != 0 or conv.role != .none) return false;
    if (conv.premises.len != 0) return false;
    for ([_]TemplateExpr{ conv.lhs, conv.rhs }) |side| {
        const head = switch (side) {
            .app => |app| app.term_id,
            .binder => continue,
        };
        for (context.registry.getRewriteRules(head)) |rule| {
            if (rule.rule_id != conv.rule_id) continue;
            return context.registry.resolveRelationAt(
                context.env,
                context.env.terms.items[head].ret_sort_name,
                frame,
            ) != null;
        }
    }
    return false;
}

/// Assemble per-head AC policies: a head absorbed into bag interning needs
/// both certificates and a `@congr` rule (extraction lifts through bag
/// positions with it). Heads with only one certificate keep saturating.
fn buildAcCerts(
    work: std.mem.Allocator,
    context: *const Context,
    frame: u32,
    congr: *const CongrMap,
) !AcCertMap {
    const Partial = struct {
        comm: ?u32 = null,
        assoc: ?u32 = null,
        assoc_forward: bool = true,
    };
    var partial: std.AutoArrayHashMapUnmanaged(u32, Partial) = .{};
    const enrolled = ConversionRules.of(context.provider_states);
    for (enrolled.conversions.items) |conv| {
        if (conv.frame != frame) continue;
        if (conv.role == .none or conv.role == .alpha) continue;
        const head = conv.head_term_id orelse continue;
        const gop = try partial.getOrPut(work, head);
        if (!gop.found_existing) gop.value_ptr.* = .{};
        switch (conv.role) {
            .comm => gop.value_ptr.comm = conv.rule_id,
            .assoc => {
                gop.value_ptr.assoc = conv.rule_id;
                // Left-nested lhs = the certificate's forward direction.
                gop.value_ptr.assoc_forward = conv.lhs == .app and
                    conv.lhs.app.args[0] == .app;
            },
            .none, .alpha => unreachable,
        }
    }
    var certs: AcCertMap = .{};
    var it = partial.iterator();
    while (it.next()) |entry| {
        const head = entry.key_ptr.*;
        const p = entry.value_ptr.*;
        if (p.comm == null or p.assoc == null) continue;
        if (!congr.contains(head)) continue;
        try certs.put(work, head, .{
            .comm_rule_id = p.comm.?,
            .assoc_rule_id = p.assoc.?,
            .assoc_forward = p.assoc_forward,
        });
    }
    return certs;
}

pub const Options = struct {
    max_iterations: usize = 16,
    max_nodes: usize = 10_000,
};

/// Def rules tag their egraph `Rule.rule_id` with the high bit so the
/// lowering can tell a definition step (one `refl` line the checker closes
/// through transparent unfolding) from a theorem citation. Theorem rule ids
/// index `env.rules` and never reach the bit.
pub const def_rule_tag: u32 = 1 << 31;

/// The enrolled def's term id, when `rule_id` carries the def tag.
pub fn defRuleTermId(rule_id: u32) ?u32 {
    if (rule_id & def_rule_tag == 0) return null;
    return rule_id & ~def_rule_tag;
}

pub const ScopedFactNames = struct {
    /// What binds the variable: a term above the step, or with `by_rule`
    /// the rule whose premise the fact proves.
    head: []const u8,
    by_rule: bool,
    /// The fact as a proof line cites it.
    fact: []const u8,
};

pub const BlockedCongrNames = struct {
    /// Null when `rule` is the `@conversion` rule of the step itself.
    head: ?[]const u8,
    rule: []const u8,
    /// The regular binder denied the variable.
    arg: []const u8,
    /// The bound binder it may not mention.
    bound: []const u8,
};

pub const Result = struct {
    /// The proof found (the chain's lines, and the transport or closing
    /// step that proves the goal line from them), or null on a miss.
    fragment: ?tactic.Fragment = null,
    /// The cited reference's source text (`#N` or a line label) on success.
    via: ?[]const u8 = null,
    /// Name of a head term with no `@congr` rule that blocked lowering a
    /// found conversion (see `Lowerer.missing_congr`); named in the
    /// failure report so the theory author knows which congruence
    /// annotation is missing.
    missing_congr_name: ?[]const u8 = null,
    /// A `@congr` rule whose dependency restriction refused a step the
    /// found conversion needs (see `Lowerer.blocked_congr` and
    /// `EGraph.explain_blocked`); named in the failure report so the
    /// theory author can weigh relaxing it.
    blocked_congr: ?BlockedCongrNames = null,
    /// A fact the found conversion cites beneath a binder whose variable
    /// the fact's context mentions (see `EGraph.explain_out_of_scope`).
    scoped_fact: ?ScopedFactNames = null,
    /// A pool formula shares the goal's e-class, but no proof chain could
    /// be extracted or lowered from it. Keeps the failure report honest: a
    /// saturated outcome with this flag set is NOT a forced negative.
    convertible_unlowered: bool = false,
    /// A proof chain was extracted but could not be written out as proof
    /// lines, for no reason the report can name.
    chain_unwritten: bool = false,
    stats: egraph.SaturateStats = .{ .outcome = .saturated },
    pool_size: usize = 0,
    rule_count: usize = 0,
    /// Pool entries of shape `rel(lhs, rhs)` enrolled as ground unions.
    pool_equations: usize = 0,
    /// Operators absorbed into bag interning (both role certificates
    /// plus @congr coverage). Their laws are representational, so they
    /// keep the search alive even with zero enrolled rules.
    ac_heads: usize = 0,
    /// Operators holding at least one role certificate that did NOT
    /// absorb (missing the partner law or @congr); their certificates
    /// enroll as ordinary both-way rewrites.
    partial_ac_heads: usize = 0,
    /// The found chain (or a seam of it) outgrew the lowering's emission
    /// caps; the conversion is proven, the proof text was abandoned.
    lower_capped: bool = false,
    /// `@compute` orientations enrolled for the directed fold. Nonzero
    /// means a saturated miss is NOT a forced negative: the fold reduces
    /// each redex once in declaration order and never explores
    /// alternative reduction orders.
    compute_rule_count: usize = 0,
    /// The goal line itself asserts `rel(lhs, rhs)`: its sides were seeded
    /// as standalone terms, and joining their classes proves the line with
    /// no pool reference (`via` stays null on that path).
    equation_goal: bool = false,
    classes: usize = 0,
    nodes: usize = 0,
};

pub fn run(
    work: std.mem.Allocator,
    context: *const Context,
    theorem: *TheoremContext,
    goal: ExprId,
    block_lines: []const ProofScript.ProofLine,
    target_line: ProofScript.ProofLine,
    trial: *tactic.Trial,
    opts: Options,
) !Result {
    var result = Result{};
    const enrolled = ConversionRules.of(context.provider_states);

    // Heads certified assoc+comm absorb those laws into bag interning;
    // their certificate theorems are cited by the lowering instead of
    // being enrolled for saturation.
    // The goal read as a statement in a relation's frame fixes the
    // call's parameters: its rules, relations and congruences are that
    // frame's, and every line written stands at those parameters.
    const call = try readCall(work, context, theorem, goal);
    const congr = try callCongruences(work, context, call.frame);
    var ac_certs = try buildAcCerts(work, context, call.frame, &congr);

    // Registered relation heads: pool entries with one of these at the top
    // are proven `rel(lhs, rhs)` facts whose sides may be unioned, and a
    // rule hypothesis with one at the top is an equational premise. Set
    // semantics, so hash-map iteration order is fine.
    var rel_heads: std.AutoArrayHashMapUnmanaged(u32, void) = .{};
    // The terms a relation of this frame is defined at the images under
    // (`relationImage`).
    var image_heads: std.AutoArrayHashMapUnmanaged(u32, void) = .{};
    for (context.registry.relations.items) |bundle| {
        const relation = context.registry.resolveRelationAt(
            context.env,
            bundle.sort_name,
            call.frame,
        ) orelse continue;
        try rel_heads.put(work, relation.rel_term_id, {});
        if (context.registry.relationImage(
            context.env,
            relation.rel_term_id,
            call.frame,
        )) |head| {
            try image_heads.put(work, head, {});
        }
    }

    // Rules: one egraph orientation per enrolled direction, declaration
    // order (deterministic). Bound-binder slots and dep restrictions are
    // shared by both orientations; the dep gate uses them to admit only
    // matches the verifier's disjointness conditions can accept.
    var rules: std.ArrayListUnmanaged(egraph.Rule) = .empty;
    for (enrolled.conversions.items) |conv| {
        if (!joinsCall(context, call.frame, conv)) continue;
        if (conv.role != .none and conv.role != .alpha) {
            const head = conv.head_term_id orelse continue;
            if (ac_certs.contains(head)) continue;
        }
        const decl = &context.env.rules.items[conv.rule_id];
        // Conditional rules: each hypothesis is a premise the egraph
        // discharges at match time — by e-class equality when it is a
        // registered relation statement, else by its class being proven
        // from the pool (and only by the exact fact node when the
        // premise sort's relation has no transport to carry a fact
        // across the class). Shared by both orientations.
        const premises = try work.alloc(egraph.Rule.Premise, conv.premises.len);
        for (conv.premises, 0..) |hyp, idx| {
            premises[idx] = premiseFor(context, &rel_heads, call.frame, decl, hyp);
        }
        const restricted = try ruleRestrictions(work, decl.args);
        // Alpha rules enroll their match orientation only, flagged for
        // the pairing scheduler (the general loop skips them: their
        // target uses the fresh binder the match side never binds). The
        // capture side condition is exactly the restriction row derived
        // above from the fresh binder's absent dep bit.
        if (conv.role == .alpha) {
            try rules.append(work, .{
                .rule_id = conv.rule_id,
                .reversed = false,
                .match_side = conv.lhs,
                .target_side = conv.rhs,
                .num_binders = conv.num_binders,
                .bound_slots = restricted.bound_slots.items,
                .restrictions = restricted.restrictions.items,
                .alpha = true,
                .alpha_old_slot = conv.alpha_old_slot,
                .alpha_new_slot = conv.alpha_new_slot,
            });
            continue;
        }
        if (conv.ltr) try rules.append(work, .{
            .rule_id = conv.rule_id,
            .reversed = false,
            .match_side = conv.lhs,
            .target_side = conv.rhs,
            .num_binders = conv.num_binders,
            .bound_slots = restricted.bound_slots.items,
            .restrictions = restricted.restrictions.items,
            .premises = premises,
            .scoped = try ruleScopes(work, conv.scoped),
        });
        if (conv.rtl) try rules.append(work, .{
            .rule_id = conv.rule_id,
            .reversed = true,
            .match_side = conv.rhs,
            .target_side = conv.lhs,
            .num_binders = conv.num_binders,
            .bound_slots = restricted.bound_slots.items,
            .restrictions = restricted.restrictions.items,
            .premises = premises,
            .scoped = try ruleScopes(work, conv.scoped),
        });
    }
    // Enrolled defs: the def's own equation `rel(definiens, head args)` as
    // an ordinary rule (`fold` matches the definiens, `unfold` the head).
    // The binder space is the def's args followed by its hidden dummies;
    // each dummy slot is a bound slot whose freshness against every term
    // arg rides the same restriction machinery as theorem dep conditions
    // (an arg is declared before the dummies exist, so no dep bit can
    // license an occurrence).
    for (enrolled.defs.items) |def_conv| {
        if (def_conv.term_id & def_rule_tag != 0) continue;
        const decl = &context.env.terms.items[def_conv.term_id];
        var restricted = try ruleRestrictions(work, decl.args);
        for (0..decl.dummy_args.len) |dummy_idx| {
            const slot: u32 = @intCast(decl.args.len + dummy_idx);
            try restricted.bound_slots.append(work, slot);
            for (decl.args, 0..) |term_arg, term_slot| {
                if (term_arg.bound) continue;
                try restricted.restrictions.append(work, .{
                    .bound_slot = slot,
                    .term_slot = @intCast(term_slot),
                });
            }
        }
        const tag = def_rule_tag | def_conv.term_id;
        if (def_conv.fold) try rules.append(work, .{
            .rule_id = tag,
            .reversed = false,
            .match_side = def_conv.lhs,
            .target_side = def_conv.rhs,
            .num_binders = def_conv.num_binders,
            .bound_slots = restricted.bound_slots.items,
            .restrictions = restricted.restrictions.items,
        });
        if (def_conv.unfold) try rules.append(work, .{
            .rule_id = tag,
            .reversed = true,
            .match_side = def_conv.rhs,
            .target_side = def_conv.lhs,
            .num_binders = def_conv.num_binders,
            .bound_slots = restricted.bound_slots.items,
            .restrictions = restricted.restrictions.items,
        });
    }
    // `@compute` rules: one orientation each, flagged for the egraph's
    // directed fold scheduler instead of general saturation. Bound-binder
    // slots and dep restrictions ride the same machinery as general
    // rules; the fold's shared apply path runs the same dep gate, and a
    // dep-deferred designated redex stays unconsumed.
    for (enrolled.computes.items) |comp| {
        if (!joinsCall(context, call.frame, comp)) continue;
        const decl = &context.env.rules.items[comp.rule_id];
        const restricted = try ruleRestrictions(work, decl.args);
        try rules.append(work, .{
            .rule_id = comp.rule_id,
            .reversed = comp.rtl,
            .match_side = if (comp.ltr) comp.lhs else comp.rhs,
            .target_side = if (comp.ltr) comp.rhs else comp.lhs,
            .num_binders = comp.num_binders,
            .bound_slots = restricted.bound_slots.items,
            .restrictions = restricted.restrictions.items,
            .compute = true,
        });
    }
    result.compute_rule_count = enrolled.computes.items.len;
    result.rule_count = rules.items.len;
    result.ac_heads = ac_certs.count();
    {
        var partial: std.AutoArrayHashMapUnmanaged(u32, void) = .{};
        for (enrolled.conversions.items) |conv| {
            if (conv.frame != call.frame) continue;
            if (conv.role == .none or conv.role == .alpha) continue;
            const head = conv.head_term_id orelse continue;
            if (ac_certs.contains(head)) continue;
            try partial.put(work, head, {});
        }
        result.partial_ac_heads = partial.count();
    }

    var eg = egraph.EGraph.init(work);
    eg.image_heads = image_heads;
    // The congruence gate: only heads with a `@congr` proof step may drive
    // congruence unions. Set semantics, so hash-map iteration order is fine.
    for (congr.keys(), congr.values()) |head, entry| {
        try eg.congr_heads.put(work, head, {});
        const restrictions = try congrRestrictions(
            work,
            context.env.terms.items[head].args,
            context.env.rules.items[entry.rule_id].args,
            entry.args,
        );
        if (restrictions.len != 0) {
            try eg.congr_restrictions.put(work, head, restrictions);
        }
        if (entry.scoped.len != 0) {
            const slots = try work.alloc(egraph.ScopedSlot, entry.scoped.len);
            for (entry.scoped, slots) |scoped, *slot| slot.* = .{
                .bound_slot = @intCast(scoped.arg),
                .part = @intCast(scoped.param),
            };
            try eg.scoped_slots.put(work, head, slots);
        }
    }
    for (ac_certs.keys()) |head| {
        try eg.ac_heads.put(work, head, {});
    }
    // Bound-position masks for every term with bound args.
    for (context.env.terms.items, 0..) |term, term_id| {
        var mask: u64 = 0;
        for (term.args, 0..) |arg, idx| {
            if (arg.bound and idx < 64) mask |= @as(u64, 1) << @intCast(idx);
        }
        if (mask != 0) {
            try eg.bound_masks.put(work, @intCast(term_id), mask);
        }
    }
    // Declared leaf dependencies: a theorem variable `(m: tm y)` depends
    // on the bound binder y with no structural occurrence the egraph
    // could see, so the dep gate's and extraction's avoidability checks
    // consult these masks. Dep bits index bound binders in declaration
    // order, same convention as the rule restrictions above.
    {
        var bound_leaves: std.ArrayListUnmanaged(egraph.LeafId) = .empty;
        for (theorem.arg_infos, 0..) |arg, idx| {
            if (!arg.bound) continue;
            try bound_leaves.append(
                work,
                leafIdFor(.{ .theorem_var = @intCast(idx) }),
            );
        }
        for (theorem.arg_infos, 0..) |arg, idx| {
            if (arg.bound or arg.deps == 0) continue;
            var deps: std.ArrayListUnmanaged(egraph.LeafId) = .empty;
            for (bound_leaves.items, 0..) |leaf, ordinal| {
                if ((arg.deps >> @intCast(ordinal)) & 1 != 0) {
                    try deps.append(work, leaf);
                }
            }
            if (deps.items.len == 0) continue;
            try eg.leaf_deps.put(
                work,
                leafIdFor(.{ .theorem_var = @intCast(idx) }),
                deps.items,
            );
        }
    }
    const goal_term = (try addExpr(&eg, context.env, theorem, call.body)) orelse {
        return result;
    };

    // Equation goals: when the goal line itself asserts `rel(lhs, rhs)`,
    // its sides double as standalone seed terms (they are already subterms
    // of the goal seed, so this adds no nodes). If saturation joins their
    // classes the line is provable with no pool reference at all. The
    // sides are never unioned up front — that would assume the goal.
    const eq_sides = goalEqSides(theorem, call.body, &rel_heads, goal_term);
    result.equation_goal = eq_sides != null;

    const pool = try collectFacts(work, context, theorem, call);
    result.pool_size = pool.len;
    var pool_terms = try work.alloc(?*const egraph.Term, pool.len);
    for (pool, 0..) |entry, idx| {
        const expr = entry.expr orelse {
            pool_terms[idx] = null;
            continue;
        };
        pool_terms[idx] = try addExpr(&eg, context.env, theorem, expr);
        // Every pool entry is a proven formula: its class discharges
        // fact premises of conditional rules, and congruence spreads
        // that to every formula the class comes to hold.
        if (pool_terms[idx]) |term| try eg.addFact(term, @intCast(idx));
    }
    if (eg.scoped_slots.count() != 0) {
        eg.fact_scopes = try factScopes(work, theorem, call, pool);
    }

    // Local equations: a pool entry shaped `rel(lhs, rhs)` is itself a
    // proof that its sides convert, so union them up front. These ground
    // unions participate in congruence closure from the first rebuild and
    // lower as direct citations of the entry (`simp [h]`, in effect).
    for (pool_terms, 0..) |maybe_term, idx| {
        const term = maybe_term orelse continue;
        const app = switch (eg.nodes.items[term.node].node) {
            .app => |app| app,
            // Relation heads are never AC-policied (enrollment rejects a
            // role certificate on a registered relation head with
            // `ConversionRoleRelationHead`), so an equation's top node is
            // always a plain application.
            .bag => continue,
            .leaf => continue,
        };
        if (!rel_heads.contains(app.term_id)) continue;
        if (term.children.len != 2) continue;
        const lhs = term.children[0] orelse continue;
        const rhs = term.children[1] orelse continue;
        result.pool_equations += 1;
        _ = try eg.merge(
            termClass(&eg, lhs),
            termClass(&eg, rhs),
            .{ .pool_equation = .{
                .pool_index = @intCast(idx),
                .lhs = lhs,
                .rhs = rhs,
            } },
        );
    }

    // Nothing can ever union: report the enrollment gap without paying for
    // a saturation that provably does no work. Absorbed AC heads still
    // convert by interning alone (pure permutation goals), so they keep
    // the search alive even with zero enrolled rules.
    if (rules.items.len == 0 and
        result.pool_equations == 0 and
        ac_certs.count() == 0 and
        !eqSidesConverged(&eg, eq_sides))
    {
        return result;
    }

    const explain_opts: egraph.ExplainOptions = .{
        .repeats_absorbed = try repeatsAbsorbed(work, context, call.frame),
    };
    // Prototype for every lowering attempt (the goal's own sides and the
    // pool references); nothing in it is attempt-specific, and every
    // mutable field is still at its empty default when the copies are
    // taken.
    const lowerer_proto = Lowerer{
        .work = work,
        .context = context,
        .theorem = theorem,
        .eg = &eg,
        .facts = pool,
        .frame = call.frame,
        .params = call.params,
        .congr = &congr,
        .ac_certs = &ac_certs,
        .goal_expr = call.body,
        .target_line = target_line,
        .trial = trial,
    };

    // Saturate one iteration at a time and stop as soon as the goal shares
    // a class with a pool entry. Absorption-style rules union a variable's
    // class with a compound containing that same class, and such cyclic
    // classes make AC rule sets generative up to any node cap — a found
    // chain must not pay for that tail. Misses still saturate to fixpoint
    // (or a cap), which the forced-negative report requires.
    //
    // The equation-goal stop can halt saturation the pool path needs:
    // sides joined by a pool-equation union converge before the first
    // iteration runs. When the equation lowering then declines, the stop
    // is lifted and the outer loop comes back around once — saturation
    // resumes toward pool convergence on the same iteration budget.
    result.stats = .{ .outcome = .iteration_capped };
    var eq_stop_lifted = false;
    while (true) {
        while (!poolConverged(&eg, goal_term, pool_terms) and
            (eq_stop_lifted or !eqSidesConverged(&eg, eq_sides)))
        {
            if (result.stats.iterations >= opts.max_iterations) break;
            const slice = try eg.saturate(rules.items, .{
                .max_iterations = 1,
                .max_nodes = opts.max_nodes,
            });
            result.stats.iterations += slice.iterations;
            result.stats.unions_applied += slice.unions_applied;
            result.stats.dep_deferred += slice.dep_deferred;
            result.stats.premise_deferred += slice.premise_deferred;
            result.stats.ac_match_capped += slice.ac_match_capped;
            result.stats.ac_cyclic_dropped += slice.ac_cyclic_dropped;
            result.stats.fold_applied += slice.fold_applied;
            result.stats.subbag_applied += slice.subbag_applied;
            result.stats.alpha_applied += slice.alpha_applied;
            result.stats.alpha_pairs_compared += slice.alpha_pairs_compared;
            // A final-pass property, not a running total: the LAST
            // call's collection pass says whether the filter was exact
            // at the state the miss report describes.
            result.stats.alpha_filter_skips = slice.alpha_filter_skips;
            if (slice.outcome != .iteration_capped) {
                result.stats.outcome = slice.outcome;
                break;
            }
        }
        result.classes = eg.classCount();
        result.nodes = eg.eNodeCount();

        // Bags re-sort members as unions land, so the pre-saturation seed
        // terms' children may no longer parallel their nodes. Re-pair
        // them to the current member order for extraction (children are
        // reused verbatim; only bag-level pairing moves). No merges land
        // between here and the lowering attempts below, so they stay
        // aligned (a lifted-stop pass refreshes afresh).
        var extract_goal = goal_term;
        var extract_pool = pool_terms;
        var extract_sides = eq_sides;
        if (ac_certs.count() != 0) {
            extract_goal = (try eg.refreshTerm(goal_term)) orelse {
                result.convertible_unlowered =
                    poolConverged(&eg, goal_term, pool_terms) or
                    eqSidesConverged(&eg, eq_sides);
                return result;
            };
            extract_sides = goalEqSides(theorem, call.body, &rel_heads, extract_goal);
            const refreshed = try work.alloc(?*const egraph.Term, pool.len);
            for (pool_terms, 0..) |maybe_seed, idx| {
                refreshed[idx] = if (maybe_seed) |seed|
                    try eg.refreshTerm(seed)
                else
                    null;
            }
            extract_pool = refreshed;
        }

        // An equation goal whose two sides share a class is provable from
        // its own sides: ground the chain in `refl` (or one `symm` for the
        // reversed orientation) and keep the shorter emission. This is tried
        // before the pool references: a pool equation is already a ground
        // union in the egraph, so this chain cites it as one step, where a
        // pool reference would add a lift onto the goal and a transport.
        if (extract_sides) |sides| {
            if (eg.sameClass(
                termClass(&eg, sides.lhs),
                termClass(&eg, sides.rhs),
            )) {
                if (try eg.explain(
                    rules.items,
                    sides.lhs,
                    sides.rhs,
                    explain_opts,
                )) |steps| {
                    const lowered = try lowerBothOrientations(
                        lowerer_proto,
                        block_lines,
                        .{ .equation = sides },
                        steps,
                    );
                    if (lowered.best) |fragment| {
                        result.fragment = fragment;
                        return result;
                    }
                    result.convertible_unlowered = true;
                    result.chain_unwritten = true;
                    if (lowered.any_cap) result.lower_capped = true;
                    if (lowered.missing_congr) |term_id| {
                        result.missing_congr_name =
                            context.env.terms.items[term_id].name;
                    }
                    noteBlockedCongr(&result, context.env, lowered.blocked_congr);
                } else {
                    result.convertible_unlowered = true;
                    noteExplainBlocked(&result, context, &congr, &eg);
                    try noteOutOfScope(&result, work, context, pool, &eg);
                }
            } else if (eqSidesConverged(&eg, eq_sides)) {
                // The extraction rebuild re-spliced the sides into
                // different classes, but the seed-time sides converged —
                // the goal is provably convertible; keep the failure
                // report honest.
                result.convertible_unlowered = true;
            }
        } else if (eqSidesConverged(&eg, eq_sides)) {
            // The extraction rebuild lost the sides (an AC splice); the
            // goal is still provably convertible — keep the failure
            // report honest.
            result.convertible_unlowered = true;
        }

        const goal_class = termClass(&eg, extract_goal);
        for (pool, extract_pool, 0..) |entry, maybe_term, idx| {
            const ref_term = maybe_term orelse {
                // The seed term could not be re-paired (a member's class
                // drifted away from every child). If the seed-time term
                // had converged, the goal is provably convertible — keep
                // the failure report honest.
                if (pool_terms[idx]) |seed| {
                    if (eg.sameClass(
                        termClass(&eg, seed),
                        termClass(&eg, goal_term),
                    )) {
                        result.convertible_unlowered = true;
                    }
                }
                continue;
            };
            if (!eg.sameClass(termClass(&eg, ref_term), goal_class)) continue;
            const steps = (try eg.explain(
                rules.items,
                ref_term,
                extract_goal,
                explain_opts,
            )) orelse {
                result.convertible_unlowered = true;
                noteExplainBlocked(&result, context, &congr, &eg);
                try noteOutOfScope(&result, work, context, pool, &eg);
                continue;
            };
            const lowered = try lowerBothOrientations(
                lowerer_proto,
                block_lines,
                .{ .pool = .{
                    .fact = @intCast(idx),
                    .ref_term = ref_term,
                    .goal_term = extract_goal,
                    .ref_expr = entry.expr.?,
                } },
                steps,
            );
            if (lowered.best) |fragment| {
                result.fragment = fragment;
                result.via = try factText(work, context, entry);
                return result;
            }
            result.convertible_unlowered = true;
            result.chain_unwritten = true;
            if (lowered.any_cap) result.lower_capped = true;
            if (lowered.missing_congr) |term_id| {
                result.missing_congr_name =
                    context.env.terms.items[term_id].name;
            }
            noteBlockedCongr(&result, context.env, lowered.blocked_congr);
        }

        // Nothing lowered. Lift the equation-goal stop and go around once
        // more, unless it never fired (pool convergence or exhaustion
        // ended the saturation loop) or the iteration budget is spent.
        if (eq_stop_lifted or
            poolConverged(&eg, goal_term, pool_terms) or
            result.stats.outcome != .iteration_capped or
            result.stats.iterations >= opts.max_iterations)
        {
            return result;
        }
        eq_stop_lifted = true;
    }
}

/// What one lowering attempt is grounded in: a pool reference the target
/// line is transported from, or the goal's own equation sides.
const LowerJob = union(enum) {
    pool: struct {
        /// The fact's place in the call's pool.
        fact: u32,
        ref_term: *const egraph.Term,
        goal_term: *const egraph.Term,
        ref_expr: ExprId,
    },
    equation: EqSides,
};

const DualLowering = struct {
    /// The shorter of the two orientations' emissions; null when neither
    /// lowered.
    best: ?tactic.Fragment = null,
    /// Set when either orientation aborted on an emission cap rather than a
    /// structural gap — the driver reports the two differently.
    any_cap: bool = false,
    /// Head term with no `@congr` rule that blocked a chain step, when
    /// that is why an orientation failed to lower (forward orientation's
    /// finding preferred). The failure report names it.
    missing_congr: ?u32 = null,
    /// A congruence step a `@congr` dependency restriction refused, when
    /// that is why an orientation failed to lower (forward orientation's
    /// finding preferred).
    blocked_congr: ?lowering.BlockedCongr = null,
};

/// The bound-binder slots of a declaration's `args`, and for each the term
/// slots whose dependencies omit it: a match may not put that bound
/// variable free there.
const RuleRestrictions = struct {
    bound_slots: std.ArrayListUnmanaged(u32) = .empty,
    restrictions: std.ArrayListUnmanaged(egraph.Restriction) = .empty,
};

/// The `@acui` heads with an idempotence law whose proof lines the
/// checker reads modulo ACUI (the relation lines are stated in has a
/// transport, as `Lowerer.acuiAbsorbs` asks): a line may drop a repeated
/// member of such a sum without saying so.
fn repeatsAbsorbed(
    work: std.mem.Allocator,
    context: *const Context,
    frame: u32,
) ![]const u32 {
    var heads: std.ArrayListUnmanaged(u32) = .empty;
    var combiners = context.registry.acui_by_head.iterator();
    while (combiners.next()) |entry| {
        if (entry.value_ptr.idem_name == null) continue;
        const head = entry.key_ptr.*;
        const sort_name = context.env.terms.items[head].ret_sort_name;
        const relation = context.registry.resolveRelationAt(context.env, sort_name, frame) orelse continue;
        const line_sort = context.env.terms.items[relation.rel_term_id].ret_sort_name;
        const line_relation = context.registry.resolveRelationAt(context.env, line_sort, frame) orelse continue;
        if (line_relation.transport_id == null) continue;
        try heads.append(work, head);
    }
    return heads.items;
}

fn ruleRestrictions(
    work: std.mem.Allocator,
    args: []const ArgInfo,
) !RuleRestrictions {
    var out: RuleRestrictions = .{};
    var bound_ordinal: u6 = 0;
    for (args, 0..) |arg, slot| {
        if (!arg.bound) continue;
        try out.bound_slots.append(work, @intCast(slot));
        for (args, 0..) |term_arg, term_slot| {
            if (term_arg.bound) continue;
            if ((term_arg.deps >> bound_ordinal) & 1 == 0) {
                try out.restrictions.append(work, .{
                    .bound_slot = @intCast(slot),
                    .term_slot = @intCast(term_slot),
                });
            }
        }
        bound_ordinal += 1;
    }
    return out;
}

/// The (bound, regular) argument pairs of a head term that its `@congr`
/// rule keeps apart: the rule's old or new binder for the regular argument
/// lacks the dep bit of the bound one. `layout` gives the rule's old and
/// new binder for each argument; the rule's bound binders come in the
/// order of the head's bound arguments, so one ordinal indexes both.
fn congrRestrictions(
    work: std.mem.Allocator,
    term_args: []const ArgInfo,
    rule_args: []const ArgInfo,
    layout: []const [2]usize,
) ![]const egraph.Restriction {
    var out: std.ArrayListUnmanaged(egraph.Restriction) = .empty;
    for (term_args, layout, 0..) |term_arg, pair, term_slot| {
        if (term_arg.bound) continue;
        const allowed = rule_args[pair[0]].deps & rule_args[pair[1]].deps;
        var bound_ordinal: u6 = 0;
        for (term_args, 0..) |bound_arg, bound_slot| {
            if (!bound_arg.bound) continue;
            if ((allowed >> bound_ordinal) & 1 == 0) {
                try out.append(work, .{
                    .bound_slot = @intCast(bound_slot),
                    .term_slot = @intCast(term_slot),
                });
            }
            bound_ordinal += 1;
        }
    }
    return out.items;
}

/// A rule's `ConversionRule.scoped` as the graph reads it.
fn ruleScopes(
    work: std.mem.Allocator,
    scoped: []const ConversionRule.Scoped,
) ![]const egraph.ScopedSlot {
    const out = try work.alloc(egraph.ScopedSlot, scoped.len);
    for (scoped, out) |entry, *slot| slot.* = .{
        .bound_slot = entry.bound,
        .part = @intCast(entry.param),
    };
    return out;
}

/// Name a refused congruence in the failure report; the first one found
/// wins.
fn noteBlockedCongr(
    result: *Result,
    env: *const GlobalEnv,
    maybe_blocked: ?lowering.BlockedCongr,
) void {
    if (result.blocked_congr != null) return;
    const blocked = maybe_blocked orelse return;
    const rule = &env.rules.items[blocked.rule_id];
    result.blocked_congr = .{
        .head = if (blocked.head) |head| env.terms.items[head].name else null,
        .rule = rule.name,
        .arg = rule.arg_names[blocked.arg_idx] orelse "_",
        .bound = rule.arg_names[blocked.bound_idx] orelse "_",
    };
}

/// A fact as the report names it: its reference, or the rule proving a
/// context member.
fn factText(
    work: std.mem.Allocator,
    context: *const Context,
    fact: lowering.Fact,
) ![]const u8 {
    return switch (fact.source) {
        .ref => |stated| try lowering.renderRefText(work, stated.ref),
        .hypothesis => |hyp| context.env.rules.items[hyp.rule_id].name,
    };
}

/// Name the citation the last failed `explain` refused; the first one
/// found wins.
fn noteOutOfScope(
    result: *Result,
    work: std.mem.Allocator,
    context: *const Context,
    pool: []const lowering.Fact,
    eg: *const egraph.EGraph,
) !void {
    if (result.scoped_fact != null) return;
    const miss = eg.explain_out_of_scope orelse return;
    result.scoped_fact = .{
        .head = switch (miss.origin) {
            .head => |head| context.env.terms.items[head].name,
            .rule => |rule_id| context.env.rules.items[rule_id].name,
        },
        .by_rule = miss.origin == .rule,
        .fact = try factText(work, context, pool[miss.pool_index]),
    };
}

/// For each fact, per parameter of the call's frame: the leaves of what
/// the fact rests on there (the parameter a line is stated at, or the
/// context member a hypothesis rule proves).
fn factScopes(
    work: std.mem.Allocator,
    theorem: *const TheoremContext,
    call: Call,
    pool: []const lowering.Fact,
) ![]const []const []const egraph.LeafId {
    const out = try work.alloc([]const []const egraph.LeafId, pool.len);
    for (pool, out) |fact, *fact_out| {
        const parts = try work.alloc([]const egraph.LeafId, call.params.len);
        for (parts) |*part| part.* = &.{};
        switch (fact.source) {
            .ref => |stated| for (stated.params, parts) |param, *part| {
                part.* = try exprLeaves(work, theorem, param);
            },
            .hypothesis => |hyp| {
                parts[hyp.param] = try exprLeaves(work, theorem, hyp.member);
            },
        }
        fact_out.* = parts;
    }
    return out;
}

fn exprLeaves(
    work: std.mem.Allocator,
    theorem: *const TheoremContext,
    expr: ExprId,
) ![]const egraph.LeafId {
    var out: std.ArrayListUnmanaged(egraph.LeafId) = .empty;
    try collectLeaves(work, theorem, expr, &out);
    return out.items;
}

fn collectLeaves(
    work: std.mem.Allocator,
    theorem: *const TheoremContext,
    expr: ExprId,
    out: *std.ArrayListUnmanaged(egraph.LeafId),
) !void {
    switch (theorem.interner.node(expr).*) {
        .variable => |var_id| {
            const leaf = leafIdFor(var_id);
            if (std.mem.indexOfScalar(egraph.LeafId, out.items, leaf) == null) {
                try out.append(work, leaf);
            }
        },
        .app => |app| for (app.args) |arg| {
            try collectLeaves(work, theorem, arg, out);
        },
        .placeholder => {},
    }
}

/// Name the lift the last failed `explain` refused, mapped from the
/// head's argument positions onto its `@congr` rule's binders.
fn noteExplainBlocked(
    result: *Result,
    context: *const Context,
    congr_map: *const CongrMap,
    eg: *const egraph.EGraph,
) void {
    const lift = eg.explain_blocked orelse return;
    const congr = congr_map.get(lift.head) orelse return;
    const term_args = context.env.terms.items[lift.head].args;
    const rule_args = context.env.rules.items[congr.rule_id].args;
    const bound_slot = lift.restriction.bound_slot;
    var ordinal: u6 = 0;
    for (term_args[0..bound_slot]) |arg| {
        if (arg.bound) ordinal += 1;
    }
    // Name whichever of the old/new pair is denied the variable.
    const pair = congr.args[lift.restriction.term_slot];
    const arg_idx = if ((rule_args[pair[0]].deps >> ordinal) & 1 != 0) pair[1] else pair[0];
    noteBlockedCongr(result, context.env, .{
        .head = lift.head,
        .rule_id = congr.rule_id,
        .arg_idx = arg_idx,
        .bound_idx = congr.args[bound_slot][0],
    });
}

/// The frame a `conversion?` call runs in: the goal's parameters and
/// what it states inside the frame.
const Call = struct {
    /// Zero when the goal is in no relation's frame: the call is over
    /// bare relations and `body` is the goal itself.
    frame: u32,
    params: []const ExprId,
    body: ExprId,
};

fn readCall(
    work: std.mem.Allocator,
    context: *const Context,
    theorem: *const TheoremContext,
    goal: ExprId,
) !Call {
    for (context.registry.frames.items, 1..) |stated, id| {
        const found = try work.alloc(?ExprId, stated.params);
        const body = stated.matchExpr(theorem, goal, found) orelse continue;
        const params = try work.alloc(ExprId, found.len);
        for (found, params) |param, *out| out.* = param.?;
        return .{ .frame = @intCast(id), .params = params, .body = body };
    }
    return .{ .frame = 0, .params = &.{}, .body = goal };
}

/// The `@congr` rule of each head in the call's frame, with its binder
/// layout. A bare `@congr` rule has one binder per bound argument and an
/// old/new pair per regular one, in argument order.
fn callCongruences(
    work: std.mem.Allocator,
    context: *const Context,
    frame: u32,
) !CongrMap {
    var out: CongrMap = .{};
    if (frame != 0) {
        for (context.registry.framed_congr.items) |entry| {
            if (entry.frame != frame) continue;
            // A parameter binder without a bound binder's dep bit: the
            // context there may not mention the variable.
            const term_args = context.env.terms.items[entry.head_term_id].args;
            const rule_args = context.env.rules.items[entry.rule_id].args;
            var scoped: std.ArrayListUnmanaged(lowering.Congr.Scoped) = .empty;
            for (entry.params, 0..) |binder, param| {
                for (term_args, entry.args, 0..) |term_arg, pair, arg| {
                    if (!term_arg.bound) continue;
                    var ordinal: u6 = 0;
                    for (rule_args[0..pair[0]]) |rule_arg| {
                        if (rule_arg.bound) ordinal += 1;
                    }
                    if ((rule_args[binder].deps >> ordinal) & 1 == 0) {
                        try scoped.append(work, .{ .param = param, .arg = arg });
                    }
                }
            }
            try out.put(work, entry.head_term_id, .{
                .rule_id = entry.rule_id,
                .params = entry.params,
                .args = entry.args,
                .scoped = scoped.items,
            });
        }
        return out;
    }
    var it = context.registry.congr_by_head.iterator();
    while (it.next()) |entry| {
        const term_args = context.env.terms.items[entry.key_ptr.*].args;
        const args = try work.alloc([2]usize, term_args.len);
        var binder: usize = 0;
        for (term_args, args) |term_arg, *pair| {
            if (term_arg.bound) {
                pair.* = .{ binder, binder };
                binder += 1;
            } else {
                pair.* = .{ binder, binder + 1 };
                binder += 2;
            }
        }
        try out.put(work, entry.key_ptr.*, .{
            .rule_id = entry.value_ptr.rule_id,
            .params = &.{},
            .args = args,
        });
    }
    return out;
}

/// The proven formulas a call may use, each with where it comes from.
/// Over bare relations these are the lines and hypotheses in scope. In
/// a frame they are the ones stated at the goal's parameters or at a
/// smaller context a `@conversion weaken` rule lifts from, then the
/// members of the goal's context that a `@conversion hypothesis` rule
/// proves.
fn collectFacts(
    work: std.mem.Allocator,
    context: *const Context,
    theorem: *TheoremContext,
    call: Call,
) ![]const lowering.Fact {
    var out: std.ArrayListUnmanaged(lowering.Fact) = .empty;
    const pool = try Refs.buildReferencePool(work, context, theorem);
    const enrolled = ConversionRules.of(context.provider_states);
    const stated = context.registry.frame(call.frame);
    const found = try work.alloc(?ExprId, stated.params);
    entries: for (pool) |entry| {
        const maybe_expr: ?ExprId = Refs.sourceRefExpr(context, theorem, entry.ref) catch null;
        if (call.frame == 0) {
            try out.append(work, .{
                .expr = maybe_expr,
                .source = .{ .ref = .{ .ref = entry.ref } },
            });
            continue;
        }
        const expr = maybe_expr orelse continue;
        // A relation defined as a statement of this frame is that
        // statement, at the parameters its definition gives.
        var read = expr;
        const body = while (true) {
            if (stated.matchExpr(theorem, read, found)) |body| break body;
            read = (try relationUnfolded(context, theorem, read)) orelse continue :entries;
        };
        const params = try work.alloc(ExprId, found.len);
        for (found, call.params, params, 0..) |have, want, *param_out, param| {
            const fit = try lowering.paramFit(
                work,
                context,
                theorem,
                call.frame,
                param,
                have.?,
                want,
            );
            if (fit == .no) continue :entries;
            param_out.* = have.?;
        }
        try out.append(work, .{
            .expr = body,
            .source = .{ .ref = .{ .ref = entry.ref, .params = params } },
        });
    }
    if (call.frame == 0) return out.items;
    for (try enrolled.factsIn(work, context.env, context.registry, call.frame)) |rule| {
        if (rule.kind != .hypothesis) continue;
        const combiner = AcuiBag.Combiner.of(context.registry, context.env, rule.combiner) orelse continue;
        var members: std.ArrayListUnmanaged(ExprId) = .empty;
        try combiner.spine().collect(work, theorem, call.params[rule.param], &members);
        for (members.items, 0..) |member, idx| {
            if (std.mem.indexOfScalar(ExprId, members.items[0..idx], member) != null) continue;
            const expr = if (rule.coercion) |coercion|
                switch (theorem.interner.node(member).*) {
                    .app => |app| if (app.term_id == coercion and app.args.len == 1)
                        app.args[0]
                    else
                        continue,
                    else => continue,
                }
            else
                member;
            try out.append(work, .{ .expr = expr, .source = .{ .hypothesis = .{
                .rule_id = rule.rule_id,
                .param = rule.param,
                .combiner = rule.combiner,
                .member = member,
            } } });
        }
    }
    return out.items;
}

/// Lower one explanation in both orientations and keep the shorter emission.
///
/// A step walked against its rule costs a `symm` line, so the way round
/// that cites more rules as they are stated is the shorter: a computation
/// grounded by a reduced-side reference (the `refl` pool line) traverses
/// the fold backwards, and reversed it runs forwards.
///
/// Each orientation gets its own `Lowerer` copied from `proto`, whose every
/// mutable field is still at its empty default.
fn lowerBothOrientations(
    proto: Lowerer,
    block_lines: []const ProofScript.ProofLine,
    job: LowerJob,
    steps: []const egraph.Step,
) !DualLowering {
    var lowerer = proto;
    try lowerer.seedLabels(block_lines);
    var result = DualLowering{
        .best = switch (job) {
            .pool => |ref| try lowerer.lower(
                ref.fact,
                ref.ref_term,
                ref.ref_expr,
                steps,
            ),
            .equation => |sides| try lowerer.lowerEquation(
                sides.lhs,
                sides.lhs_expr,
                sides.rhs_expr,
                steps,
                false,
            ),
        },
        .any_cap = lowerer.cap_tripped,
    };
    lowerer.release();
    if (result.best == null) {
        result.missing_congr = lowerer.missing_congr;
        result.blocked_congr = lowerer.blocked_congr;
    }

    var reversed_lowerer = proto;
    try reversed_lowerer.seedLabels(block_lines);
    const reversed_steps = try reverseSteps(proto.work, steps);
    const reversed = switch (job) {
        .pool => |ref| try reversed_lowerer.lowerReversed(
            ref.fact,
            ref.goal_term,
            ref.ref_expr,
            reversed_steps,
        ),
        .equation => |sides| try reversed_lowerer.lowerEquation(
            sides.rhs,
            sides.rhs_expr,
            sides.lhs_expr,
            reversed_steps,
            true,
        ),
    };
    reversed_lowerer.release();
    if (reversed != null and
        (result.best == null or
            reversed_lowerer.lines_emitted < lowerer.lines_emitted))
    {
        result.best = reversed;
    }
    result.any_cap = result.any_cap or reversed_lowerer.cap_tripped;
    if (result.best == null) {
        result.missing_congr =
            lowerer.missing_congr orelse reversed_lowerer.missing_congr;
        result.blocked_congr =
            lowerer.blocked_congr orelse reversed_lowerer.blocked_congr;
    }
    return result;
}

/// The goal's own sides, when the goal line is `rel(lhs, rhs)` for a
/// registered relation head.
const EqSides = struct {
    lhs: *const egraph.Term,
    rhs: *const egraph.Term,
    lhs_expr: ExprId,
    rhs_expr: ExprId,
};

/// Equation-goal detection against a seeded goal term. The side terms are
/// the goal term's children (relation heads are never AC-policied —
/// enrollment rejects a role certificate on a registered relation head
/// with `ConversionRoleRelationHead`, and a certificate's conclusion
/// relation is the homogeneous head itself, so no declaration order
/// evades the check — hence the top node is a plain application with
/// both slots resolved).
fn goalEqSides(
    theorem: *const TheoremContext,
    goal: ExprId,
    rel_heads: *const std.AutoArrayHashMapUnmanaged(u32, void),
    goal_term: *const egraph.Term,
) ?EqSides {
    const app = switch (theorem.interner.node(goal).*) {
        .app => |app| app,
        else => return null,
    };
    if (!rel_heads.contains(app.term_id)) return null;
    if (goal_term.children.len != 2) return null;
    const lhs = goal_term.children[0] orelse return null;
    const rhs = goal_term.children[1] orelse return null;
    return .{
        .lhs = lhs,
        .rhs = rhs,
        .lhs_expr = app.args[0],
        .rhs_expr = app.args[1],
    };
}

fn eqSidesConverged(
    eg: *const egraph.EGraph,
    maybe_sides: ?EqSides,
) bool {
    const sides = maybe_sides orelse return false;
    return eg.sameClass(
        termClass(eg, sides.lhs),
        termClass(eg, sides.rhs),
    );
}

/// Flip an explanation chain end-for-end: the step list reverses and each
/// step swaps endpoints and orientation. Positions stay valid — a step's
/// path components above its own redex are identical on both sides.
fn reverseSteps(
    work: std.mem.Allocator,
    steps: []const egraph.Step,
) ![]egraph.Step {
    const out = try work.alloc(egraph.Step, steps.len);
    for (steps, 0..) |step, idx| {
        out[steps.len - 1 - idx] = .{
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
            // A rule line cites its premises the same way whichever way
            // the chain runs. An image step's premise proves the step as
            // it first ran; `needs_symm` says to turn its line round.
            .premises = step.premises,
        };
    }
    return out;
}

/// Classify one hypothesis of a conditional `@conversion` rule for the
/// egraph (see `egraph.Rule.Premise`).
fn premiseFor(
    context: *const Context,
    rel_heads: *const std.AutoArrayHashMapUnmanaged(u32, void),
    frame: u32,
    decl: *const @import("../../env.zig").RuleDecl,
    hyp: TemplateExpr,
) egraph.Rule.Premise {
    const sort_name: ?[]const u8 = switch (hyp) {
        .app => |app| blk: {
            if (rel_heads.contains(app.term_id) and app.args.len == 2) {
                return .{ .template = hyp, .kind = .equation };
            }
            if (app.term_id >= context.env.terms.items.len) break :blk null;
            break :blk context.env.terms.items[app.term_id].ret_sort_name;
        },
        .binder => |idx| if (idx < decl.args.len)
            decl.args[idx].sort_name
        else
            null,
    };
    const class_level = if (sort_name) |name| blk: {
        const relation = context.registry.resolveRelationAt(
            context.env,
            name,
            frame,
        ) orelse break :blk false;
        break :blk relation.transport_id != null;
    } else false;
    return .{ .template = hyp, .kind = .fact, .class_level = class_level };
}

/// `expr` with its head unfolded, when the head is a relation that is a
/// definition; null otherwise.
fn relationUnfolded(
    context: *const Context,
    theorem: *TheoremContext,
    expr: ExprId,
) !?ExprId {
    const app = switch (theorem.interner.node(expr).*) {
        .app => |app| app,
        .variable, .placeholder => return null,
    };
    if (!context.registry.isRelationTerm(context.env, app.term_id)) return null;
    const term = &context.env.terms.items[app.term_id];
    if (!term.is_def or term.dummy_args.len != 0) return null;
    const body = term.body orelse return null;
    return try theorem.instantiateTemplate(body, app.args);
}

fn termClass(eg: *const egraph.EGraph, term: *const egraph.Term) egraph.EClassId {
    return eg.find(eg.nodes.items[term.node].class);
}

fn poolConverged(
    eg: *const egraph.EGraph,
    goal_term: *const egraph.Term,
    pool_terms: []const ?*const egraph.Term,
) bool {
    const goal_class = termClass(eg, goal_term);
    for (pool_terms) |maybe_term| {
        const ref_term = maybe_term orelse continue;
        if (eg.sameClass(termClass(eg, ref_term), goal_class)) return true;
    }
    return false;
}

/// Leaf encoding for variables: theorem vars on even ids, dummies on odd.
fn leafIdFor(var_id: VarId) egraph.LeafId {
    return switch (var_id) {
        .theorem_var => |idx| @as(egraph.LeafId, idx) << 1,
        .dummy_var => |idx| (@as(egraph.LeafId, idx) << 1) | 1,
    };
}

pub fn varIdForLeaf(leaf: egraph.LeafId) VarId {
    const idx: u32 = @intCast(leaf >> 1);
    return if (leaf & 1 == 0)
        .{ .theorem_var = idx }
    else
        .{ .dummy_var = idx };
}

/// Translate a concrete expression into the egraph, returning its resolved
/// seed term. Null when the expression is not concrete (placeholders) or
/// malformed against the term signatures.
fn addExpr(
    eg: *egraph.EGraph,
    env: *const GlobalEnv,
    theorem: *const TheoremContext,
    expr_id: ExprId,
) error{OutOfMemory}!?*const egraph.Term {
    switch (theorem.interner.node(expr_id).*) {
        .placeholder => return null,
        .variable => |var_id| {
            const shape = egraph.ENode{ .leaf = leafIdFor(var_id) };
            _ = try eg.add(shape);
            const node = (try eg.lookupNode(shape)).?;
            const term = try eg.allocator.create(egraph.Term);
            term.* = .{ .node = node, .children = &.{} };
            return term;
        },
        .app => |app| {
            if (app.term_id >= env.terms.items.len) return null;
            const decl = &env.terms.items[app.term_id];
            if (decl.args.len != app.args.len) return null;
            if (app.args.len == 2 and eg.ac_heads.contains(app.term_id)) {
                return try addAcExpr(eg, env, theorem, app.term_id, expr_id);
            }
            const children = try eg.allocator.alloc(
                egraph.Child,
                app.args.len,
            );
            const term_children = try eg.allocator.alloc(
                ?*const egraph.Term,
                app.args.len,
            );
            for (decl.args, app.args, 0..) |arg_info, child_expr, idx| {
                if (arg_info.bound) {
                    const var_id = switch (theorem.interner.node(child_expr).*) {
                        .variable => |v| v,
                        else => return null,
                    };
                    children[idx] = .{ .bound = leafIdFor(var_id) };
                    term_children[idx] = null;
                } else {
                    const child = (try addExpr(
                        eg,
                        env,
                        theorem,
                        child_expr,
                    )) orelse return null;
                    children[idx] = .{ .class = termClass(eg, child) };
                    term_children[idx] = child;
                }
            }
            const shape = egraph.ENode{ .app = .{
                .term_id = app.term_id,
                .children = children,
            } };
            _ = try eg.add(shape);
            const node = (try eg.lookupNode(shape)).?;
            const term = try eg.allocator.create(egraph.Term);
            term.* = .{ .node = node, .children = term_children };
            return term;
        },
    }
}

/// Translate a policied-head application: flatten the written tree over
/// the head, translate each member, intern the bag, and pair the member
/// terms against the node's sorted order. Null when the node spliced
/// deeper than the written tree (a member's class acquired a same-head bag
/// through unions) — extraction has no written subterm for those members,
/// so the ref is skipped cleanly.
fn addAcExpr(
    eg: *egraph.EGraph,
    env: *const GlobalEnv,
    theorem: *const TheoremContext,
    term_id: u32,
    expr_id: ExprId,
) error{OutOfMemory}!?*const egraph.Term {
    var member_exprs: std.ArrayListUnmanaged(ExprId) = .empty;
    try flattenAcExpr(eg.allocator, theorem, term_id, expr_id, &member_exprs);
    const member_terms = try eg.allocator.alloc(
        *const egraph.Term,
        member_exprs.items.len,
    );
    for (member_exprs.items, 0..) |member, idx| {
        member_terms[idx] = (try addExpr(eg, env, theorem, member)) orelse {
            return null;
        };
    }
    const members = try eg.allocator.alloc(
        egraph.EClassId,
        member_terms.len,
    );
    for (member_terms, 0..) |term, idx| {
        members[idx] = termClass(eg, term);
    }
    const shape = egraph.ENode{ .bag = .{
        .term_id = term_id,
        .members = members,
    } };
    _ = try eg.add(shape);
    const node = (try eg.lookupNode(shape)).?;
    const bag = switch (eg.nodes.items[node].node) {
        .bag => |bag| bag,
        else => return null,
    };
    if (bag.members.len != member_terms.len) return null;
    const children = try eg.allocator.alloc(
        ?*const egraph.Term,
        bag.members.len,
    );
    @memset(children, null);
    for (member_terms) |member_term| {
        const root = termClass(eg, member_term);
        var placed = false;
        for (bag.members, 0..) |member, idx| {
            if (children[idx] != null) continue;
            if (eg.find(member) != root) continue;
            children[idx] = member_term;
            placed = true;
            break;
        }
        if (!placed) return null;
    }
    const term = try eg.allocator.create(egraph.Term);
    term.* = .{ .node = node, .children = children };
    return term;
}

pub fn flattenAcExpr(
    allocator: std.mem.Allocator,
    theorem: *const TheoremContext,
    term_id: u32,
    expr_id: ExprId,
    out: *std.ArrayListUnmanaged(ExprId),
) error{OutOfMemory}!void {
    switch (theorem.interner.node(expr_id).*) {
        .app => |app| if (app.term_id == term_id and app.args.len == 2) {
            try flattenAcExpr(allocator, theorem, term_id, app.args[0], out);
            try flattenAcExpr(allocator, theorem, term_id, app.args[1], out);
            return;
        },
        else => {},
    }
    try out.append(allocator, expr_id);
}
