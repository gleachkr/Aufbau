//! The search core: a backward prover over the theory's own rules, in the
//! shape of blast (`docs/design_notes/shared_witness.md`, revision 2).
//!
//! It searches ground goals with the rules whose conclusion fixes every
//! binder but the quantifier witnesses and cuts (`catalog.zig`), over
//! `@acui` bags matched member by member, commutative ones in any order
//! and sequences in theirs (`terms.zig`),
//! unfolding a definition in a goal or fact where its head does not match,
//! and trying a goal in its `@rewrite` normal form. Its facts are the pool
//! refs and the ground facts forward saturation derived from them, each
//! standing for its recipe. In a theory with `@auto trigger` rules a goal
//! also has the facts forward rules derive from its own parts (`Seeder`). A γ witness or cut is a witness variable closed
//! by unification, a δ one (or a definition's dummy) an eigenvariable whose
//! name waits until the proof needs one (`wvars.zig`). Each hole of a
//! holey goal is a witness variable too, one the proof fills, and so is
//! each unknown of an inline slot's goal.
//!
//! A run tries the proofs of one step first (`Prover.one_step`), then
//! deepens. `exact?` stops after that pass, and takes every proof it finds
//! (`Request.collect`) to rank them.
//!
//! The run works in a clone of the call's theorem, discarded at the end.
//! The proof record is rendered as one `RuleApplication` tree with every
//! binding explicit, a witness variable or eigenvariable left unbound
//! named from its sort's `@vars` pool or the theorem's bound variables
//! (`Prover.pool`), and the checker validates it once
//! against the goal as written, holes and all (D5): the checker stays the
//! only authority on what the core returns.
//!
//! A line that already says part of its proof, with an `auto?` where the
//! rest should go, is searched to that outline (`Request.outline`): the
//! goal is the line's, and the proof found is the line's whole
//! application, the written parts kept, other markers among them, and
//! each `auto?` proved (`Prover` `Plan`).

const std = @import("std");
const ArenaAllocator = @import("../../../arena_allocator.zig").ArenaAllocator;
const ExprId = @import("../../../expr.zig").ExprId;
const TheoremContext = @import("../../../expr.zig").TheoremContext;
const ProofScript = @import("../../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const CompilerContext = @import("../../../compiler/context.zig").CompilerContext;
const types = @import("../../../tactic/types.zig");
const Context = types.Context;
const NameExprMap = types.NameExprMap;
const SearchCounters = types.SearchCounters;
const refs_mod = @import("../../../tactic/refs.zig");
const forward = @import("../forward.zig");
const Occurs = @import("../forward_occurs.zig").Occurs;
const AutoRules = @import("../auto_rules.zig").AutoRules;
const ExprModule = @import("../../../expr.zig");
const MetaStore = @import("../../../tactic/meta_store.zig").MetaStore;
const ref_index_mod = @import("../../../tactic/ref_index.zig");
const candidate_mod = @import("../../../tactic/candidate.zig");
const catalog_mod = @import("./catalog.zig");
const Terms = @import("./terms.zig").Terms;
const WVars = @import("./wvars.zig").WVars;
const Keys = @import("./keys.zig").Keys;
const TermIndex = @import("./term_index.zig").TermIndex;
const prover_mod = @import("./prover.zig");
const Prover = prover_mod.Prover;
const Node = prover_mod.Node;
const SurfaceExpr = @import("../../../surface_expr.zig");
const cloneNameExprMap = @import("../../../compiler/check.zig").cloneNameExprMap;

/// What a line already says of its proof, as its text has it.
pub const Outline = union(enum) {
    /// An `auto?`.
    hole,
    /// A reference the line cites.
    ref: ProofScript.Ref,
    /// Another marker, a tactic call or an open goal: the slot is left to
    /// it, whatever its goal comes to.
    other: RuleApplication,
    step: struct {
        rule_id: u32,
        /// By rule binder: the value the line writes, an expression of
        /// the call's theorem; null for a binder it leaves out.
        bindings: []const ?ExprId,
        premises: []const Outline,
    },
};

/// A further say on a proof the checker accepted for the goal: false
/// turns it back, and the search goes on.
pub const Accept = struct {
    ctx: *anyopaque,
    func: *const fn (ctx: *anyopaque, application: RuleApplication) error{OutOfMemory}!bool,
    /// The proof lines one call checks, each charged to the budget as a
    /// candidate is (`GlobalBudget.spendCandidates`).
    checks: usize,
};

pub const Request = struct {
    compiler: *CompilerContext,
    context: *const Context,
    /// The call's working theorem. The core works in a clone of it.
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,
    /// The theorem the pool refs are stated in.
    pool_theorem: *const TheoremContext,
    pool: []const refs_mod.RefPoolEntry,
    /// Facts forward saturation derived from the pool; those forward rules
    /// derived that hold no universal meta join the pool facts.
    derived: ?*types.DerivedPool = null,
    /// What stops the forward rules: of the catalog's too (`forwardFacts`).
    forward: types.ForwardOptions = .{},
    /// Give each goal the facts of its own parts (`Seeder`): set in a
    /// theory with `@auto trigger` and forward rules, where `derived` is
    /// null and the core runs the forward rules itself.
    seed: bool = false,
    /// The pool's index, for the forward rules the core runs.
    ref_index: ?*const ref_index_mod.Index = null,
    /// A concrete or holey goal; the core abstains on an implicit one.
    goal: types.Goal,
    /// What the goal's line already says of its proof; the core abstains
    /// on one it cannot follow (`plan`).
    outline: ?*const Outline = null,
    /// Null deepens until the budget runs out or a pass cuts nothing, so it
    /// needs a budget (`GenerateOptions.coreDepth`).
    max_depth: ?usize,
    guards: types.SearchGuards,
    /// Search only for proofs of one step, which every run tries first: a
    /// rule whose premises facts and closers close (`Prover.one_step`).
    one_step: bool = false,
    /// Search without the limits on a passed cut from the first depth
    /// (`Prover.relaxed`), which the run otherwise lifts only once the
    /// search under them has run out of alternatives. A run a goal's
    /// endless branch keeps deepening never gets there by itself.
    relaxed: bool = false,
    /// When set, every proof the search finishes is added here, not yet
    /// checked, and the search goes on, as past a rejected one; the run
    /// then ends without one (`Result.missed`).
    collect: ?*std.ArrayListUnmanaged(RuleApplication) = null,
    /// Asked of each proof the checker accepts, when the goal alone does
    /// not say whether a proof will do.
    accept: ?Accept = null,
    budget: ?*types.GlobalBudget,
    counters: ?*SearchCounters,
    /// Owns the returned application.
    out: std.mem.Allocator,
    scratch: std.mem.Allocator,
};

pub const Result = union(enum) {
    /// The goal is outside what the core searches.
    abstained: types.CoreDeclined,
    /// No proof: either none within `max_depth`, every depth up to it
    /// searched, or none at any depth (`exhausted`, `types.CoreEnd`).
    missed: struct { exhausted: bool },
    found: struct { application: RuleApplication, depth: usize },
};

pub fn run(request: Request) !Result {
    var arena = ArenaAllocator.init(request.scratch);
    defer arena.deinit();
    var theorem = try request.theorem.clone();
    defer theorem.deinit();
    var wvars = WVars{
        .allocator = request.scratch,
        .arena = arena.allocator(),
        .context = request.context,
        .theorem = &theorem,
    };
    defer wvars.deinit();
    var terms = try Terms.init(request.scratch, request.context, &theorem, &wvars);
    defer terms.deinit();
    const goal_expr = switch (request.goal) {
        .concrete => |expr| expr,
        .holey => |surface| (SurfaceExpr.internHoley(&theorem, request.context.env, surface, &wvars, mintHole) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return .{ .abstained = .unread },
        }) orelse return .{ .abstained = .unread },
        // An inline slot's goal, with an unknown where the enclosing rule
        // leaves a binder open.
        .implicit_whole_conclusion => |hint| blk: {
            var memo = std.AutoHashMapUnmanaged(ExprId, ExprId).empty;
            defer memo.deinit(request.scratch);
            break :blk try holesForUnknowns(&theorem, &wvars, hint orelse return .{ .abstained = .no_goal }, &memo, request.scratch);
        },
    };
    const goal = (try canonicalOf(&terms, goal_expr)) orelse {
        var seen = std.AutoHashMapUnmanaged(ExprId, void).empty;
        defer seen.deinit(request.scratch);
        const hidden = try holdsHiddenVariable(&theorem, &wvars, goal_expr, &seen, request.scratch);
        return .{ .abstained = if (hidden) .hidden_variable else .unread };
    };

    var catalog = try catalog_mod.build(request.scratch, request.context, &terms);
    defer catalog.deinit();
    var root_plan: ?prover_mod.Plan = null;
    if (request.outline) |outline| {
        root_plan = (try plan(request, &terms, &catalog, outline, arena.allocator())) orelse return .{ .abstained = .unread };
    }
    var sources: usize = 0;
    const pool_facts = try poolFacts(request, &theorem, &terms, arena.allocator(), &sources);
    var seeder = Seeder{
        .request = request,
        .theorem = &theorem,
        .terms = &terms,
        .wvars = &wvars,
        .catalog = &catalog,
        .arena = arena.allocator(),
        .store = MetaStore.init(request.scratch, request.context.env),
        .pool_facts = pool_facts[0..sources],
    };
    defer seeder.deinit();
    var fact_index: ?TermIndex = null;
    defer if (fact_index) |*index| index.deinit();
    var pool_set: prover_mod.FactSet = undefined;
    const base: *const prover_mod.FactSet = if (request.seed) try seeder.start() else blk: {
        const facts = try forwardFacts(request, &theorem, &terms, &wvars, &catalog, pool_facts, sources, arena.allocator());
        fact_index = try TermIndex.init(request.scratch, facts.len);
        for (facts) |fact| try fact_index.?.addExpr(&terms, fact.expr);
        pool_set = .{
            .facts = facts,
            .index = &fact_index.?,
            .scratch = try arena.allocator().alloc(u64, fact_index.?.scratchLen()),
        };
        break :blk &pool_set;
    };
    var keys = Keys{
        .allocator = request.scratch,
        .arena = arena.allocator(),
        .terms = &terms,
        .wvars = &wvars,
        .fact_vars = &.{},
    };
    defer keys.deinit();
    keys.fact_vars = try factVariables(&keys, base.facts, arena.allocator());

    // The pool tokens close-out takes join this copy as dummies of the
    // run's theorem (`Prover.poolVar`).
    var names = try cloneNameExprMap(request.scratch, request.theorem_vars);
    defer names.deinit();
    var close_out = CloseOut{ .request = request, .theorem = &theorem, .wvars = &wvars };
    var prover = Prover{
        .allocator = request.scratch,
        .arena = arena.allocator(),
        .kept = &arena,
        .records = ArenaAllocator.init(request.scratch),
        .context = request.context,
        .terms = &terms,
        .wvars = &wvars,
        .keys = &keys,
        .theorem_vars = &names,
        .catalog = &catalog,
        .facts = base,
        .base = base,
        .seeder = if (request.seed) .{ .ctx = &seeder, .func = Seeder.factsFor } else null,
        .budget = request.budget,
        .close_out = .{ .ctx = &close_out, .tryFn = CloseOut.tryRoot },
        .guards = request.guards,
        .plan = if (root_plan) |*made| made else null,
    };
    defer prover.deinit();
    close_out.prover = &prover;
    defer if (request.counters) |c| {
        c.core_nodes += prover.stats.nodes;
        c.core_bridges_skipped += prover.stats.bridges_skipped;
        // A collected proof goes on as a rejected one does, but is none.
        c.core_rejects += prover.stats.rejects - prover.stats.collected;
    };

    // The proofs of one step first: the commitment to a safe rule, or the
    // order of the depths, could otherwise reach the goal only by a longer
    // proof, or not within the budget.
    prover.one_step = true;
    if (request.counters) |c| c.gen_last_depth = 1;
    if (try prover.solve(goal, 1)) {
        return .{ .found = .{ .application = close_out.found.?, .depth = 1 } };
    }
    if (request.one_step) return .{ .missed = .{ .exhausted = true } };
    prover.one_step = false;
    prover.forget();
    if (request.relaxed) relax(&prover, request.counters);

    var depth: usize = 1;
    while (request.max_depth == null or depth <= request.max_depth.?) : (depth += 1) {
        if (request.counters) |c| c.gen_last_depth = depth;
        if (try prover.solve(goal, depth)) {
            return .{ .found = .{ .application = close_out.found.?, .depth = depth } };
        }
        if (prover.depth_cut) continue;
        if (prover.relaxed) return .{ .missed = .{ .exhausted = true } };
        relax(&prover, request.counters);
        depth = 0;
    }
    return .{ .missed = .{ .exhausted = false } };
}

/// Lift the prover's limits on a passed cut, and note for the miss report
/// that the run searched without them.
fn relax(prover: *Prover, counters: ?*SearchCounters) void {
    prover.relax();
    if (counters) |c| c.core_relaxed = true;
}

/// The prover's plan for `outline`, on `arena`, or null when the core
/// cannot follow it: a rule it does not apply (`catalog.zig`), not given
/// one premise per hypothesis, or a reference or written value it does
/// not read.
fn plan(
    request: Request,
    terms: *Terms,
    catalog: *const catalog_mod.Catalog,
    outline: *const Outline,
    arena: std.mem.Allocator,
) !?prover_mod.Plan {
    switch (outline.*) {
        .hole => return .hole,
        .ref => |ref| {
            const expr = refs_mod.sourceRefExpr(request.context, request.pool_theorem, ref) catch return null;
            return .{ .fact = .{ .ref = ref, .expr = (try canonicalOf(terms, expr)) orelse return null } };
        },
        .other => |marker| return .{ .fact = .{ .ref = .{ .application = marker }, .expr = null } },
        .step => |step| {
            const entry = catalog.entryOf(step.rule_id) orelse return null;
            if (step.premises.len != entry.premises.len) return null;
            const bindings = try arena.alloc(?ExprId, entry.statement(request.context).args.len);
            @memset(bindings, null);
            for (step.bindings, 0..) |binding, arg| {
                const value = (try canonicalOf(terms, binding orelse continue)) orelse return null;
                // An abstraction's statement is over its view's binders.
                const at = if (entry.abstraction) |abstraction|
                    for (abstraction.view.binder_map, 0..) |mapped, idx| {
                        if (mapped == arg) break idx;
                    } else return null
                else
                    arg;
                bindings[at] = value;
            }
            const premises = try arena.alloc(prover_mod.Plan, step.premises.len);
            for (premises, step.premises) |*premise, *written| {
                premise.* = (try plan(request, terms, catalog, written, arena)) orelse return null;
            }
            return .{ .step = .{ .entry = entry, .bindings = bindings, .premises = premises } };
        },
    }
}

/// `expr` in the core's canonical form, or null when the core does not
/// read it.
fn canonicalOf(terms: *Terms, expr: ExprId) !?ExprId {
    if (!try terms.supported(expr)) return null;
    return terms.canonical(expr) catch |err| switch (err) {
        error.Unsupported => null,
        else => |e| return e,
    };
}

/// Whether `expr` holds a variable a definition hides, as the checker
/// leaves it where a line unfolds the definition: a placeholder that is
/// neither a wvar nor an unknown.
fn holdsHiddenVariable(
    theorem: *const TheoremContext,
    wvars: *const WVars,
    expr: ExprId,
    seen: *std.AutoHashMapUnmanaged(ExprId, void),
    scratch: std.mem.Allocator,
) !bool {
    if ((try seen.getOrPut(scratch, expr)).found_existing) return false;
    switch (theorem.interner.node(expr).*) {
        .variable => return false,
        .placeholder => |pid| return wvars.of(expr) == null and theorem.placeholderKind(pid) == .dummy,
        .app => |app| {
            for (app.args) |arg| {
                if (try holdsHiddenVariable(theorem, wvars, arg, seen, scratch)) return true;
            }
            return false;
        },
    }
}

/// `expr` with a hole's wvar for each unknown it holds (a search meta), one
/// per distinct unknown.
fn holesForUnknowns(
    theorem: *TheoremContext,
    wvars: *WVars,
    expr: ExprId,
    memo: *std.AutoHashMapUnmanaged(ExprId, ExprId),
    scratch: std.mem.Allocator,
) !ExprId {
    if (memo.get(expr)) |done| return done;
    const result = switch (theorem.interner.node(expr).*) {
        .variable => expr,
        .placeholder => |pid| blk: {
            const info = theorem.placeholderInfo(pid) orelse break :blk expr;
            if (info.class != .meta) break :blk expr;
            break :blk try wvars.mintHole(info.sort_name, &.{});
        },
        .app => |app| blk: {
            const args = try scratch.alloc(ExprId, app.args.len);
            defer scratch.free(args);
            for (app.args, args) |arg, *out| out.* = try holesForUnknowns(theorem, wvars, arg, memo, scratch);
            break :blk try theorem.interner.internApp(app.term_id, args);
        },
    };
    try memo.put(scratch, expr, result);
    return result;
}

/// What two rendered proofs are compared by: their text, or only the rules
/// they apply and the references they cite.
const Likeness = enum { text, steps };

pub fn sameApplication(a: RuleApplication, b: RuleApplication, by: Likeness) bool {
    if (!std.mem.eql(u8, a.rule_name, b.rule_name)) return false;
    if (a.refs.len != b.refs.len) return false;
    if (by == .text) {
        if (a.arg_bindings.len != b.arg_bindings.len) return false;
        for (a.arg_bindings, b.arg_bindings) |x, y| {
            if (!std.mem.eql(u8, x.name, y.name) or !std.mem.eql(u8, x.formula.text, y.formula.text)) return false;
        }
    }
    for (a.refs, b.refs) |x, y| {
        if (!sameRef(x, y, by)) return false;
    }
    return true;
}

fn sameRef(a: ProofScript.Ref, b: ProofScript.Ref, by: Likeness) bool {
    return switch (a) {
        .hyp => |x| b == .hyp and x.index == b.hyp.index and
            std.mem.eql(u8, x.name orelse "", b.hyp.name orelse ""),
        .line => |x| b == .line and std.mem.eql(u8, x.label, b.line.label),
        .application => |x| b == .application and sameApplication(x, b.application, by),
    };
}

/// A hole's wvar, minted before the search starts (`WVars.mintHole`).
fn mintHole(wvars: *WVars, _: *TheoremContext, sort_name: []const u8, _: ?[]const u8) anyerror!?ExprId {
    return try wvars.mintHole(sort_name, &.{});
}

/// The pool facts the core can close a goal with, canonical, then the
/// ground facts forward rules derived, each standing for its recipe. Of
/// several facts stating one expression only the first is kept: the others
/// give the same proofs, citing another reference.
fn poolFacts(request: Request, theorem: *TheoremContext, terms: *Terms, arena: std.mem.Allocator, sources: *usize) ![]const prover_mod.Fact {
    var facts = std.ArrayListUnmanaged(prover_mod.Fact).empty;
    var stated = std.AutoHashMapUnmanaged(ExprId, void).empty;
    defer stated.deinit(request.scratch);
    for (request.pool) |entry| {
        const expr = refs_mod.sourceRefExpr(request.context, request.pool_theorem, entry.ref) catch continue;
        const canonical = (try canonicalOf(terms, expr)) orelse continue;
        if ((try stated.getOrPut(request.scratch, canonical)).found_existing) continue;
        try facts.append(arena, .{ .expr = canonical, .shape = try terms.shape(canonical), .proof = .{ .ref = entry.ref } });
    }
    sources.* = facts.items.len;
    if (request.derived) |dpool| for (dpool.refs) |*dref| {
        if (dref.has_universal_meta) continue;
        if (!try terms.supported(dref.shape)) continue;
        const canonical = terms.canonical(dref.shape) catch |err| switch (err) {
            error.Unsupported => continue,
            else => |e| return e,
        };
        if ((try stated.getOrPut(request.scratch, canonical)).found_existing) continue;
        const application = (try forward.materializeApplication(
            dpool,
            request.context,
            theorem,
            request.theorem_vars,
            null,
            dref,
            null,
        )) orelse continue;
        try facts.append(arena, .{
            .expr = canonical,
            .shape = try terms.shape(canonical),
            .proof = .{ .ref = .{ .application = application } },
        });
    };
    return facts.items;
}

/// `given` with what the catalog's forward rules (`Catalog.forward`) state
/// of each fact, and of what they state in turn: the eliminations of the
/// facts in hand, taken once before the search and never at a goal. A
/// derived fact stands for its proof (`Fact.proof`). A binder of the rule
/// that the fact it starts from leaves open (`all_elim`'s `t`) is a wvar
/// of the derived fact (`Fact.vars`), and of what is derived from it.
///
/// What stops it is what stops forward saturation (`forward_occurs.zig`):
/// a fact whose statement does not occur among the first `sources` facts,
/// the pool's, is kept only while few such facts come in a row
/// (`ForwardOptions.max_new_in_row`).
fn forwardFacts(
    request: Request,
    theorem: *TheoremContext,
    terms: *Terms,
    wvars: *WVars,
    catalog: *const catalog_mod.Catalog,
    given: []const prover_mod.Fact,
    sources: usize,
    arena: std.mem.Allocator,
) ![]const prover_mod.Fact {
    if (catalog.forward.len == 0) return given;
    var facts = std.ArrayListUnmanaged(prover_mod.Fact).empty;
    try facts.appendSlice(arena, given);
    var occurs = Occurs.init(request.context, theorem);
    defer occurs.deinit();
    for (given[0..sources]) |fact| try occurs.add(fact.expr);
    // Per fact, how many facts in a row up to it state something new.
    var new_runs = std.ArrayListUnmanaged(usize).empty;
    try new_runs.appendNTimes(arena, 0, given.len);
    var stated = std.AutoHashMapUnmanaged(ExprId, void).empty;
    defer stated.deinit(request.scratch);
    for (given) |fact| try stated.put(request.scratch, fact.expr, {});
    const Sink = struct {
        pub const Error = error{OutOfMemory};
        arena: std.mem.Allocator,
        found: std.ArrayListUnmanaged([]const ?ExprId) = .empty,
        pub fn match(self: *@This(), bindings: []const ?ExprId) Error!bool {
            try self.found.append(self.arena, try self.arena.dupe(?ExprId, bindings));
            return false;
        }
    };
    var at: usize = 0;
    while (at < facts.items.len) : (at += 1) {
        for (catalog.forward) |made| {
            const fact = facts.items[at];
            // The rule's one premise, matched as a conclusion would be.
            var probe = made.statement;
            probe.concl = made.statement.hyps[0];
            probe.hyps = &.{};
            var sink = Sink{ .arena = arena };
            _ = terms.matchConclusion(&probe, fact.expr, Sink, &sink) catch |err| switch (err) {
                error.Unsupported => continue,
                else => |e| return e,
            };
            each: for (sink.found.items) |bindings| {
                const values = try arena.alloc(ExprId, bindings.len);
                var vars = std.ArrayListUnmanaged(ExprId).empty;
                try vars.appendSlice(arena, fact.vars);
                for (values, bindings, made.statement.args) |*out, bound, arg| {
                    if (bound) |value| {
                        out.* = value;
                    } else {
                        if (arg.bound) continue :each;
                        out.* = try wvars.mint(arg.sort_name, &.{}, false);
                        try vars.append(arena, out.*);
                    }
                }
                const raw = terms.instantiate(made.statement.concl, values) catch |err| switch (err) {
                    error.Unsupported => continue,
                    else => |e| return e,
                };
                const normal = (try terms.openNormalForm(raw)) orelse raw;
                // A redex left standing states nothing yet.
                if (terms.headOf(normal)) |head| if (terms.isRewritten(head)) continue;
                if (!try terms.supported(normal)) continue;
                const canonical = terms.canonical(normal) catch |err| switch (err) {
                    error.Unsupported => continue,
                    else => |e| return e,
                };
                // Nor does a bare unknown.
                if (wvars.of(canonical) != null) continue;
                if (stated.contains(canonical)) continue;
                const new_run = if (try occurs.statement(canonical)) 0 else new_runs.items[at] + 1;
                if (new_run > request.forward.max_new_in_row) continue;
                // The rules the forward rule is made of, the innermost
                // first, each proving the major premise of the next.
                var below: ?*const Node = null;
                var from: ?*?*const Node = null;
                for (made.layers, 0..) |layer, n| {
                    const layer_bindings = try arena.alloc(ExprId, layer.args.len);
                    // An argument past what the search reads leaves the fact
                    // out, as a conclusion past it does.
                    for (layer_bindings, layer.args) |*out, arg| out.* = terms.instantiate(arg, values) catch |err| switch (err) {
                        error.Unsupported => continue :each,
                        else => |e| return e,
                    };
                    const children = try arena.alloc(?*const Node, layer.premises);
                    @memset(children, null);
                    if (layer.major) |major| children[major] = below;
                    if (made.slots[0].layer == n) from = &children[made.slots[0].child];
                    const node = try arena.create(Node);
                    node.* = .{ .step = .{ .rule = .{ .rule_id = layer.rule_id, .bindings = layer_bindings } }, .children = children };
                    below = node;
                }
                try stated.put(request.scratch, canonical, {});
                from.?.* = switch (fact.proof) {
                    .derived => |node| node,
                    .ref => |ref| leaf: {
                        const leaf = try arena.create(Node);
                        leaf.* = .{ .step = .{ .ref = ref }, .children = &.{} };
                        break :leaf leaf;
                    },
                };
                try facts.append(arena, .{
                    .expr = canonical,
                    .shape = try terms.shape(canonical),
                    .proof = .{ .derived = below.? },
                    .vars = vars.items,
                });
                try new_runs.append(arena, new_run);
            }
        }
    }
    return facts.items;
}

/// Gives each goal the facts of its own parts (`prover.Seeder`).
///
/// A *seed* is what an `@auto trigger` rule states of an instance of one
/// of its patterns in the goal, the binders the pattern does not name at
/// their sort's unit: `M ⊢ M` from `ax` with `(hyp a)`, for each member
/// `M` of a context. A goal's facts are the pool's and what forward rules
/// derive from the pool and the goal's seeds, which is what the context
/// yields by eliminations alone. A goal with a part still unknown has no
/// seeds of its own and keeps the facts of the goal above.
///
/// The facts are found once for each set of seeds. A new set takes the
/// forward pass of the goal above further when that goal's seeds are among
/// its own, as when a step added a member to the context, and the pool's
/// pass otherwise (`forward.Saturator.extend`). A derived fact stands for
/// its proof as steps of the record, so that a fresh variable in it is
/// named with the rest of the proof, as is the hidden variable of a
/// definition the pass unfolded (`CloseOut.withBoundNames`).
const Seeder = struct {
    request: Request,
    theorem: *TheoremContext,
    terms: *Terms,
    wvars: *WVars,
    catalog: *const catalog_mod.Catalog,
    /// The run's: holds the states and their facts.
    arena: std.mem.Allocator,
    /// The metas of every pass.
    store: MetaStore,
    /// The pool's own facts.
    pool_facts: []const prover_mod.Fact,
    /// The first is the pool's, with no seeds.
    states: std.ArrayListUnmanaged(*State) = .empty,
    /// By the seeds' keys, in order, each after its length.
    /// The state of each seed set met, or null for a set whose facts are
    /// past what the core reads, whose goals keep the facts they inherit.
    by_seeds: std.StringHashMapUnmanaged(?*State) = .empty,
    by_set: std.AutoHashMapUnmanaged(*const prover_mod.FactSet, *State) = .empty,
    /// The unit of a sort, for a binder no pattern names; null for a sort
    /// with none.
    units: std.StringHashMapUnmanaged(?ExprId) = .empty,

    const State = struct {
        sat: forward.Saturator,
        /// The seeds' keys, sorted.
        seeds: []const []const u8,
        /// The pool's facts and the ground facts of `sat`, before the
        /// catalog's forward rules (`forwardFacts`).
        kept: []const prover_mod.Fact,
        index: TermIndex,
        set: prover_mod.FactSet,
    };

    const Harvested = struct {
        seed: forward.Seed,
        /// The rule and the binders' values.
        key: []const u8,

        fn before(_: void, a: Harvested, b: Harvested) bool {
            return std.mem.order(u8, a.key, b.key) == .lt;
        }
    };

    fn deinit(self: *Seeder) void {
        const scratch = self.request.scratch;
        if (self.request.counters) |c| c.seeded_contexts += self.states.items.len -| 1;
        for (self.states.items) |state| {
            state.sat.deinit();
            state.index.deinit();
        }
        self.states.deinit(scratch);
        self.by_seeds.deinit(scratch);
        self.by_set.deinit(scratch);
        self.units.deinit(scratch);
        self.store.deinit();
    }

    /// The pool's facts and what forward rules derive from them: the facts
    /// of a goal with no seeds.
    fn start(self: *Seeder) !*const prover_mod.FactSet {
        const request = self.request;
        try self.states.ensureUnusedCapacity(request.scratch, 1);
        const state = try self.arena.create(State);
        state.sat = try forward.Saturator.begin(
            request.context,
            self.theorem,
            request.pool,
            request.ref_index,
            request.forward,
            request.budget,
            request.counters,
            &self.store,
            self.arena,
        );
        {
            errdefer state.sat.deinit();
            try state.sat.toFixpoint();
            if (request.counters) |c| {
                c.derived_ref_count += state.sat.derived.items.len;
                c.forward_layers_run += state.sat.layers_run;
                if (state.sat.exhausted) c.forward_saturation_exhausted = true;
            }
            state.seeds = &.{};
            try self.finish(state, null);
        }
        self.states.appendAssumeCapacity(state);
        try self.by_set.put(request.scratch, &state.set, state);
        try self.by_seeds.put(request.scratch, "", state);
        return &state.set;
    }

    fn factsFor(ctx: *anyopaque, goal: ExprId, inherited: *const prover_mod.FactSet) prover_mod.Error!*const prover_mod.FactSet {
        const self: *Seeder = @ptrCast(@alignCast(ctx));
        return self.make(goal, inherited) catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            error.SearchBudgetExhausted => error.SearchBudgetExhausted,
            error.SearchNestingExhausted => error.SearchNestingExhausted,
            error.SearchMemoryExhausted => error.SearchMemoryExhausted,
            else => inherited,
        };
    }

    fn make(self: *Seeder, goal: ExprId, inherited: *const prover_mod.FactSet) anyerror!*const prover_mod.FactSet {
        const request = self.request;
        const scratch = request.scratch;
        var local = ArenaAllocator.init(scratch);
        defer local.deinit();
        const resolved = try self.wvars.deref(goal, null);
        var open = std.ArrayListUnmanaged(u32).empty;
        try self.wvars.collectUnbound(local.allocator(), resolved, &open);
        for (open.items) |idx| if (!self.wvars.isEigen(idx)) return inherited;

        const seeds = try self.harvest(resolved, local.allocator());
        var key = std.ArrayListUnmanaged(u8).empty;
        for (seeds) |seed| {
            try key.appendSlice(local.allocator(), std.mem.asBytes(&@as(u32, @intCast(seed.key.len))));
            try key.appendSlice(local.allocator(), seed.key);
        }
        if (self.by_seeds.get(key.items)) |known| return if (known) |state| &state.set else inherited;

        const pool_state = self.states.items[0];
        const above = self.by_set.get(inherited) orelse pool_state;
        const from = for (above.seeds) |held| {
            if (!holds(seeds, held)) break pool_state;
        } else above;
        var fresh = std.ArrayListUnmanaged(forward.Seed).empty;
        for (seeds) |seed| {
            const known = for (from.seeds) |held| {
                if (std.mem.eql(u8, held, seed.key)) break true;
            } else false;
            if (!known) try fresh.append(local.allocator(), seed.seed);
        }

        const ticks = ExprModule.work_ticks_core;
        defer if (request.counters) |c| {
            c.seed_ticks += ExprModule.work_ticks_core -% ticks;
        };
        const kept_key = try self.arena.dupe(u8, key.items);
        const state = self.grow(from, fresh.items, seeds) catch |err| switch (err) {
            // A seed set past what the core reads adds no facts: the goal
            // keeps those it inherits, and the set is not tried again.
            error.Unsupported => {
                try self.by_seeds.put(scratch, kept_key, null);
                return inherited;
            },
            else => |e| return e,
        };
        try self.by_set.put(scratch, &state.set, state);
        try self.by_seeds.put(scratch, kept_key, state);
        return &state.set;
    }

    /// The state `from` saturated further with `fresh`, holding `seeds`.
    fn grow(self: *Seeder, from: *const State, fresh: []const forward.Seed, seeds: []const Harvested) anyerror!*State {
        try self.states.ensureUnusedCapacity(self.request.scratch, 1);
        const state = try self.arena.create(State);
        state.sat = try from.sat.fork();
        {
            errdefer state.sat.deinit();
            try state.sat.extend(fresh);
            if (state.sat.exhausted) return error.SearchBudgetExhausted;
            const keys = try self.arena.alloc([]const u8, seeds.len);
            for (keys, seeds) |*out, seed| out.* = try self.arena.dupe(u8, seed.key);
            state.seeds = keys;
            try self.finish(state, from);
        }
        self.states.appendAssumeCapacity(state);
        return state;
    }

    fn holds(seeds: []const Harvested, key: []const u8) bool {
        for (seeds) |seed| {
            if (std.mem.eql(u8, seed.key, key)) return true;
        }
        return false;
    }

    /// The seeds of `goal`, sorted by key, each once.
    fn harvest(self: *Seeder, goal: ExprId, allocator: std.mem.Allocator) ![]const Harvested {
        const context = self.request.context;
        const triggers = &AutoRules.of(context.provider_states).triggers;
        var subterms = std.ArrayListUnmanaged(ExprId).empty;
        var visited = std.AutoHashMapUnmanaged(ExprId, void).empty;
        try self.collectApps(goal, allocator, &visited, &subterms);
        ExprModule.work_ticks_core +%= types.core_wvar_weight * subterms.items.len;

        var out = std.ArrayListUnmanaged(Harvested).empty;
        const rule_limit = @min(context.available_rule_count, context.env.rules.items.len);
        // The few rules with patterns, in any order: the seeds are sorted
        // below.
        var marked = triggers.iterator();
        while (marked.next()) |entry| {
            const rule_id = entry.key_ptr.*;
            if (rule_id >= rule_limit) continue;
            const rule = &context.env.rules.items[rule_id];
            for (entry.value_ptr.items) |pattern| {
                subterm: for (subterms.items) |subterm| {
                    const bindings = try allocator.alloc(?ExprId, rule.args.len);
                    @memset(bindings, null);
                    if (!pattern.matches(self.theorem, subterm, bindings)) continue;
                    var key = std.ArrayListUnmanaged(u8).empty;
                    try key.appendSlice(allocator, std.mem.asBytes(&rule_id));
                    for (bindings, rule.args) |*binding, arg| {
                        if (binding.* == null) binding.* = (try self.unitOf(arg.sort_name)) orelse continue :subterm;
                        try key.appendSlice(allocator, std.mem.asBytes(&binding.*.?));
                    }
                    try out.append(allocator, .{ .seed = .{ .rule_id = rule_id, .bindings = bindings }, .key = key.items });
                }
            }
        }
        std.mem.sort(Harvested, out.items, {}, Harvested.before);
        var kept: usize = 0;
        for (out.items) |seed| {
            if (kept != 0 and std.mem.eql(u8, out.items[kept - 1].key, seed.key)) continue;
            out.items[kept] = seed;
            kept += 1;
        }
        return out.items[0..kept];
    }

    /// The applications in `expr`, each once, an application before its
    /// arguments.
    fn collectApps(
        self: *Seeder,
        expr: ExprId,
        allocator: std.mem.Allocator,
        visited: *std.AutoHashMapUnmanaged(ExprId, void),
        out: *std.ArrayListUnmanaged(ExprId),
    ) !void {
        const app = switch (self.theorem.interner.node(expr).*) {
            .app => |app| app,
            .variable, .placeholder => return,
        };
        if ((try visited.getOrPut(allocator, expr)).found_existing) return;
        try out.append(allocator, expr);
        for (app.args) |arg| try self.collectApps(arg, allocator, visited, out);
    }

    /// The unit of the `@acui` term that makes expressions of `sort_name`,
    /// the first declared when there are several.
    fn unitOf(self: *Seeder, sort_name: []const u8) !?ExprId {
        if (self.units.get(sort_name)) |known| return known;
        const context = self.request.context;
        var best: ?u32 = null;
        var unit_name: []const u8 = undefined;
        var combiners = context.registry.acui_by_head.iterator();
        while (combiners.next()) |entry| {
            const head = entry.key_ptr.*;
            if (head >= context.env.terms.items.len) continue;
            if (!std.mem.eql(u8, context.env.terms.items[head].ret_sort_name, sort_name)) continue;
            if (best == null or head < best.?) {
                best = head;
                unit_name = entry.value_ptr.unit_term_name;
            }
        }
        const unit: ?ExprId = if (best == null) null else if (context.env.term_names.get(unit_name)) |unit_id|
            try self.theorem.interner.internApp(unit_id, &.{})
        else
            null;
        try self.units.put(self.request.scratch, sort_name, unit);
        return unit;
    }

    /// Give `state` its facts: those of `from`, the state it was taken
    /// further from, and the ground facts derived since.
    fn finish(self: *Seeder, state: *State, from: ?*const State) !void {
        const request = self.request;
        const scratch = request.scratch;
        var local = ArenaAllocator.init(scratch);
        defer local.deinit();
        const prior: []const prover_mod.Fact = if (from) |above| above.kept else self.pool_facts;
        var kept = std.ArrayListUnmanaged(prover_mod.Fact).empty;
        try kept.appendSlice(self.arena, prior);
        var stated = std.AutoHashMapUnmanaged(ExprId, void).empty;
        defer stated.deinit(scratch);
        for (prior) |fact| try stated.put(scratch, fact.expr, {});
        const refs = state.sat.derived.items;
        const first = if (from) |above| above.sat.derived.items.len else 0;
        for (refs[first..]) |*dref| {
            // A seed states what its rule closes by itself.
            if (dref.sources.len == 0 or dref.has_universal_meta) continue;
            if (!try self.terms.supported(dref.shape)) continue;
            const canonical = self.terms.canonical(dref.shape) catch |err| switch (err) {
                error.Unsupported => continue,
                else => |e| return e,
            };
            if ((try stated.getOrPut(scratch, canonical)).found_existing) continue;
            const node = (try self.nodeOf(refs, dref, local.allocator())) orelse continue;
            try kept.append(self.arena, .{
                .expr = canonical,
                .shape = try self.terms.shape(canonical),
                .proof = .{ .derived = node },
            });
        }
        state.kept = kept.items;
        const facts = try forwardFacts(request, self.theorem, self.terms, self.wvars, self.catalog, state.kept, self.pool_facts.len, self.arena);
        state.index = try TermIndex.init(scratch, facts.len);
        errdefer state.index.deinit();
        for (facts) |fact| try state.index.addExpr(self.terms, fact.expr);
        state.set = .{
            .facts = facts,
            .index = &state.index,
            .scratch = try self.arena.alloc(u64, state.index.scratchLen()),
        };
    }

    /// The recipe of `dref` as steps of the proof record, or null when a
    /// step leaves a binder of its rule without a value.
    fn nodeOf(self: *Seeder, refs: []const types.DerivedRef, dref: *const types.DerivedRef, scratch: std.mem.Allocator) anyerror!?*const Node {
        var resolved = forward.ResolvedRecipe{};
        var pins = std.ArrayListUnmanaged(types.MetaAssignment).empty;
        if (!try forward.resolveRecipeValues(&self.store, refs, self.theorem, dref, scratch, &pins, &resolved)) return null;
        var cursor: usize = 0;
        return self.recipeNode(refs, dref, &resolved, &cursor);
    }

    fn recipeNode(
        self: *Seeder,
        refs: []const types.DerivedRef,
        dref: *const types.DerivedRef,
        resolved: *const forward.ResolvedRecipe,
        cursor: *usize,
    ) anyerror!?*const Node {
        const entry = resolved.order.items[cursor.*];
        cursor.* += 1;
        const rule = &self.request.context.env.rules.items[dref.rule_id];
        if (dref.bindings.len != rule.args.len) return null;
        const bindings = try self.arena.alloc(ExprId, rule.args.len);
        for (dref.bindings, entry.values) |binding, value| bindings[binding.arg_index] = value;
        const children = try self.arena.alloc(?*const Node, dref.sources.len);
        for (children, dref.sources) |*child, source| {
            child.* = switch (source) {
                .pool => |ref| leaf: {
                    const leaf = try self.arena.create(Node);
                    leaf.* = .{ .step = .{ .ref = ref }, .children = &.{} };
                    break :leaf leaf;
                },
                .derived => |idx| (try self.recipeNode(refs, &refs[idx], resolved, cursor)) orelse return null,
            };
        }
        const node = try self.arena.create(Node);
        node.* = .{ .step = .{ .rule = .{ .rule_id = dref.rule_id, .bindings = bindings } }, .children = children };
        return node;
    }
};

/// The variables `facts` mention, sorted.
fn factVariables(keys: *Keys, facts: []const prover_mod.Fact, arena: std.mem.Allocator) ![]const ExprId {
    var out = std.ArrayListUnmanaged(ExprId).empty;
    for (facts) |fact| {
        for (try keys.variables(fact.expr)) |variable| {
            if (std.mem.indexOfScalar(ExprId, out.items, variable) == null) try out.append(arena, variable);
        }
    }
    std.mem.sort(ExprId, out.items, {}, std.sort.asc(ExprId));
    return out.items;
}

/// Renders a finished proof record and checks it against the goal.
const CloseOut = struct {
    request: Request,
    theorem: *TheoremContext,
    wvars: *WVars,
    /// Set once the prover exists; names come from its naming pools.
    prover: *Prover = undefined,
    /// Names of the wvars left unbound, by wvar index, during one render.
    names: std.AutoHashMapUnmanaged(u32, ExprId) = .empty,
    found: ?RuleApplication = null,

    fn tryRoot(ctx: *anyopaque, record: *const Node) prover_mod.Error!prover_mod.Verdict {
        const self: *CloseOut = @ptrCast(@alignCast(ctx));
        // A pool fact that states the goal is no proof line; a derived
        // fact that does is proved by the fact's recipe.
        switch (record.step) {
            .rule => {},
            .ref => |ref| if (ref != .application) return .rejected,
        }
        const request = self.request;
        var local = ArenaAllocator.init(request.scratch);
        defer local.deinit();
        var bound_names = std.AutoHashMapUnmanaged(ExprId, ExprId).empty;
        const root = try self.withBoundNames(record, &bound_names, local.allocator());
        var namer = forward.Namer.init(request.scratch);
        defer namer.deinit();
        try namer.collectTheoremVars(self.theorem, self.prover.theorem_vars);
        defer self.names.clearAndFree(request.scratch);
        const mark = self.wvars.mark();
        defer self.wvars.rollback(mark);
        if (!try self.nameEigens(&namer, root)) return .rejected;
        const application = switch (root.step) {
            .rule => (try self.render(&namer, root)) orelse return .rejected,
            .ref => |ref| ref.application,
        };
        if (request.collect) |list| {
            if (request.budget) |budget| try budget.spendCandidate();
            // Another route to a proof already collected is no other proof.
            for (list.items) |known| if (sameApplication(known, application, .text)) return .collected;
            try list.append(request.out, application);
            return .collected;
        }
        if (request.counters) |c| c.full_try_candidate_calls += 1;
        if (request.budget) |budget| try budget.spendCandidate();
        var attempt = candidate_mod.probe(
            request.compiler,
            request.context,
            application,
            request.goal,
            // The caller's theorem: the text holds no wvar, and each probe
            // clones what it is given, here free of the run's placeholders.
            request.theorem,
            request.theorem_vars,
            .{ .counters = request.counters },
        ) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            // The proof nests too deep for the checker: the run stops as
            // at its own nesting guard (`types.SearchGuards.nesting`).
            error.CheckStackExhausted => return error.SearchNestingExhausted,
            else => return .rejected,
        };
        attempt.deinit();
        if (request.accept) |accept| {
            if (request.counters) |c| c.rest_check_lines += accept.checks;
            if (request.budget) |budget| try budget.spendCandidates(accept.checks);
            if (!try accept.func(accept.ctx, application)) return .rejected;
        }
        self.found = application;
        return .accepted;
    }

    /// `node`'s proof with bound names (`wvars.zig`) for the hidden
    /// variables of the definitions a forward pass unfolded in deriving a
    /// fact, which its recipe (`Seeder.nodeOf`) holds as placeholders. Like
    /// a dummy of `Terms.unfold`, such a name is kept out of the unfolding:
    /// of the premises that hold it of the step that unfolded the
    /// definition, the one nearest the facts. `named` gives each expression
    /// met so far with its names.
    fn withBoundNames(
        self: *CloseOut,
        node: *const Node,
        named: *std.AutoHashMapUnmanaged(ExprId, ExprId),
        arena: std.mem.Allocator,
    ) prover_mod.Error!*const Node {
        const step = switch (node.step) {
            .ref => return node,
            .rule => |rule| rule,
        };
        const children = try arena.alloc(?*const Node, node.children.len);
        for (children, node.children) |*out, child| out.* = try self.withBoundNames(child.?, named, arena);
        const bindings = try arena.alloc(ExprId, step.bindings.len);
        const first = self.wvars.count();
        for (bindings, step.bindings) |*out, value| out.* = try self.nameHidden(value, named, arena);
        if (self.wvars.count() != first) for (self.request.context.env.rules.items[step.rule_id].hyps) |hyp| {
            const premise = self.theorem.instantiateTemplate(hyp, bindings) catch |err| switch (err) {
                error.TemplateBinderOutOfRange => unreachable,
                else => |e| return e,
            };
            for (self.wvars.vars.items[first..]) |*wvar| {
                if (self.wvars.mentions(premise, wvar.expr)) wvar.introduced_at = premise;
            }
        };
        const out = try arena.create(Node);
        out.* = .{ .step = .{ .rule = .{ .rule_id = step.rule_id, .bindings = bindings } }, .children = children };
        return out;
    }

    /// `expr` with the bound names of the hidden variables in it, made now
    /// for those `named` does not have.
    fn nameHidden(
        self: *CloseOut,
        expr: ExprId,
        named: *std.AutoHashMapUnmanaged(ExprId, ExprId),
        arena: std.mem.Allocator,
    ) prover_mod.Error!ExprId {
        if (self.theorem.interner.placeholderFree(expr)) return expr;
        if (named.get(expr)) |known| return known;
        const result = switch (self.theorem.interner.node(expr).*) {
            .variable => unreachable,
            .placeholder => |pid| if (self.wvars.of(expr) != null)
                expr
            else
                try self.wvars.introduceName(self.theorem.placeholderInfo(pid).?.sort_name, null),
            .app => |app| result: {
                const args = try arena.alloc(ExprId, app.args.len);
                for (args, app.args) |*out, arg| out.* = try self.nameHidden(arg, named, arena);
                break :result try self.theorem.interner.internApp(app.term_id, args);
            },
        };
        try named.put(arena, expr, result);
        return result;
    }

    /// `node` as an application with every binding explicit, or null when
    /// a value has no source text (an unnamed binder or variable) or a
    /// wvar has no admissible name.
    fn render(self: *CloseOut, namer: *forward.Namer, node: *const Node) prover_mod.Error!?RuleApplication {
        const request = self.request;
        const step = node.step.rule;
        const rule = &request.context.env.rules.items[step.rule_id];
        const zero_span = ProofScript.Span{ .start = 0, .end = 0 };
        const bindings = try request.out.alloc(ProofScript.ArgBinding, step.bindings.len);
        for (bindings, step.bindings, 0..) |*binding, value, idx| {
            const name = rule.arg_names[idx] orelse return null;
            if (!try self.nameLeftovers(namer, value)) return null;
            const resolved = try self.wvars.deref(value, &self.names);
            const text = (try namer.render(request.out, request.context, self.theorem, resolved)) orelse return null;
            binding.* = .{
                .name = name,
                .name_span = zero_span,
                .formula = .{ .text = text, .span = zero_span },
                .span = zero_span,
            };
        }
        const refs = try request.out.alloc(ProofScript.Ref, node.children.len);
        for (refs, node.children) |*ref, child| {
            ref.* = switch (child.?.step) {
                .ref => |fact| fact,
                .rule => .{ .application = (try self.render(namer, child.?)) orelse return null },
            };
        }
        return RuleApplication{
            .rule_name = rule.name,
            .rule_span = zero_span,
            .arg_bindings = bindings,
            .refs_span = if (refs.len == 0) null else zero_span,
            .refs = refs,
            .span = zero_span,
        };
    }

    /// Name every eigenvariable the proof leaves unbound, oldest first, with
    /// the first variable of its sort's naming pool that, as named so far,
    /// none of its introduction goal, those of the eigenvariables bound to
    /// it, and the other arguments not depending on it of each step whose
    /// bound binder it is (MM0's condition) mention. Two eigenvariables may
    /// share a name when what neither must stay out of mentions the other.
    /// False when one has no name.
    fn nameEigens(self: *CloseOut, namer: *forward.Namer, root: *const Node) prover_mod.Error!bool {
        const scratch = self.request.scratch;
        var leftovers = std.ArrayListUnmanaged(u32).empty;
        defer leftovers.deinit(scratch);
        try self.collectLeftovers(root, &leftovers);
        const wvars = self.wvars;
        var eigens = std.ArrayListUnmanaged(u32).empty;
        defer eigens.deinit(scratch);
        for (leftovers.items) |idx| {
            if (wvars.isEigen(idx)) try eigens.append(scratch, idx);
        }
        // Indices grow with levels.
        std.mem.sort(u32, eigens.items, {}, std.sort.asc(u32));
        // What each must stay out of, in naming order.
        var avoid = std.AutoArrayHashMapUnmanaged(u32, std.ArrayListUnmanaged(ExprId)).empty;
        defer {
            for (avoid.values()) |*list| list.deinit(scratch);
            avoid.deinit(scratch);
        }
        for (eigens.items) |idx| try avoid.put(scratch, idx, .empty);
        // An eigenvariable bound to one of them is in the log; the wvars of
        // the branches the search left are not, and may be many.
        for (avoid.keys(), avoid.values()) |idx, *list| {
            const wvar = wvars.vars.items[idx];
            try list.append(scratch, wvar.introduced_at.?);
            try list.appendSlice(scratch, wvar.capture);
        }
        for (wvars.log.items) |entry| {
            const bound = switch (entry) {
                .bound => |bound| wvars.vars.items[bound],
                else => continue,
            };
            const goal = bound.introduced_at orelse continue;
            const list = avoid.getPtr(wvars.of(wvars.resolve(bound.expr)) orelse continue) orelse continue;
            try list.append(scratch, goal);
            try list.appendSlice(scratch, bound.capture);
        }
        if (!try self.collectBoundArgs(root, &avoid)) return false;
        var shared = std.AutoHashMapUnmanaged(ExprId, void).empty;
        defer shared.deinit(scratch);
        for (avoid.keys(), avoid.values()) |idx, list| {
            const wvar = wvars.vars.items[idx];
            for (list.items) |*expr| expr.* = try wvars.deref(expr.*, &self.names);
            const pool = try self.prover.pool(wvar.sort_name);
            const name = outer: for (pool) |candidate| {
                const variable = (try self.poolVar(namer, wvar.sort_name, candidate)) orelse continue;
                if (!wvars.isBound(variable)) continue;
                if (wvars.eigens.contains(variable) and !shared.contains(variable)) continue;
                for (list.items) |expr| {
                    if (wvars.mentions(expr, variable)) continue :outer;
                }
                // An older eigenvariable already named `variable` must not
                // have this one in what it stays out of.
                for (avoid.keys(), avoid.values()) |older, older_list| {
                    if (older == idx) break;
                    if (self.names.get(older).? != variable) continue;
                    for (older_list.items) |expr| {
                        if (wvars.mentions(expr, wvar.expr)) continue :outer;
                    }
                }
                break variable;
            } else {
                // Every pool name is in use here: the miss report names
                // the pool, as for the generation search.
                if (pool.len != 0) if (self.request.counters) |c| {
                    c.vars_pool_exhausted = .of(wvar.sort_name, pool.len);
                };
                return false;
            };
            try self.names.put(scratch, idx, name);
            try shared.put(scratch, name, {});
            try wvars.nameEigen(idx, name);
        }
        return true;
    }

    /// Add to `avoid` the arguments of each step of `node`'s proof that do
    /// not depend on a bound binder the step fixes to one of its
    /// eigenvariables. False when one of them holds that eigenvariable,
    /// which no name can then keep out.
    fn collectBoundArgs(
        self: *CloseOut,
        node: *const Node,
        avoid: *std.AutoArrayHashMapUnmanaged(u32, std.ArrayListUnmanaged(ExprId)),
    ) prover_mod.Error!bool {
        switch (node.step) {
            .ref => {},
            .rule => |step| {
                const args = self.request.context.env.rules.items[step.rule_id].args;
                for (args, step.bindings, 0..) |arg, value, idx| {
                    if (!arg.bound) continue;
                    const eigen = self.wvars.of(self.wvars.resolve(value)) orelse continue;
                    const list = avoid.getPtr(eigen) orelse continue;
                    for (args, step.bindings, 0..) |other, other_value, other_idx| {
                        if (other_idx == idx or other.deps & arg.deps != 0) continue;
                        if (self.wvars.mentions(other_value, self.wvars.vars.items[eigen].expr)) return false;
                        try list.append(self.request.scratch, other_value);
                    }
                }
            },
        }
        for (node.children) |child| {
            if (!try self.collectBoundArgs(child.?, avoid)) return false;
        }
        return true;
    }

    fn collectLeftovers(self: *CloseOut, node: *const Node, out: *std.ArrayListUnmanaged(u32)) prover_mod.Error!void {
        switch (node.step) {
            .ref => {},
            .rule => |step| for (step.bindings) |value| {
                try self.wvars.collectUnbound(self.request.scratch, value, out);
            },
        }
        for (node.children) |child| try self.collectLeftovers(child.?, out);
    }

    /// `candidate` as a variable of the theorem (`Prover.poolVar`); a token
    /// it takes now is named in `namer` too, which read the names before.
    fn poolVar(self: *CloseOut, namer: *forward.Namer, sort_name: []const u8, candidate: Prover.PoolName) prover_mod.Error!?ExprId {
        const variable = (try self.prover.poolVar(sort_name, candidate)) orelse return null;
        switch (candidate) {
            .variable => {},
            .token => |token| try namer.addDummy(self.theorem, self.prover.theorem_vars, token),
        }
        return variable;
    }

    /// Name each wvar `value` leaves unbound with the first variable of its
    /// sort's naming pool it admits (`WVars.admits`), unless an earlier
    /// binding already named it. False when one admits none. A hole's wvar
    /// of a bag's sort takes the bag's unit instead: no step fixed it, so
    /// any value does, and the unit is the least.
    fn nameLeftovers(self: *CloseOut, namer: *forward.Namer, value: ExprId) prover_mod.Error!bool {
        const scratch = self.request.scratch;
        var leftovers = std.ArrayListUnmanaged(u32).empty;
        defer leftovers.deinit(scratch);
        try self.wvars.collectUnbound(scratch, value, &leftovers);
        for (leftovers.items) |idx| {
            if (self.names.contains(idx)) continue;
            const sort_name = self.wvars.vars.items[idx].sort_name;
            if (self.wvars.vars.items[idx].hole) if (try self.prover.terms.unitOf(sort_name)) |unit| {
                try self.names.put(scratch, idx, unit);
                continue;
            };
            const name = for (try self.prover.pool(sort_name)) |candidate| {
                const variable = (try self.poolVar(namer, sort_name, candidate)) orelse continue;
                if (self.wvars.admits(idx, variable)) break variable;
            } else return false;
            try self.names.put(scratch, idx, name);
        }
        return true;
    }
};
