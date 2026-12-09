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
//! standing for its recipe. A γ witness or cut is a witness variable closed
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
//! application, the written parts kept and each `auto?` proved
//! (`Prover` `Plan`).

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
    /// When set, every proof the checker accepts is added here and the
    /// search goes on, as past a rejected one; the run then ends without
    /// one (`Result.missed`).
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
    const facts = try forwardFacts(request, &theorem, &terms, &wvars, &catalog, pool_facts, sources, arena.allocator());
    var fact_index = try TermIndex.init(request.scratch, facts.len);
    defer fact_index.deinit();
    for (facts) |fact| try fact_index.addExpr(&terms, fact.expr);
    const fact_scratch = try arena.allocator().alloc(u64, fact_index.scratchLen());
    var keys = Keys{
        .allocator = request.scratch,
        .arena = arena.allocator(),
        .terms = &terms,
        .wvars = &wvars,
        .fact_vars = &.{},
    };
    defer keys.deinit();
    keys.fact_vars = try factVariables(&keys, facts, arena.allocator());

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
        .facts = facts,
        .fact_index = &fact_index,
        .fact_scratch = fact_scratch,
        .budget = request.budget,
        .close_out = .{ .ctx = &close_out, .tryFn = CloseOut.tryRoot },
        .guards = request.guards,
        .plan = if (root_plan) |*made| made else null,
    };
    defer prover.deinit();
    close_out.prover = &prover;
    defer if (request.counters) |c| {
        c.core_nodes += prover.stats.nodes;
        // A collected proof goes on as a rejected one does, but is none.
        c.core_rejects += prover.stats.rejects - close_out.collected;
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

/// Whether two rendered proofs are the same text.
fn sameApplication(a: RuleApplication, b: RuleApplication) bool {
    if (!std.mem.eql(u8, a.rule_name, b.rule_name)) return false;
    if (a.arg_bindings.len != b.arg_bindings.len or a.refs.len != b.refs.len) return false;
    for (a.arg_bindings, b.arg_bindings) |x, y| {
        if (!std.mem.eql(u8, x.name, y.name) or !std.mem.eql(u8, x.formula.text, y.formula.text)) return false;
    }
    for (a.refs, b.refs) |x, y| {
        if (!sameRef(x, y)) return false;
    }
    return true;
}

fn sameRef(a: ProofScript.Ref, b: ProofScript.Ref) bool {
    return switch (a) {
        .hyp => |x| b == .hyp and x.index == b.hyp.index and
            std.mem.eql(u8, x.name orelse "", b.hyp.name orelse ""),
        .line => |x| b == .line and std.mem.eql(u8, x.label, b.line.label),
        .application => |x| b == .application and sameApplication(x, b.application),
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
                try stated.put(request.scratch, canonical, {});
                // The rules the forward rule is made of, the innermost
                // first, each proving the major premise of the next.
                var below: ?*const Node = null;
                var from: ?*?*const Node = null;
                for (made.layers, 0..) |layer, n| {
                    const layer_bindings = try arena.alloc(ExprId, layer.args.len);
                    for (layer_bindings, layer.args) |*out, arg| out.* = try terms.instantiate(arg, values);
                    const children = try arena.alloc(?*const Node, layer.premises);
                    @memset(children, null);
                    if (layer.major) |major| children[major] = below;
                    if (made.slots[0].layer == n) from = &children[made.slots[0].child];
                    const node = try arena.create(Node);
                    node.* = .{ .step = .{ .rule = .{ .rule_id = layer.rule_id, .bindings = layer_bindings } }, .children = children };
                    below = node;
                }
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
    /// Close-outs `Request.collect` turned back: the proofs it took, and
    /// later routes to them.
    collected: usize = 0,

    fn tryRoot(ctx: *anyopaque, root: *const Node) prover_mod.Error!bool {
        const self: *CloseOut = @ptrCast(@alignCast(ctx));
        // A pool fact that states the goal is no proof line; a derived
        // fact that does is proved by the fact's recipe.
        switch (root.step) {
            .rule => {},
            .ref => |ref| if (ref != .application) return false,
        }
        const request = self.request;
        var namer = forward.Namer.init(request.scratch);
        defer namer.deinit();
        try namer.collectTheoremVars(self.theorem, self.prover.theorem_vars);
        defer self.names.clearAndFree(request.scratch);
        const mark = self.wvars.mark();
        defer self.wvars.rollback(mark);
        if (!try self.nameEigens(&namer, root)) return false;
        const application = switch (root.step) {
            .rule => (try self.render(&namer, root)) orelse return false,
            .ref => |ref| ref.application,
        };
        // Another route to a proof already collected is no other proof.
        if (request.collect) |list| for (list.items) |known| {
            if (sameApplication(known, application)) {
                self.collected += 1;
                return false;
            }
        };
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
            else => return false,
        };
        attempt.deinit();
        if (request.accept) |accept| {
            if (request.counters) |c| c.rest_check_lines += accept.checks;
            if (request.budget) |budget| try budget.spendCandidates(accept.checks);
            if (!try accept.func(accept.ctx, application)) return false;
        }
        if (request.collect) |list| {
            try list.append(request.out, application);
            self.collected += 1;
            return false;
        }
        self.found = application;
        return true;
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
