//! The `@conversion` and `@compute` directives and what they record: the
//! equations `conversion?` rewrites with.

const std = @import("std");
const Allocator = std.mem.Allocator;
const tactic = @import("../../tactic/api.zig");
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RewriteRegistry = @import("../../rewrite_registry.zig").RewriteRegistry;
const RelationFrame = @import("../../rewrite_registry.zig").RelationFrame;
const RuleDecl = @import("../../env.zig").RuleDecl;
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
const templateBinderMask = @import("../../rules.zig").templateBinderMask;

/// The role a `@conversion` annotation assigns its theorem. Direction
/// tokens (`ltr`/`rtl`/`both`) enroll ordinary saturation rules; the role
/// tokens `assoc`/`comm` instead certify the conclusion head's algebraic
/// law, letting `conversion?` absorb it into term representation (see
/// `docs/design_notes/ac_representation.md`). The `alpha` role enrolls an
/// alpha-renaming lemma (`rel(A x p, A y ([x/y] p))`) for the egraph's
/// pairing scheduler, which supplies the fresh binder from existing
/// instances instead of saturating it blindly (see
/// `docs/design_notes/conversion_alpha.md`). Role-annotated theorems are
/// validated against the exact law shape at annotation time.
pub const ConversionRole = enum { none, assoc, comm, alpha };

/// A `@conversion` rule: a theorem concluding `rel(lhs, rhs)` for a
/// registered `@relation`, enrolled for egraph saturation in `conversion?`
/// search. `ltr`/`rtl` record which orientations may be e-matched (the
/// matched side's binders instantiate the other side); a `both` annotation
/// sets both flags. Unlike `@rewrite` rules these never feed the
/// normalizer, so enrollment cannot change any existing search or
/// compilation behavior.
///
/// A direction rule may carry hypotheses: they enroll as `premises` (same
/// binder indexing as the conclusion) that the egraph discharges at match
/// time — an equational premise by e-class equality, any other by the
/// premise class being proven from the reference pool. Enrollment requires
/// every premise binder to be bound by the matched side, so a discharge
/// is a lookup, never a join (see
/// `docs/design_notes/conversion_conditional_rules.md`).
///
/// A role-annotated theorem (`role != .none`) records `head_term_id` — the
/// binary operator whose law it certifies. Until the bag representation
/// lands these enroll with both direction flags set (identical to `both`),
/// so enrollment stays semantics-preserving.
pub const ConversionRule = struct {
    rule_id: u32,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
    num_binders: usize,
    ltr: bool,
    rtl: bool,
    role: ConversionRole = .none,
    /// The certified operator for a role rule; null for direction rules.
    head_term_id: ?u32 = null,
    /// For an `alpha` role rule: binder slots of the renamed (lhs) and
    /// fresh (rhs-only) bound binder. Meaningless for other roles.
    alpha_old_slot: u32 = 0,
    alpha_new_slot: u32 = 0,
    /// The theorem's hypotheses, in declaration order (always empty for a
    /// role rule); for a rule in a frame, what each states inside it.
    premises: []const TemplateExpr = &.{},
    /// The frame the rule's statements stand in (`RewriteRegistry.frame`);
    /// zero for a bare relation. A `conversion?` call uses the rules of
    /// its goal's frame.
    frame: u32 = 0,
    /// For a rule in a frame: the bound binders a parameter of the frame
    /// may not depend on. An instance holds only at a context that says
    /// nothing about the variables bound there.
    scoped: []const Scoped = &.{},

    pub const Scoped = struct {
        /// The frame parameter.
        param: usize,
        /// The rule binder holding it.
        context: u32,
        /// The bound binder it may not depend on.
        bound: u32,
    };
};

/// A `@conversion hypothesis` or `@conversion weaken` annotation: where
/// the facts of a `conversion?` call in a frame come from. `hypothesis`
/// (`G, p ⇒ p`) makes every member of the goal's context a fact;
/// `weaken` (`G ⇒ p > G, H ⇒ p`) lifts a line proved in a smaller
/// context. The frame the rule serves is read when a call asks
/// (`ConversionRules.factsIn`), so the annotation may come before the
/// `@relation` stated in that frame.
pub const FactAnnotation = struct {
    rule_id: u32,
    kind: FactRule.Kind,
};

/// A `FactAnnotation` read in one frame.
pub const FactRule = struct {
    pub const Kind = enum { hypothesis, weaken };

    rule_id: u32,
    kind: Kind,
    /// The frame parameter whose value the rule splits into parts.
    param: usize,
    /// The `@acui` combiner joining the parts.
    combiner: u32,
    /// For `hypothesis`: the term wrapping a fact as a member of the
    /// parameter (a coercion), or null when the member is the fact.
    coercion: ?u32 = null,
};

/// A `@conversion`-enrolled definition: the def's own equation
/// `rel(definiens, head args)` as rule templates for egraph saturation.
/// `lhs` is the definiens (binder space = the def's args followed by its
/// hidden dummies, matching `TermDecl.body`); `rhs` is the synthesized head
/// application over the arg binders. `fold` e-matches the definiens and
/// instantiates the head; `unfold` the reverse. A def with hidden dummy
/// binders may only enroll `fold`: unfolding would have to invent a dummy
/// witness at every match (see
/// `docs/design_notes/conversion_def_folding.md`).
pub const DefConversionRule = struct {
    term_id: u32,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
    num_binders: usize,
    fold: bool,
    unfold: bool,
};

/// A theory's conversion rules, each list in declaration order.
pub const ConversionRules = struct {
    /// `@conversion` theorems. The egraph builds its own match-side head
    /// indexes per search call.
    conversions: std.ArrayListUnmanaged(ConversionRule) = .empty,
    /// `@conversion`-enrolled defs.
    defs: std.ArrayListUnmanaged(DefConversionRule) = .empty,
    /// `@compute` theorems: single-direction rules (exactly one of
    /// ltr/rtl, role always .none) the egraph applies through its directed
    /// fold scheduler instead of general saturation.
    computes: std.ArrayListUnmanaged(ConversionRule) = .empty,
    /// `@conversion hypothesis` and `@conversion weaken` annotations.
    facts: std.ArrayListUnmanaged(FactAnnotation) = .empty,

    pub const state_spec = tactic.stateSpec(ConversionRules);

    const none: ConversionRules = .{};

    /// The theory's conversion rules; none when the conversion provider's
    /// directives are not in the registry.
    pub fn of(states: *const tactic.States) *const ConversionRules {
        return states.get(ConversionRules) orelse &none;
    }

    pub fn clone(self: *const ConversionRules, allocator: Allocator) Allocator.Error!ConversionRules {
        return .{
            .conversions = try self.conversions.clone(allocator),
            .defs = try self.defs.clone(allocator),
            .computes = try self.computes.clone(allocator),
            .facts = try self.facts.clone(allocator),
        };
    }

    pub fn defByTerm(self: *const ConversionRules, term_id: u32) ?DefConversionRule {
        for (self.defs.items) |def_conv| {
            if (def_conv.term_id == term_id) return def_conv;
        }
        return null;
    }

    /// The fact rules of `frame`: the annotated rules that have their
    /// kind's shape in it, in declaration order.
    pub fn factsIn(
        self: *const ConversionRules,
        allocator: Allocator,
        env: *const GlobalEnv,
        registry: *const RewriteRegistry,
        frame: u32,
    ) Allocator.Error![]const FactRule {
        if (frame == 0 or self.facts.items.len == 0) return &.{};
        const stated = registry.frame(frame);
        const found = try allocator.alloc(?TemplateExpr, 2 * stated.params);
        defer allocator.free(found);
        var out: std.ArrayListUnmanaged(FactRule) = .empty;
        for (self.facts.items) |fact| {
            const rule = &env.rules.items[fact.rule_id];
            const shape = factShapeIn(registry, rule, fact.kind, stated, found) orelse continue;
            try out.append(allocator, .{
                .rule_id = fact.rule_id,
                .kind = fact.kind,
                .param = shape.param,
                .combiner = shape.combiner,
                .coercion = shape.coercion,
            });
        }
        return out.toOwnedSlice(allocator);
    }
};

pub const conversion_directive: tactic.Directive = .{
    .name = "@conversion",
    .summary = "conversion? equation",
    .term = true,
    .assertion = true,
    .handle = handleConversion,
    .idle = reportIdleFacts,
};

pub const compute_directive: tactic.Directive = .{
    .name = "@compute",
    .summary = "directed computation rule",
    .assertion = true,
    .handle = handleCompute,
};

fn handleConversion(_: ?*anyopaque, site: *const tactic.DirectiveSite) anyerror!void {
    const self = site.states.get(ConversionRules).?;
    const allocator = site.states.allocator;
    const env = site.env;
    var iter = std.mem.tokenizeAny(u8, site.args, " \t");
    const token = iter.next() orelse {
        return error.InvalidConversionAnnotation;
    };
    if (iter.next() != null) return error.InvalidConversionAnnotation;

    // On a term the annotation enrolls the definition itself (orientation
    // tokens `unfold`/`fold`/`both`); everything below is the theorem
    // path.
    if (site.attach == .term) {
        const term_id = env.term_names.get(site.name) orelse return;
        return enrollDef(self, site, term_id, token);
    }
    const rule_id = env.getRuleId(site.name) orelse return;
    if (std.meta.stringToEnum(FactRule.Kind, token)) |kind| {
        return enrollFact(self, site, rule_id, kind);
    }

    const role: ConversionRole = if (std.mem.eql(u8, token, "assoc"))
        .assoc
    else if (std.mem.eql(u8, token, "comm"))
        .comm
    else if (std.mem.eql(u8, token, "alpha"))
        .alpha
    else
        .none;
    const both = std.mem.eql(u8, token, "both");
    // Role rules enroll with both orientations (same as `both`). This
    // is permanent, not transitional: a head holding both certificates
    // plus @congr is absorbed into bag interning at search time and
    // skipped from enrollment there, but a single-certificate head
    // relies on these flags to saturate as an ordinary rule.
    // Exception: `alpha` enrolls only the lhs-match orientation — the
    // pairing scheduler supplies the fresh binder the rhs needs, so
    // no generic reverse orientation exists.
    const ltr = both or role != .none or std.mem.eql(u8, token, "ltr");
    const rtl = role != .alpha and
        (both or role != .none or std.mem.eql(u8, token, "rtl"));
    if (!ltr and !rtl) return error.InvalidConversionAnnotation;

    const rule = &env.rules.items[rule_id];

    for (self.conversions.items) |existing| {
        if (existing.rule_id == rule_id) {
            return error.DuplicateConversionAnnotation;
        }
    }
    // One egraph enrollment per theorem: a rule is saturated OR folded.
    for (self.computes.items) |existing| {
        if (existing.rule_id == rule_id) {
            return error.DuplicateConversionAnnotation;
        }
    }

    // Hypotheses enroll as premises the egraph discharges at match
    // time. A role certificate is representational (assoc/comm are
    // absorbed into bag interning, alpha drives the pairing
    // scheduler) and cannot carry a side condition.
    if (rule.hyps.len != 0 and role != .none) {
        return error.ConversionRuleHasHypotheses;
    }

    // Proof extraction lowers a conversion chain with the relation's
    // refl/trans/symm/transport laws.
    const stated = (try readStated(site, rule)) orelse return switch (rule.concl) {
        .app => |app| if (app.args.len == 2)
            error.ConversionMissingRelation
        else
            error.ConversionConclusionNotRelation,
        .binder => error.ConversionConclusionNotRelation,
    };
    const lhs = stated.lhs;
    const rhs = stated.rhs;

    // Role certificates are validated against the exact law shape
    // (before the generic orientation checks, whose validity the shape
    // implies — the role-specific diagnostic is the useful one).
    var head_term_id: ?u32 = null;
    var alpha_slots: [2]u32 = .{ 0, 0 };
    if (role == .alpha) {
        alpha_slots = try validateAlphaConversionShape(env, rule, lhs, rhs);
        head_term_id = lhs.app.term_id;
    } else if (role != .none) {
        // A representation-level law cannot carry dependency side
        // conditions, so the certificate must be binder-clean.
        for (rule.args) |arg| {
            if (arg.bound) return error.ConversionRoleBoundBinder;
        }
        const head = switch (role) {
            .comm => try validateCommShape(rule, stated.params, lhs, rhs),
            .assoc => try validateAssocShape(rule, stated.params, lhs, rhs),
            .none, .alpha => unreachable,
        };
        // A registered @relation head must stay a plain application:
        // local equations cite `rel(lhs, rhs)` nodes directly, and an
        // absorbed relation would intern them as bags.
        for (site.registry.relations.items) |relation| {
            const rel_id = env.term_names.get(
                relation.rel_term_name,
            ) orelse continue;
            if (rel_id == head) {
                return error.ConversionRoleRelationHead;
            }
        }
        // One certificate per law per operator.
        for (self.conversions.items) |existing| {
            if (existing.role == role and existing.head_term_id == head) {
                return error.DuplicateConversionRoleForHead;
            }
        }
        head_term_id = head;
    }

    // An alpha rule fails generic coverage by design (the fresh binder
    // is rhs-only); its shape validation above stands in.
    if (role != .alpha) {
        if (ltr) try validateConversionOrientation(lhs, rhs, stated.premises);
        if (rtl) try validateConversionOrientation(rhs, lhs, stated.premises);
    }

    try self.conversions.append(allocator, .{
        .rule_id = rule_id,
        .lhs = lhs,
        .rhs = rhs,
        .num_binders = rule.args.len,
        .ltr = ltr,
        .rtl = rtl,
        .role = role,
        .head_term_id = head_term_id,
        .alpha_old_slot = alpha_slots[0],
        .alpha_new_slot = alpha_slots[1],
        .premises = stated.premises,
        .frame = stated.frame,
        .scoped = stated.scoped,
    });
}

/// A rule's conclusion read as a relation statement, and its hypotheses
/// read in the same frame.
const Stated = struct {
    frame: u32,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
    premises: []const TemplateExpr,
    scoped: []const ConversionRule.Scoped = &.{},
    /// How many of the rule's binders are the frame's parameters.
    params: usize = 0,
};

/// Null when the conclusion is no statement of a registered relation. A
/// rule in a frame holds at any parameter: the parameters are distinct
/// regular binders, and every hypothesis stands in the frame at the same
/// ones.
fn readStated(site: *const tactic.DirectiveSite, rule: *const RuleDecl) !?Stated {
    const allocator = site.states.allocator;
    const statement = (try site.registry.relationStatement(
        allocator,
        site.env,
        rule.concl,
    )) orelse return null;
    if (statement.frame == 0) return .{
        .frame = 0,
        .lhs = statement.lhs,
        .rhs = statement.rhs,
        .premises = rule.hyps,
    };
    for (statement.params, 0..) |param, idx| {
        const binder = bareBinder(param) orelse return error.ConversionStatementFrame;
        if (rule.args[binder].bound) return error.ConversionStatementFrame;
        for (statement.params[0..idx]) |earlier| {
            if (earlier.eql(param)) return error.ConversionStatementFrame;
        }
    }
    const stated = site.registry.frame(statement.frame);
    const premises = try allocator.alloc(TemplateExpr, rule.hyps.len);
    const found = try allocator.alloc(?TemplateExpr, stated.params);
    defer allocator.free(found);
    for (rule.hyps, premises) |hyp, *out| {
        out.* = stated.matchTemplate(hyp, found) orelse
            return error.ConversionStatementFrame;
        for (found, statement.params) |hyp_param, param| {
            if (!hyp_param.?.eql(param)) return error.ConversionStatementFrame;
        }
    }
    var scoped: std.ArrayListUnmanaged(ConversionRule.Scoped) = .empty;
    for (statement.params, 0..) |param, idx| {
        const context = bareBinder(param).?;
        var ordinal: u6 = 0;
        for (rule.args, 0..) |arg, bound| {
            if (!arg.bound) continue;
            if ((rule.args[context].deps >> ordinal) & 1 == 0) {
                try scoped.append(allocator, .{
                    .param = idx,
                    .context = @intCast(context),
                    .bound = @intCast(bound),
                });
            }
            ordinal += 1;
        }
    }
    return .{
        .frame = statement.frame,
        .lhs = statement.lhs,
        .rhs = statement.rhs,
        .premises = premises,
        .scoped = try scoped.toOwnedSlice(allocator),
        .params = statement.params.len,
    };
}

/// Record a `@conversion hypothesis` or `@conversion weaken` rule. Only
/// what no frame can mend is refused here: the frame the rule has its
/// shape in may be registered later (`reportIdleFacts` has those that
/// never find one).
fn enrollFact(
    self: *ConversionRules,
    site: *const tactic.DirectiveSite,
    rule_id: u32,
    kind: FactRule.Kind,
) !void {
    const rule = &site.env.rules.items[rule_id];
    for (self.facts.items) |existing| {
        if (existing.rule_id == rule_id) return error.DuplicateConversionAnnotation;
    }
    if (rule.hyps.len != @intFromBool(kind == .weaken)) return error.ConversionFactShape;
    // A frame is a term around the statement.
    if (rule.concl == .binder) return error.ConversionFactShape;
    try self.facts.append(site.states.allocator, .{ .rule_id = rule_id, .kind = kind });
}

/// The fact annotations with their shape in no frame of the theory.
fn reportIdleFacts(
    _: ?*anyopaque,
    site: *const tactic.TheorySite,
    allocator: Allocator,
    out: *std.ArrayListUnmanaged(tactic.Idle),
) Allocator.Error!void {
    const self = ConversionRules.of(site.states);
    facts: for (self.facts.items) |fact| {
        const rule = &site.env.rules.items[fact.rule_id];
        for (site.registry.frames.items) |stated| {
            const found = try allocator.alloc(?TemplateExpr, 2 * stated.params);
            defer allocator.free(found);
            if (factShapeIn(site.registry, rule, fact.kind, stated, found) != null) continue :facts;
        }
        try out.append(allocator, .{ .name = rule.name, .err = error.ConversionFactNoFrame });
    }
}

const FactShape = struct { param: usize, combiner: u32, coercion: ?u32 };

/// The shape of `rule` as a fact rule in the frame `stated`, or null.
/// The conclusion is the frame around a bare binder `p`. One parameter
/// is an `@acui` combiner of two parts and the others are bare binders.
/// For `hypothesis` one part is `p`, or `p` under a one-argument term.
/// For `weaken` the one premise is the frame around `p` at bare
/// binders, one part is the premise's binder at that parameter, and the
/// other parameters are the premise's.
fn factShapeIn(
    registry: *const RewriteRegistry,
    rule: *const RuleDecl,
    kind: FactRule.Kind,
    stated: RelationFrame,
    found: []?TemplateExpr,
) ?FactShape {
    const concl_params = found[0..stated.params];
    const premise_params = found[stated.params..];
    const body = stated.matchTemplate(rule.concl, concl_params) orelse return null;
    const fact = bareBinder(body) orelse return null;
    if (kind == .weaken) {
        const premise_body = stated.matchTemplate(rule.hyps[0], premise_params) orelse return null;
        if (!premise_body.eql(body)) return null;
        for (premise_params) |param| {
            if (bareBinder(param.?) == null) return null;
        }
    }
    var shape: ?FactShape = null;
    for (concl_params, 0..) |param, idx| {
        const app = switch (param.?) {
            .binder => {
                if (kind == .weaken and !param.?.eql(premise_params[idx].?)) return null;
                continue;
            },
            .app => |app| app,
        };
        if (shape != null) return null;
        if (app.args.len != 2 or !registry.acui_by_head.contains(app.term_id)) return null;
        var coercion: ?u32 = null;
        const ok = switch (kind) {
            .hypothesis => blk: {
                for (app.args, 0..) |part, side| {
                    if (bareBinder(app.args[1 - side]) == null) continue;
                    if (bareBinder(part) == fact) break :blk true;
                    switch (part) {
                        .app => |wrapped| if (wrapped.args.len == 1 and
                            bareBinder(wrapped.args[0]) == fact)
                        {
                            coercion = wrapped.term_id;
                            break :blk true;
                        },
                        .binder => {},
                    }
                }
                break :blk false;
            },
            .weaken => blk: {
                const left = bareBinder(app.args[0]) orelse break :blk false;
                const right = bareBinder(app.args[1]) orelse break :blk false;
                const base = bareBinder(premise_params[idx].?).?;
                break :blk left != right and (left == base or right == base);
            },
        };
        if (!ok) return null;
        shape = .{ .param = idx, .combiner = app.term_id, .coercion = coercion };
    }
    return shape;
}

/// Enroll a hypothesis-free `rel(lhs, rhs)` theorem as a `@compute`
/// rule: a single-direction rewrite the `conversion?` egraph applies
/// through its directed fold scheduler instead of general
/// saturation. Bound binders are fine: the orientation check below
/// guarantees the match side binds every binder the target uses (a
/// fold never mints a fresh one), and dependency side conditions
/// ride the same dep gate as general saturation rules.
fn handleCompute(_: ?*anyopaque, site: *const tactic.DirectiveSite) anyerror!void {
    const self = site.states.get(ConversionRules).?;
    const allocator = site.states.allocator;
    const env = site.env;
    var iter = std.mem.tokenizeAny(u8, site.args, " \t");
    const token = iter.next() orelse {
        return error.InvalidComputeAnnotation;
    };
    if (iter.next() != null) return error.InvalidComputeAnnotation;

    const ltr = std.mem.eql(u8, token, "ltr");
    const rtl = std.mem.eql(u8, token, "rtl");
    if (!ltr and !rtl) return error.InvalidComputeAnnotation;

    // An unknown name is skipped like the other rule annotations.
    const rule_id = env.getRuleId(site.name) orelse return;
    const rule = &env.rules.items[rule_id];

    for (self.computes.items) |existing| {
        if (existing.rule_id == rule_id) {
            return error.DuplicateComputeAnnotation;
        }
    }
    for (self.conversions.items) |existing| {
        if (existing.rule_id == rule_id) {
            return error.DuplicateComputeAnnotation;
        }
    }

    if (rule.hyps.len != 0) return error.ComputeRuleHasHypotheses;

    const stated = (try readStated(site, rule)) orelse return switch (rule.concl) {
        .app => |app| if (app.args.len == 2)
            error.ComputeMissingRelation
        else
            error.ComputeConclusionNotRelation,
        .binder => error.ComputeConclusionNotRelation,
    };
    const lhs = stated.lhs;
    const rhs = stated.rhs;
    const orient_err = if (ltr)
        validateConversionOrientation(lhs, rhs, &.{})
    else
        validateConversionOrientation(rhs, lhs, &.{});
    orient_err catch |err| {
        return switch (err) {
            error.ConversionBareMatchSide => error.ComputeBareMatchSide,
            error.ConversionBinderNotCovered => error.ComputeBinderNotCovered,
            // No premises were passed.
            error.ConversionPremiseBinderNotCovered => unreachable,
        };
    };

    try self.computes.append(allocator, .{
        .rule_id = rule_id,
        .lhs = lhs,
        .rhs = rhs,
        .num_binders = rule.args.len,
        .ltr = ltr,
        .rtl = rtl,
        .role = .none,
        .frame = stated.frame,
        .scoped = stated.scoped,
    });
}

/// Enroll a definition for `conversion?` saturation. The orientation
/// token picks the e-matched direction(s): `fold` matches the definiens
/// and folds it to `head args`, `unfold` the reverse, `both` enrolls
/// both directions. A def with hidden dummy binders may only enroll
/// `fold` — its unfold direction would have to invent a fresh dummy
/// witness at every match, while the fold direction merely binds an
/// existing variable and checks freshness (see
/// `docs/design_notes/conversion_def_folding.md`).
fn enrollDef(
    self: *ConversionRules,
    site: *const tactic.DirectiveSite,
    term_id: u32,
    token: []const u8,
) !void {
    const allocator = site.states.allocator;
    const env = site.env;
    const both = std.mem.eql(u8, token, "both");
    const fold = both or std.mem.eql(u8, token, "fold");
    const unfold = both or std.mem.eql(u8, token, "unfold");
    if (!fold and !unfold) return error.InvalidDefConversionAnnotation;

    const term = &env.terms.items[term_id];
    if (!term.available or !term.is_def) return error.ConversionTermNotDef;
    const body = term.body orelse return error.ConversionTermNotDef;

    if (term.dummy_args.len != 0 and unfold) {
        return error.ConversionDefUnfoldHiddenDummies;
    }

    for (self.defs.items) |existing| {
        if (existing.term_id == term_id) {
            return error.DuplicateConversionAnnotation;
        }
    }

    // Lowering states each def step as a `refl` line the checker
    // closes through transparent unfolding, so the def's sort needs
    // the full relation vocabulary.
    if (site.registry.getRelationForSort(term.ret_sort_name) == null) {
        return error.ConversionMissingRelation;
    }

    // Synthesized `head args` side over the arg binders (hidden
    // dummies never appear on the head side).
    const head_args = try allocator.alloc(
        TemplateExpr,
        term.args.len,
    );
    for (head_args, 0..) |*slot, idx| slot.* = .{ .binder = idx };
    const head = TemplateExpr{
        .app = .{ .term_id = term_id, .args = head_args },
    };

    // Same coverage rules as theorem orientations: the match side must
    // be an application binding every binder the target instantiates
    // (fold additionally requires the definiens to mention every arg —
    // an egraph rule cannot invent the dropped ones).
    if (fold) try validateConversionOrientation(body, head, &.{});
    if (unfold) try validateConversionOrientation(head, body, &.{});

    try self.defs.append(allocator, .{
        .term_id = term_id,
        .lhs = body,
        .rhs = head,
        .num_binders = term.args.len + term.dummy_args.len,
        .fold = fold,
        .unfold = unfold,
    });
}

/// `@conversion comm` certificate: `rel(t(a, b), t(b, a))` with exactly
/// the two distinct bare binders and, beside the `params` parameters of
/// its frame, nothing else. Returns the head `t`.
fn validateCommShape(
    rule: *const RuleDecl,
    params: usize,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
) !u32 {
    if (rule.args.len != 2 + params) return error.ConversionCommRuleShape;
    const left = binaryAppArgs(lhs) orelse return error.ConversionCommRuleShape;
    const a = bareBinder(left.args[0]) orelse return error.ConversionCommRuleShape;
    const b = bareBinder(left.args[1]) orelse return error.ConversionCommRuleShape;
    if (a == b) return error.ConversionCommRuleShape;
    const right = binaryAppArgs(rhs) orelse return error.ConversionCommRuleShape;
    if (right.term_id != left.term_id) return error.ConversionCommRuleShape;
    if (!isBinder(right.args[0], b) or !isBinder(right.args[1], a)) {
        return error.ConversionCommRuleShape;
    }
    return left.term_id;
}

/// `@conversion assoc` certificate: `rel(t(t(a,b), c), t(a, t(b,c)))` in
/// either orientation, three distinct bare binders and, beside the
/// `params` parameters of its frame, no others. Returns the head `t`.
fn validateAssocShape(
    rule: *const RuleDecl,
    params: usize,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
) !u32 {
    if (rule.args.len != 3 + params) return error.ConversionAssocRuleShape;
    if (assocHead(lhs, rhs)) |head| return head;
    if (assocHead(rhs, lhs)) |head| return head;
    return error.ConversionAssocRuleShape;
}

/// Match `left = t(t(a,b), c)` against `right = t(a, t(b,c))` for distinct
/// binders a, b, c; null when the pair does not have that shape.
fn assocHead(left: TemplateExpr, right: TemplateExpr) ?u32 {
    const outer_l = binaryAppArgs(left) orelse return null;
    const inner_l = binaryAppArgs(outer_l.args[0]) orelse return null;
    if (inner_l.term_id != outer_l.term_id) return null;
    const a = bareBinder(inner_l.args[0]) orelse return null;
    const b = bareBinder(inner_l.args[1]) orelse return null;
    const c = bareBinder(outer_l.args[1]) orelse return null;
    if (a == b or a == c or b == c) return null;
    const outer_r = binaryAppArgs(right) orelse return null;
    if (outer_r.term_id != outer_l.term_id) return null;
    if (!isBinder(outer_r.args[0], a)) return null;
    const inner_r = binaryAppArgs(outer_r.args[1]) orelse return null;
    if (inner_r.term_id != outer_l.term_id) return null;
    if (!isBinder(inner_r.args[0], b)) return null;
    if (!isBinder(inner_r.args[1], c)) return null;
    return outer_l.term_id;
}

const BinaryApp = struct { term_id: u32, args: []const TemplateExpr };

fn binaryAppArgs(template: TemplateExpr) ?BinaryApp {
    const app = switch (template) {
        .app => |app| app,
        .binder => return null,
    };
    if (app.args.len != 2) return null;
    return .{ .term_id = app.term_id, .args = app.args };
}

fn bareBinder(template: TemplateExpr) ?usize {
    return switch (template) {
        .binder => |idx| idx,
        .app => null,
    };
}

/// One enrolled orientation must bind, on its matched side, every binder
/// the instantiated side uses (an egraph rule cannot invent variables)
/// and every binder a premise uses (a premise is checked by lookup after
/// the match, never joined; a premise-only binder is #239's multi-pattern
/// case and a hard error until then).
fn validateConversionOrientation(
    match: TemplateExpr,
    target: TemplateExpr,
    premises: []const TemplateExpr,
) !void {
    if (match != .app) return error.ConversionBareMatchSide;
    const match_mask = templateBinderMask(match);
    const target_mask = templateBinderMask(target);
    if (match_mask.overflow or target_mask.overflow) {
        return error.ConversionBinderNotCovered;
    }
    if ((target_mask.mask & ~match_mask.mask) != 0) {
        return error.ConversionBinderNotCovered;
    }
    for (premises) |premise| {
        const premise_mask = templateBinderMask(premise);
        if (premise_mask.overflow or
            (premise_mask.mask & ~match_mask.mask) != 0)
        {
            return error.ConversionPremiseBinderNotCovered;
        }
    }
}

/// `@conversion alpha` certificate: both sides applications of one head,
/// with exactly one argument position holding two DIFFERENT bound binders
/// (the renamed binder on the left, the fresh one on the right); the
/// position must be a bound argument position of the head term, and the
/// fresh binder must not occur anywhere on the left and must share the
/// renamed binder's sort. The right side's remaining structure (the
/// substitution image) is deliberately NOT validated: every scheduler fire
/// is a literal instance of the theorem, so a non-alpha-shaped rule is
/// merely useless, never unsound. Returns `.{ old_slot, new_slot }`.
fn validateAlphaConversionShape(
    env: *const GlobalEnv,
    rule: *const RuleDecl,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
) ![2]u32 {
    if (lhs != .app or rhs != .app) return error.ConversionAlphaRuleShape;
    const la = lhs.app;
    const ra = rhs.app;
    if (la.term_id != ra.term_id) return error.ConversionAlphaRuleShape;
    if (la.args.len != ra.args.len) return error.ConversionAlphaRuleShape;
    var old_slot: ?u32 = null;
    var new_slot: u32 = 0;
    var diff_pos: usize = 0;
    for (la.args, ra.args, 0..) |left, right, pos| {
        if (left != .binder or right != .binder) continue;
        if (left.binder == right.binder) continue;
        if (left.binder >= rule.args.len or right.binder >= rule.args.len) {
            return error.ConversionAlphaRuleShape;
        }
        if (!rule.args[left.binder].bound or !rule.args[right.binder].bound) {
            return error.ConversionAlphaRuleShape;
        }
        if (old_slot != null) return error.ConversionAlphaRuleShape;
        old_slot = @intCast(left.binder);
        new_slot = @intCast(right.binder);
        diff_pos = pos;
    }
    // The renamed position must be a bound argument position of the head
    // term: the egraph stores other positions as classes, so the pairing
    // scheduler could never collect an instance — the rule would enroll
    // but stay permanently inert.
    const head = env.terms.items[la.term_id];
    if (diff_pos >= head.args.len or !head.args[diff_pos].bound) {
        return error.ConversionAlphaRuleShape;
    }
    const old = old_slot orelse return error.ConversionAlphaRuleShape;
    if (!std.mem.eql(
        u8,
        rule.args[old].sort_name,
        rule.args[new_slot].sort_name,
    )) {
        return error.ConversionAlphaRuleShape;
    }
    const lhs_mask = templateBinderMask(lhs);
    if (lhs_mask.overflow or new_slot >= 64 or
        (lhs_mask.mask >> @intCast(new_slot)) & 1 != 0)
    {
        return error.ConversionAlphaRuleShape;
    }
    return .{ old, new_slot };
}

fn isBinder(template: TemplateExpr, expected_idx: usize) bool {
    return template == .binder and template.binder == expected_idx;
}
