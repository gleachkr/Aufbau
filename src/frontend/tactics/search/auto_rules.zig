//! The `@auto` directive and what it records: how `auto?` may use a rule,
//! which terms are the theory's judgements, and which parts of a goal a
//! rule with no premises is stated for.

const std = @import("std");
const Allocator = std.mem.Allocator;
const tactic = @import("../../tactic/api.zig");
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
const hasPremiseOnlyBinder = @import("../../rules.zig").hasPremiseOnlyBinder;
const templateBinderMask = @import("../../rules.zig").templateBinderMask;
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RuleDecl = @import("../../env.zig").RuleDecl;

/// An `@auto trigger` pattern: a term over patterns, a binder of the rule,
/// which takes what stands in its place, or `_`, which takes anything.
pub const Pattern = union(enum) {
    wildcard,
    binder: usize,
    app: App,

    pub const App = struct { term_id: u32, args: []const Pattern };

    /// Whether `expr` is an instance. The binders the pattern names are
    /// read into `bindings`; one named twice must stand for one expression.
    pub fn matches(self: Pattern, theorem: *const TheoremContext, expr: ExprId, bindings: []?ExprId) bool {
        switch (self) {
            .wildcard => return true,
            .binder => |idx| {
                if (bindings[idx]) |known| return known == expr;
                bindings[idx] = expr;
                return true;
            },
            .app => |pattern| {
                const app = switch (theorem.interner.node(expr).*) {
                    .app => |app| app,
                    else => return false,
                };
                if (app.term_id != pattern.term_id or app.args.len != pattern.args.len) return false;
                for (pattern.args, app.args) |child, arg| {
                    if (!child.matches(theorem, arg, bindings)) return false;
                }
                return true;
            },
        }
    }
};

/// A theory's `@auto` rules, by rule id.
pub const AutoRules = struct {
    /// `@auto forward`: rules for forward saturation.
    forward: std.AutoHashMapUnmanaged(u32, void) = .empty,
    /// `@auto eager` rules → intra-band priority (1 = tried earliest).
    /// Every hypothesis binder of one is determined by its conclusion
    /// (`handleEager`).
    eager: std.AutoHashMapUnmanaged(u32, u8) = .empty,
    /// `@auto bridge`: a rule applied only with its premises already in
    /// hand (pool refs, forward-derived facts), never generating a premise.
    /// Weakening is the model case: `g ⊢ a > g , h ⊢ a` bridges a fact
    /// stated for a sub-context to a goal in a larger one; as a generating
    /// step it would choose which goal members to forget (2^n child
    /// searches that prove nothing a child of the goal could not).
    bridge: std.AutoHashMapUnmanaged(u32, void) = .empty,
    /// `@auto judgement`: a term that says its statement arguments hold,
    /// the others being the context they hold in (`nd`'s `p` in `g ⊢ p`),
    /// by term id; the value is the statement arguments as a bit mask,
    /// never zero.
    judgements: std.AutoHashMapUnmanaged(u32, u64) = .empty,
    /// `@auto trigger`: a rule with no premises, and the patterns whose
    /// instances in a goal it is stated for (`ax`'s `(hyp a)`: every
    /// member `a` of a context gives `a ⊢ a`). Those statements are what
    /// forward rules start from at that goal.
    triggers: std.AutoHashMapUnmanaged(u32, std.ArrayListUnmanaged(Pattern)) = .empty,

    /// `@auto cases`: a rule that splits a goal into cases, by rule id; the
    /// value is the premise that says what the cases are of (`or_elim`'s
    /// `g ⊢ a ∨ b`).
    cases: std.AutoHashMapUnmanaged(u32, usize) = .empty,

    pub const state_spec = tactic.stateSpec(AutoRules);

    const none: AutoRules = .{};

    /// The theory's `@auto` rules; none when the search provider's
    /// directives are not in the registry.
    pub fn of(states: *const tactic.States) *const AutoRules {
        return states.get(AutoRules) orelse &none;
    }

    pub fn clone(self: *const AutoRules, allocator: Allocator) Allocator.Error!AutoRules {
        var triggers: std.AutoHashMapUnmanaged(u32, std.ArrayListUnmanaged(Pattern)) = .empty;
        var lists = self.triggers.iterator();
        while (lists.next()) |entry| {
            try triggers.put(allocator, entry.key_ptr.*, try entry.value_ptr.clone(allocator));
        }
        return .{
            .triggers = triggers,
            .forward = try self.forward.clone(allocator),
            .eager = try self.eager.clone(allocator),
            .bridge = try self.bridge.clone(allocator),
            .judgements = try self.judgements.clone(allocator),
            .cases = try self.cases.clone(allocator),
        };
    }

    pub fn isForward(self: *const AutoRules, rule_id: u32) bool {
        return self.forward.contains(rule_id);
    }

    pub fn forwardCount(self: *const AutoRules) usize {
        return self.forward.count();
    }

    /// The rule's `@auto eager` priority (1 = earliest), or null when it
    /// is not in the eager band.
    pub fn eagerPriority(self: *const AutoRules, rule_id: u32) ?u8 {
        return self.eager.get(rule_id);
    }

    pub fn eagerCount(self: *const AutoRules) usize {
        return self.eager.count();
    }

    pub fn isBridge(self: *const AutoRules, rule_id: u32) bool {
        return self.bridge.contains(rule_id);
    }

    pub fn triggerCount(self: *const AutoRules) usize {
        return self.triggers.count();
    }

    /// The major premise of rule `rule_id`, when it is an `@auto cases`
    /// rule.
    pub fn casesMajor(self: *const AutoRules, rule_id: u32) ?usize {
        return self.cases.get(rule_id);
    }

    /// The statement arguments of term `term_id` as a bit mask, when it
    /// is an `@auto judgement`.
    pub fn statementArgs(self: *const AutoRules, term_id: u32) ?u64 {
        return self.judgements.get(term_id);
    }

    /// Whether `rule` concludes a judgement whose statement speaks of what
    /// its context does (`ax`'s `g , a ⊢ a`): some binder is in both. The
    /// statement of one that does not holds in any context.
    pub fn statesOfContext(self: *const AutoRules, rule: *const RuleDecl) bool {
        if (rule.concl != .app) return false;
        const app = rule.concl.app;
        const stated = self.statementArgs(app.term_id) orelse return false;
        var in_statement: u64 = 0;
        var in_context: u64 = 0;
        for (app.args, 0..) |arg, idx| {
            const held = if (idx < 64 and (stated >> @intCast(idx)) & 1 != 0) &in_statement else &in_context;
            held.* |= templateBinderMask(arg).mask;
        }
        return in_statement & in_context != 0;
    }
};

pub const directive: tactic.Directive = .{
    .name = "@auto",
    .summary = "search automation",
    .term = true,
    .assertion = true,
    .binder_names = binderNames,
    .pattern = triggerPattern,
    .handle = handle,
};

/// `@auto judgement` names its term's arguments.
fn binderNames(args: []const u8) ?[]const u8 {
    return afterMode(args, "judgement");
}

/// `@auto trigger` takes a pattern.
fn triggerPattern(args: []const u8) ?[]const u8 {
    return afterMode(args, "trigger");
}

/// What follows `mode` in `args`, when that is its mode.
fn afterMode(args: []const u8, mode: []const u8) ?[]const u8 {
    const text = std.mem.trimStart(u8, args, " \t");
    if (!std.mem.startsWith(u8, text, mode)) return null;
    const rest = text[mode.len..];
    if (rest.len != 0 and rest[0] != ' ' and rest[0] != '\t') return null;
    return rest;
}

fn handle(_: ?*anyopaque, site: *const tactic.DirectiveSite) anyerror!void {
    const rules = site.states.get(AutoRules).?;
    const allocator = site.states.allocator;
    var iter = std.mem.tokenizeAny(u8, site.args, " \t");
    const mode = iter.next() orelse return error.InvalidAutoAnnotation;
    // A term takes the one mode no rule takes.
    if (std.mem.eql(u8, mode, "judgement")) {
        if (site.attach != .term) return error.InvalidAutoAnnotation;
        return handleJudgement(rules, site, &iter);
    }
    if (site.attach != .assertion) return error.InvalidAutoAnnotation;
    if (std.mem.eql(u8, mode, "eager")) return handleEager(rules, site, &iter);
    if (std.mem.eql(u8, mode, "trigger")) return handleTrigger(rules, site, iter.rest());
    if (iter.next() != null) return error.InvalidAutoAnnotation;
    if (std.mem.eql(u8, mode, "forward")) {
        const rule_id = site.env.getRuleId(site.name) orelse return;
        try rules.forward.put(allocator, rule_id, {});
    } else if (std.mem.eql(u8, mode, "bridge")) {
        const rule_id = site.env.getRuleId(site.name) orelse return;
        // A bridge links facts in hand to the goal; without a premise
        // there is nothing to link.
        if (site.env.rules.items[rule_id].hyps.len == 0) return error.BridgeRuleHasNoHypotheses;
        try rules.bridge.put(allocator, rule_id, {});
    } else if (std.mem.eql(u8, mode, "cases")) {
        const rule_id = site.env.getRuleId(site.name) orelse return;
        const major = casesMajorOf(rules, &site.env.rules.items[rule_id]) orelse return error.InvalidCasesAnnotation;
        try rules.cases.put(allocator, rule_id, major);
    } else {
        return error.InvalidAutoAnnotation;
    }
}

/// The premise that says what the cases of `rule` are of; null when the
/// rule is no case split. The conclusion of one may state anything (`g ⊢ c`),
/// and every premise but that one states it again.
fn casesMajorOf(rules: *const AutoRules, rule: *const RuleDecl) ?usize {
    if (!statesAnything(rules, rule.concl)) return null;
    var major: ?usize = null;
    for (rule.hyps, 0..) |hyp, idx| {
        if (sameStatement(rules, hyp, rule.concl)) continue;
        if (major != null or statesAnything(rules, hyp)) return null;
        major = idx;
    }
    return if (rule.hyps.len > 1) major else null;
}

/// Whether `template` is a judgement whose statement arguments are binders.
fn statesAnything(rules: *const AutoRules, template: TemplateExpr) bool {
    if (template != .app) return false;
    const stated = rules.statementArgs(template.app.term_id) orelse return false;
    for (template.app.args, 0..) |arg, idx| {
        if (idx < 64 and (stated >> @intCast(idx)) & 1 != 0 and arg != .binder) return false;
    }
    return true;
}

/// Whether `hyp` states what `concl` does, whose statement arguments are
/// binders, whatever the contexts.
fn sameStatement(rules: *const AutoRules, hyp: TemplateExpr, concl: TemplateExpr) bool {
    if (hyp != .app or hyp.app.term_id != concl.app.term_id) return false;
    const stated = rules.statementArgs(concl.app.term_id).?;
    for (hyp.app.args, concl.app.args, 0..) |arg, same, idx| {
        if (idx >= 64 or (stated >> @intCast(idx)) & 1 == 0) continue;
        if (arg != .binder or arg.binder != same.binder) return false;
    }
    return true;
}

/// `@auto judgement ARG...`: the term is a judgement, and the arguments
/// named are what it states; every other argument is context. Of
/// `term nd (g: ctx) (p: wff): wff`, `@auto judgement p` says that
/// `g ⊢ p` states `p`. A premise that is the judgement over unknown
/// statements says nothing a proof search can start from, as a premise
/// that is a bare unknown does.
fn handleJudgement(
    rules: *AutoRules,
    site: *const tactic.DirectiveSite,
    iter: *std.mem.TokenIterator(u8, .any),
) !void {
    const term_id = site.env.term_names.get(site.name) orelse return;
    const term = &site.env.terms.items[term_id];
    var mask: u64 = 0;
    while (iter.next()) |name| {
        const idx = for (term.arg_names, 0..) |arg_name, idx| {
            if (std.mem.eql(u8, arg_name orelse continue, name)) break idx;
        } else return error.InvalidJudgementAnnotation;
        // A bound variable is stated by nothing, and a mask has 64 bits.
        if (idx >= 64 or term.args[idx].bound) return error.InvalidJudgementAnnotation;
        const bit = @as(u64, 1) << @intCast(idx);
        if (mask & bit != 0) return error.InvalidJudgementAnnotation;
        mask |= bit;
    }
    if (mask == 0) return error.InvalidJudgementAnnotation;
    try rules.judgements.put(site.states.allocator, term_id, mask);
}

/// `@auto eager [N]`: the rule joins the eager band — tried before the
/// other rules, committed to once an application reaches its subgoals (the
/// set-commit cut), and exempt from the `max_depth` budget (a "don't-care"
/// decomposition step). `N` is the intra-band priority (1 = earliest, the
/// default).
///
/// The rule must be invertible-shaped: every hypothesis binder determined
/// by the conclusion. A premise-only witness binder (`rex`-style
/// contraction) would make a depth-free eager step a self-feeding cascade,
/// so it is an annotation error.
fn handleEager(
    rules: *AutoRules,
    site: *const tactic.DirectiveSite,
    iter: *std.mem.TokenIterator(u8, .any),
) !void {
    var priority: u8 = 1;
    if (iter.next()) |token| {
        priority = std.fmt.parseInt(u8, token, 10) catch
            return error.InvalidAutoAnnotation;
        if (priority == 0) return error.InvalidAutoAnnotation;
        if (iter.next() != null) return error.InvalidAutoAnnotation;
    }
    const rule_id = site.env.getRuleId(site.name) orelse return;
    const rule = &site.env.rules.items[rule_id];
    // A premise-only binder would be left as an open witness.
    if (hasPremiseOnlyBinder(rule.args, rule.concl, rule.hyps)) {
        return error.EagerRuleDefersWitness;
    }
    try rules.eager.put(site.states.allocator, rule_id, priority);
}

/// `@auto trigger PATTERN`: the rule, which has no premises, is stated for
/// each instance of the pattern in a goal. The pattern is written in
/// prefix form over term names, the rule's binder names and `_`:
/// `(hyp a)`, `(imp a _)`. A binder the pattern does not name takes the
/// unit of its sort's `@acui` term, so it must have one. What the rule
/// states of the instances is what forward rules start from at that goal.
fn handleTrigger(rules: *AutoRules, site: *const tactic.DirectiveSite, text: []const u8) !void {
    const env = site.env;
    const rule_id = env.getRuleId(site.name) orelse return;
    const rule = &env.rules.items[rule_id];
    if (rule.hyps.len != 0) return error.TriggerRuleHasHypotheses;
    const allocator = site.states.allocator;

    var tokens = PatternTokens{ .text = text };
    const pattern = try parsePattern(allocator, env, rule, &tokens);
    if (tokens.next() != null) return error.InvalidTriggerAnnotation;
    // A lone binder or `_` would fit every part of a goal.
    if (pattern != .app) return error.InvalidTriggerAnnotation;

    const named = try allocator.alloc(bool, rule.args.len);
    defer allocator.free(named);
    @memset(named, false);
    try checkPattern(env, rule, pattern.app, named);
    for (rule.args, named) |arg, is_named| {
        if (is_named) continue;
        if (arg.bound or !hasUnit(site, arg.sort_name)) return error.TriggerBinderNotGround;
    }

    const gop = try rules.triggers.getOrPut(allocator, rule_id);
    if (!gop.found_existing) gop.value_ptr.* = .empty;
    try gop.value_ptr.append(allocator, pattern);
}

/// The tokens of a pattern: `(`, `)`, and the names between.
const PatternTokens = struct {
    text: []const u8,
    pos: usize = 0,

    fn next(self: *PatternTokens) ?[]const u8 {
        while (self.pos < self.text.len and std.ascii.isWhitespace(self.text[self.pos])) self.pos += 1;
        if (self.pos >= self.text.len) return null;
        const start = self.pos;
        if (self.text[start] == '(' or self.text[start] == ')') {
            self.pos += 1;
            return self.text[start..self.pos];
        }
        while (self.pos < self.text.len) : (self.pos += 1) {
            const ch = self.text[self.pos];
            if (std.ascii.isWhitespace(ch) or ch == '(' or ch == ')') break;
        }
        return self.text[start..self.pos];
    }
};

/// One pattern. A term takes as many patterns as it has arguments.
fn parsePattern(
    allocator: Allocator,
    env: *const GlobalEnv,
    rule: *const RuleDecl,
    tokens: *PatternTokens,
) anyerror!Pattern {
    const token = tokens.next() orelse return error.InvalidTriggerAnnotation;
    if (std.mem.eql(u8, token, ")")) return error.InvalidTriggerAnnotation;
    if (std.mem.eql(u8, token, "_")) return .wildcard;
    if (!std.mem.eql(u8, token, "(")) {
        for (rule.arg_names, 0..) |arg_name, idx| {
            if (std.mem.eql(u8, arg_name orelse continue, token)) return .{ .binder = idx };
        }
        return error.UnknownTriggerBinder;
    }
    const name = tokens.next() orelse return error.InvalidTriggerAnnotation;
    const term_id = env.term_names.get(name) orelse return error.UnknownTriggerTerm;
    const term = &env.terms.items[term_id];
    if (!term.available) return error.UnknownTriggerTerm;
    const args = try allocator.alloc(Pattern, term.args.len);
    for (args) |*slot| slot.* = try parsePattern(allocator, env, rule, tokens);
    const close = tokens.next() orelse return error.InvalidTriggerAnnotation;
    if (!std.mem.eql(u8, close, ")")) return error.InvalidTriggerAnnotation;
    return .{ .app = .{ .term_id = term_id, .args = args } };
}

/// Check the sorts of `app`'s arguments, and note in `named` the rule
/// binders it names. A bound argument of a term takes only `_`: what
/// stands there is a variable, which is not what a binder of the rule
/// can be given.
fn checkPattern(env: *const GlobalEnv, rule: *const RuleDecl, app: Pattern.App, named: []bool) anyerror!void {
    const term = &env.terms.items[app.term_id];
    for (term.args, app.args) |term_arg, child| switch (child) {
        .wildcard => {},
        .binder => |idx| {
            if (term_arg.bound) return error.TriggerBoundPosition;
            if (rule.args[idx].bound) return error.TriggerBinderNotGround;
            if (!std.mem.eql(u8, rule.args[idx].sort_name, term_arg.sort_name)) return error.TriggerSortMismatch;
            named[idx] = true;
        },
        .app => |child_app| {
            if (term_arg.bound) return error.TriggerBoundPosition;
            const child_term = &env.terms.items[child_app.term_id];
            if (!std.mem.eql(u8, child_term.ret_sort_name, term_arg.sort_name)) return error.TriggerSortMismatch;
            try checkPattern(env, rule, child_app, named);
        },
    };
}

/// Whether some `@acui` term makes expressions of `sort_name`, and so has
/// a unit of it.
fn hasUnit(site: *const tactic.DirectiveSite, sort_name: []const u8) bool {
    var heads = site.registry.acui_by_head.keyIterator();
    while (heads.next()) |head| {
        if (head.* >= site.env.terms.items.len) continue;
        if (std.mem.eql(u8, site.env.terms.items[head.*].ret_sort_name, sort_name)) return true;
    }
    return false;
}
