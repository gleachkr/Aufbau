//! Combined rules: `mp` applied ahead of time to every implication the
//! theory holds.
//!
//! A premise **states nothing** when it is a bare binder (`mp`'s `p`), or
//! an `@auto judgement` whose statement arguments are bare binders
//! (`g ⊢ p`): every fact fits it, so a search that starts from it guesses.
//! A rule with such a premise that its conclusion does not fix is
//! **mp-like** when exactly one other premise states something and holds
//! the binder: that premise is the rule's **major** (`p -> q`). Two
//! candidates decline the rule, and so does a conclusion that does not
//! state less than the major does (fewer terms, and no binder more
//! often): each use of an mp-like rule then leaves less to conclude
//! whatever its binders stand for, so the combining ends.
//!
//! An mp-like rule is applied here, once per catalog, at its major to
//! every plain rule whose conclusion fits it: from the lemma `A -> B`
//! comes the combined rule `A ⊢ B`, whose conclusion says which goals it
//! serves and whose premises say what is left to prove. A combined rule
//! combines again (`A -> B -> C` gives `A, B ⊢ C`). A step by one is
//! recorded as the steps it is made of (`Layer`), so the proof found
//! applies only the theory's own rules.
//!
//! What a combined rule is used for follows from what it states:
//!
//! - one whose conclusion **states something** is a rule goals try, unless
//!   a premise holds a statement binder the conclusion does not fix: that
//!   would be a cut (`A -> B` and `B -> C` give `A -> C` for any `B`), and
//!   the lemma is applied as itself;
//! - one whose conclusion states nothing (an elimination: from `∀ x p`
//!   comes `[t/x] p`) and that has one premise is a **forward** rule: the
//!   search applies it to the facts it holds before it starts, and never
//!   at a goal (`Catalog.forward`);
//! - any other is left out. A conclusion that states nothing over several
//!   premises is a case split, which the search takes only of a rule the
//!   theory marks `@auto cases` (`Prover.takeCases`).

const std = @import("std");
const Rules = @import("../../../rules.zig");
const TemplateExpr = Rules.TemplateExpr;
const AcuiBag = @import("../../../acui_bag.zig");
const ArgInfo = @import("../../../parse_recovery.zig").ArgInfo;
const RuleDecl = @import("../../../env.zig").RuleDecl;
const Context = @import("../../../tactic/types.zig").Context;
const Terms = @import("./terms.zig").Terms;
const AutoRules = @import("../auto_rules.zig").AutoRules;
const catalog = @import("./catalog.zig");

/// One rule of a combined rule, innermost first.
pub const Layer = struct {
    rule_id: u32,
    /// The rule's binders over the combined rule's.
    args: []const TemplateExpr,
    /// The premise the layer below proves; null for the innermost.
    major: ?usize,
    premises: usize,
};

/// Where a premise of a combined rule goes: a premise of one layer.
pub const Slot = struct { layer: usize, child: usize };

pub const Combined = struct {
    /// What the combined rule states, over binders of its own. It takes
    /// the name of its innermost rule.
    statement: RuleDecl,
    layers: []const Layer,
    /// Per premise of `statement`.
    slots: []const Slot,
};

/// What a statement says, by the theory's judgements.
pub const Reading = struct {
    context: *const Context,
    terms: *const Terms,
    judgements: *const AutoRules,

    fn bit(idx: usize) u64 {
        return @as(u64, 1) << @intCast(idx);
    }

    /// The binders `template` is made of when it states nothing: a bare
    /// binder, or a judgement over bare binders, its context aside.
    pub fn unknowns(self: Reading, template: TemplateExpr) ?u64 {
        const app = switch (template) {
            .binder => |idx| return bit(idx),
            .app => |app| app,
        };
        const stated = self.judgements.statementArgs(app.term_id) orelse return null;
        var mask: u64 = 0;
        for (app.args, 0..) |arg, idx| {
            if (idx >= 64 or stated & bit(idx) == 0) continue;
            switch (arg) {
                .app => return null,
                .binder => |binder| mask |= bit(binder),
            }
        }
        return mask;
    }

    /// Whether the conclusion `concl` says which goals it serves. One
    /// headed by a term some `@rewrite` rule rewrites does not: its
    /// normal form may have any head.
    fn fixesGoals(self: Reading, concl: TemplateExpr) bool {
        return switch (concl) {
            .binder => false,
            .app => |app| !self.terms.isRewritten(app.term_id) and self.unknowns(concl) == null,
        };
    }

    /// Whether a binder of sort `sort_name` stands for a statement of the
    /// kind `concl` makes: the conclusion itself, or under a judgement its
    /// statement arguments.
    fn isStatement(self: Reading, args: []const ArgInfo, concl: TemplateExpr, sort_name: []const u8) bool {
        const app = switch (concl) {
            .binder => |idx| return std.mem.eql(u8, args[idx].sort_name, sort_name),
            .app => |app| app,
        };
        const term = &self.context.env.terms.items[app.term_id];
        const stated = self.judgements.statementArgs(app.term_id) orelse
            return std.mem.eql(u8, term.ret_sort_name, sort_name);
        for (term.args, 0..) |param, idx| {
            if (idx < 64 and stated & bit(idx) != 0 and std.mem.eql(u8, param.sort_name, sort_name)) return true;
        }
        return false;
    }

    /// The major premise of `decl`, when it is mp-like.
    fn majorOf(self: Reading, decl: *const RuleDecl) ?usize {
        const fixed = catalog.rigidBinders(self.context, decl.concl);
        for (decl.hyps) |hyp| {
            const open = self.unknowns(hyp) orelse continue;
            if (open & fixed != 0) continue;
            var major: ?usize = null;
            var count: usize = 0;
            for (decl.hyps, 0..) |other, idx| {
                if (self.unknowns(other) != null) continue;
                if (Rules.templateBinderMask(other).mask & open == 0) continue;
                major = idx;
                count += 1;
            }
            if (count == 1 and self.statesLess(decl.concl, decl.hyps[major.?])) return major;
        }
        return null;
    }

    /// Add to `size` what `template` states: under a judgement its
    /// statement arguments, else the template itself.
    fn measure(self: Reading, template: TemplateExpr, size: *Size) void {
        if (template == .app) if (self.judgements.statementArgs(template.app.term_id)) |stated| {
            for (template.app.args, 0..) |arg, idx| {
                if (idx < 64 and stated & bit(idx) != 0) size.add(arg);
            }
            return;
        };
        size.add(template);
    }

    /// Whether `concl` states less than `major` whatever their binders
    /// stand for (`q` and `p -> q`; `a -> c` and `a -> b -> c`).
    fn statesLess(self: Reading, concl: TemplateExpr, major: TemplateExpr) bool {
        var less = Size{};
        var more = Size{};
        self.measure(concl, &less);
        self.measure(major, &more);
        var strict = less.apps < more.apps;
        if (less.apps > more.apps) return false;
        for (less.occurs, more.occurs) |here, there| {
            if (here > there) return false;
            if (here < there) strict = true;
        }
        return strict;
    }
};

/// The size of a template: its applications, and how often each binder
/// occurs.
const Size = struct {
    apps: usize = 0,
    occurs: [64]usize = @splat(0),

    fn add(self: *Size, template: TemplateExpr) void {
        switch (template) {
            .binder => |idx| self.occurs[idx] += 1,
            .app => |app| {
                self.apps += 1;
                for (app.args) |arg| self.add(arg);
            },
        }
    }
};

/// Whether rule `rule_id`, which the catalog admits, may be part of a
/// combined rule: one taken as it is stated.
pub fn isPlain(context: *const Context, entry: *const catalog.Rule) bool {
    if (entry.written_only) return false;
    if (entry.view != null or entry.abstraction != null or entry.witnesses.len != 0) return false;
    // A view the core does not read (the conclusion fixes every binder)
    // is the checker's affair.
    return !context.freshen_bindings.contains(entry.rule_id);
}

/// Whether `decl` has a bound binder or one that may depend on one.
fn hasDeps(decl: *const RuleDecl) bool {
    for (decl.args) |arg| {
        if (arg.bound or arg.deps != 0) return true;
    }
    return false;
}

/// Match `pattern` against `target`, binding the pattern's binders in `map`.
fn matchTemplate(pattern: TemplateExpr, target: TemplateExpr, map: []?TemplateExpr) bool {
    switch (pattern) {
        .binder => |idx| {
            if (map[idx]) |prev| return prev.eql(target);
            map[idx] = target;
            return true;
        },
        .app => |app| {
            if (target != .app or target.app.term_id != app.term_id or target.app.args.len != app.args.len) return false;
            for (app.args, target.app.args) |x, y| {
                if (!matchTemplate(x, y, map)) return false;
            }
            return true;
        },
    }
}

/// `template` with each binder replaced by its entry of `map`; a bag of a
/// unit and another member is that member.
fn substTemplate(arena: std.mem.Allocator, context: *const Context, template: TemplateExpr, map: []const TemplateExpr) !TemplateExpr {
    const app = switch (template) {
        .binder => |idx| return map[idx],
        .app => |app| app,
    };
    const args = try arena.alloc(TemplateExpr, app.args.len);
    for (args, app.args) |*out, arg| out.* = try substTemplate(arena, context, arg, map);
    if (args.len == 2) if (AcuiBag.Combiner.provable(context.registry, context.env, app.term_id)) |combiner| if (combiner.unit) |unit| {
        if (args[0] == .app and args[0].app.term_id == unit and args[0].app.args.len == 0) return args[1];
        if (args[1] == .app and args[1].app.term_id == unit and args[1].app.args.len == 0) return args[0];
    };
    return .{ .app = .{ .term_id = app.term_id, .args = args } };
}

/// A renaming of one statement's binders to another's, both ways.
const Renaming = struct {
    fwd: [64]?usize = @splat(null),
    back: [64]?usize = @splat(null),

    /// Whether `a` is `b` under the renaming, which the match extends.
    fn same(self: *Renaming, a: TemplateExpr, b: TemplateExpr) bool {
        switch (a) {
            .binder => |idx| {
                if (b != .binder) return false;
                if (self.fwd[idx]) |to| return to == b.binder;
                if (self.back[b.binder] != null) return false;
                self.fwd[idx] = b.binder;
                self.back[b.binder] = idx;
                return true;
            },
            .app => |app| {
                if (b != .app or b.app.term_id != app.term_id or b.app.args.len != app.args.len) return false;
                for (app.args, b.app.args) |x, y| {
                    if (!self.same(x, y)) return false;
                }
                return true;
            },
        }
    }

    /// Whether the premises `a[at..]` are those of `b` not yet `used`, in
    /// some order.
    fn samePremises(self: *Renaming, a: []const TemplateExpr, b: []const TemplateExpr, used: []bool, at: usize) bool {
        if (at == a.len) return true;
        for (b, 0..) |other, idx| {
            if (used[idx]) continue;
            const kept = self.*;
            if (self.same(a[at], other)) {
                used[idx] = true;
                if (self.samePremises(a, b, used, at + 1)) return true;
                used[idx] = false;
            }
            self.* = kept;
        }
        return false;
    }
};

/// Whether two statements are one up to the names of their binders and
/// the order of their premises.
fn sameStatement(allocator: std.mem.Allocator, a: *const RuleDecl, b: *const RuleDecl) std.mem.Allocator.Error!bool {
    if (a.hyps.len != b.hyps.len or a.args.len != b.args.len) return false;
    if (a.args.len > 64) return false;
    var renaming = Renaming{};
    if (!renaming.same(a.concl, b.concl)) return false;
    const used = try allocator.alloc(bool, b.hyps.len);
    defer allocator.free(used);
    @memset(used, false);
    return renaming.samePremises(a.hyps, b.hyps, used, 0);
}

/// A statement the mp-like rules are applied to: a plain rule, or a
/// combined rule that states something.
const Item = struct {
    decl: *const RuleDecl,
    layers: []const Layer,
    slots: []const Slot,
    /// The innermost rule.
    origin: u32,
};

const Outer = struct { rule_id: u32, major: usize };

/// Add to `lists` the combined rules of the plain rules `plain` that
/// goals try, and to `forward` those applied to the facts. The records
/// go on `arena`, which lives as long as the catalog; the entries of
/// `lists` own their lists on `allocator` as its other entries do.
pub fn add(
    allocator: std.mem.Allocator,
    arena: std.mem.Allocator,
    context: *const Context,
    terms: *const Terms,
    lists: *std.AutoHashMapUnmanaged(u32, std.ArrayListUnmanaged(catalog.Rule)),
    plain: []const u32,
    rule_count: usize,
    forward: *std.ArrayListUnmanaged(*const Combined),
) !void {
    const reading = Reading{ .context = context, .terms = terms, .judgements = AutoRules.of(context.provider_states) };
    var outers = std.ArrayListUnmanaged(Outer).empty;
    defer outers.deinit(allocator);
    for (plain) |rule_id| {
        const decl = &context.env.rules.items[rule_id];
        if (hasDeps(decl)) continue;
        if (reading.majorOf(decl)) |major| try outers.append(allocator, .{ .rule_id = rule_id, .major = major });
    }
    if (outers.items.len == 0) return;

    var items = std.ArrayListUnmanaged(Item).empty;
    defer items.deinit(allocator);
    for (plain) |rule_id| {
        const decl = &context.env.rules.items[rule_id];
        const args = try arena.alloc(TemplateExpr, decl.args.len);
        for (args, 0..) |*arg, idx| arg.* = .{ .binder = idx };
        const layers = try arena.alloc(Layer, 1);
        layers[0] = .{ .rule_id = rule_id, .args = args, .major = null, .premises = decl.hyps.len };
        const slots = try arena.alloc(Slot, decl.hyps.len);
        for (slots, 0..) |*slot, idx| slot.* = .{ .layer = 0, .child = idx };
        try items.append(allocator, .{ .decl = decl, .layers = layers, .slots = slots, .origin = rule_id });
    }
    // The combined rules kept so far: one stated twice is kept once.
    var kept = std.ArrayListUnmanaged(*const RuleDecl).empty;
    defer kept.deinit(allocator);

    var at: usize = 0;
    while (at < items.items.len) : (at += 1) {
        const inner = items.items[at];
        for (outers.items) |outer| {
            const made = (try combine(arena, context, inner, outer)) orelse continue;
            const decl = &made.statement;
            const fixes = reading.fixesGoals(decl.concl);
            if (!keeps(reading, decl, fixes)) continue;
            const again = Item{ .decl = decl, .layers = made.layers, .slots = made.slots, .origin = inner.origin };
            const stated = stated: {
                for (context.env.rules.items[0..rule_count]) |*other| {
                    if (try sameStatement(allocator, decl, other)) break :stated true;
                }
                for (kept.items) |other| {
                    if (try sameStatement(allocator, decl, other)) break :stated true;
                }
                break :stated false;
            };
            if (stated) {
                // The steps a rule stated twice is made of still combine.
                if (fixes) try items.append(allocator, again);
                continue;
            }
            if (!fixes) {
                try forward.append(arena, made);
                try kept.append(allocator, decl);
                continue;
            }
            {
                var entry = (try catalog.admitStatement(allocator, context, decl, inner.origin)) orelse continue;
                errdefer entry.deinit(allocator);
                entry.combined = made;
                const gop = try lists.getOrPut(allocator, catalog.headOf(terms, decl.concl));
                if (!gop.found_existing) gop.value_ptr.* = .empty;
                try gop.value_ptr.append(allocator, entry);
            }
            try kept.append(allocator, decl);
            try items.append(allocator, again);
        }
    }
}

/// `outer` applied at its major to `inner`, when `inner`'s conclusion
/// fits the major.
fn combine(arena: std.mem.Allocator, context: *const Context, inner: Item, outer: Outer) !?*const Combined {
    const rule = &context.env.rules.items[outer.rule_id];
    var map: [64]?TemplateExpr = @splat(null);
    if (!matchTemplate(rule.hyps[outer.major], inner.decl.concl, map[0..rule.args.len])) return null;
    var extra: usize = 0;
    for (map[0..rule.args.len]) |bound| {
        if (bound == null) extra += 1;
    }
    // The binders: the inner statement's, then those of the outer rule
    // its major leaves open.
    const total = inner.decl.args.len + extra;
    if (total > 64) return null;
    const args = try arena.alloc(ArgInfo, total);
    const names = try arena.alloc(?[]const u8, total);
    @memcpy(args[0..inner.decl.args.len], inner.decl.args);
    @memcpy(names[0..inner.decl.args.len], inner.decl.arg_names);
    const outer_args = try arena.alloc(TemplateExpr, rule.args.len);
    var next = inner.decl.args.len;
    for (outer_args, map[0..rule.args.len], 0..) |*out, bound, idx| {
        if (bound) |value| {
            out.* = value;
        } else {
            out.* = .{ .binder = next };
            args[next] = rule.args[idx];
            names[next] = rule.arg_names[idx];
            next += 1;
        }
    }
    // The premises: the inner statement's, then the outer rule's other
    // ones.
    const hyps = try arena.alloc(TemplateExpr, inner.decl.hyps.len + rule.hyps.len - 1);
    const slots = try arena.alloc(Slot, hyps.len);
    @memcpy(hyps[0..inner.decl.hyps.len], inner.decl.hyps);
    @memcpy(slots[0..inner.slots.len], inner.slots);
    var to = inner.decl.hyps.len;
    for (rule.hyps, 0..) |hyp, idx| {
        if (idx == outer.major) continue;
        hyps[to] = try substTemplate(arena, context, hyp, outer_args);
        slots[to] = .{ .layer = inner.layers.len, .child = idx };
        to += 1;
    }
    const layers = try arena.alloc(Layer, inner.layers.len + 1);
    @memcpy(layers[0..inner.layers.len], inner.layers);
    layers[inner.layers.len] = .{ .rule_id = outer.rule_id, .args = outer_args, .major = outer.major, .premises = rule.hyps.len };
    const made = try arena.create(Combined);
    made.* = .{
        .statement = .{
            .name = context.env.rules.items[inner.origin].name,
            .args = args,
            .arg_names = names,
            .hyps = hyps,
            .concl = try substTemplate(arena, context, rule.concl, outer_args),
            .kind = rule.kind,
            .is_local = false,
        },
        .layers = layers,
        .slots = slots,
    };
    return made;
}

/// Whether the combined statement `decl` is of use (the module comment),
/// `fixes` saying whether its conclusion states something.
fn keeps(reading: Reading, decl: *const RuleDecl, fixes: bool) bool {
    if (!fixes) {
        // A forward rule: one premise, a fact that states something.
        return decl.hyps.len == 1 and reading.unknowns(decl.hyps[0]) == null;
    }
    const fixed = catalog.rigidBinders(reading.context, decl.concl);
    var held: u64 = 0;
    for (decl.hyps) |hyp| {
        // A premise that states nothing is one the conclusion fixes.
        if (reading.unknowns(hyp)) |open| if (open & ~fixed != 0) return false;
        held |= Rules.templateBinderMask(hyp).mask;
    }
    // No premise holds a statement the conclusion leaves open: a cut.
    const open = held & ~fixed;
    for (decl.args, 0..) |arg, idx| {
        if (open & Reading.bit(idx) == 0 or arg.bound) continue;
        if (reading.isStatement(decl.args, decl.concl, arg.sort_name)) return false;
    }
    return true;
}
