//! Which statements already occur among the sources of a forward
//! saturation run.
//!
//! Forward saturation has no bound on its layers or its facts. What stops it
//! is that a derived fact must, sooner or later, state something that was
//! there to begin with: `forward.zig` keeps a fact whose statement does not
//! occur only while few such facts come in a row (`ForwardOptions.
//! max_new_in_row`). This file answers the question "does it occur".
//!
//! The *parts* are the subexpressions of the pool sources, and of what the
//! pass unfolds of a definition on one of them. A part that mentions a
//! variable some part binds is a *pattern*: it stands for its instances, the
//! pattern with a part (or a variable, or an open meta) for each bound
//! variable. One level only: the values come from the parts, never from a
//! derived fact or from another instance, so that `∀x (p x → p (s x))`
//! gives `p (s c)` for a `c` that was written somewhere and not
//! `p (s (s c))` after it.
//!
//! A statement occurs when its formula does. The formula is the fact itself,
//! or, for a fact whose root is a declared judgement (`@auto judgement`),
//! each argument the judgement states; its other arguments, the context,
//! must occur, as a context does when its members do. A formula occurs when it is a part or
//! an instance of one, or when it is atomic (no argument of a sort of
//! formulas) and its arguments occur: a relation among existing terms is not
//! a new formula, a new connective over existing formulas is. A sort of
//! formulas is one declared `provable`, or the sort of an argument a declared
//! judgement states (`wff` under `term nd (g: ctx) (a: wff): seq`).

const std = @import("std");
const ArenaAllocator = @import("../../arena_allocator.zig").ArenaAllocator;
const types = @import("../../tactic/types.zig");
const ExprModule = @import("../../expr.zig");
const ExprId = ExprModule.ExprId;
const TheoremContext = ExprModule.TheoremContext;
const Context = types.Context;
const AutoRules = @import("./auto_rules.zig").AutoRules;

pub const Occurs = struct {
    context: *const Context,
    theorem: *TheoremContext,
    /// Everything below lives here and is freed at once.
    arena: ArenaAllocator,
    parts: std.AutoHashMapUnmanaged(ExprId, void) = .empty,
    /// The expressions a part has in a bound argument position.
    bound: std.AutoHashMapUnmanaged(ExprId, void) = .empty,
    mentions_bound: std.AutoHashMapUnmanaged(ExprId, bool) = .empty,
    /// The patterns, by head term.
    patterns: std.AutoHashMapUnmanaged(u32, std.ArrayListUnmanaged(ExprId)) = .empty,
    plain_memo: std.AutoHashMapUnmanaged(ExprId, bool) = .empty,
    occurs_memo: std.AutoHashMapUnmanaged(ExprId, bool) = .empty,
    /// The values a pattern's bound variables take in the match under way;
    /// a nested match works above the outer one's entries.
    values: std.ArrayListUnmanaged(Value) = .empty,
    /// The sorts of formulas (`isFormulaSort`), by sort id.
    formula_sorts: std.StaticBitSet(256),
    /// Parts were added since the memos were last valid.
    grew: bool = false,
    /// A part already indexed turned out to be a bound variable: the
    /// patterns must be found again.
    stale: bool = false,

    const Value = struct { variable: ExprId, value: ExprId };
    pub const Error = error{OutOfMemory};

    pub fn init(context: *const Context, theorem: *TheoremContext) Occurs {
        var self = Occurs{
            .context = context,
            .theorem = theorem,
            .arena = ArenaAllocator.init(context.allocator),
            .formula_sorts = context.env.provable_sorts,
        };
        const terms = context.env.terms.items;
        var judgements = AutoRules.of(context.provider_states).judgements.iterator();
        while (judgements.next()) |entry| {
            if (entry.key_ptr.* >= terms.len) continue;
            for (terms[entry.key_ptr.*].args, 0..) |arg, idx| {
                if (idx >= 64 or (entry.value_ptr.* >> @intCast(idx)) & 1 == 0) continue;
                if (context.env.sort_names.get(arg.sort_name)) |sort_id| self.formula_sorts.set(sort_id);
            }
        }
        return self;
    }

    /// Whether `name` is a sort of formulas: one declared `provable`, or
    /// the sort of an argument some judgement states.
    fn isFormulaSort(self: *const Occurs, name: []const u8) bool {
        const sort_id = self.context.env.sort_names.get(name) orelse return false;
        return self.formula_sorts.isSet(sort_id);
    }

    pub fn deinit(self: *Occurs) void {
        self.arena.deinit();
        self.* = undefined;
    }

    /// A copy that grows apart from this one.
    pub fn clone(self: *const Occurs) Error!Occurs {
        var copy = Occurs{
            .context = self.context,
            .theorem = self.theorem,
            .arena = ArenaAllocator.init(self.context.allocator),
            .formula_sorts = self.formula_sorts,
            .grew = true,
            .stale = self.stale,
        };
        errdefer copy.arena.deinit();
        const allocator = copy.arena.allocator();
        copy.parts = try self.parts.clone(allocator);
        copy.bound = try self.bound.clone(allocator);
        copy.mentions_bound = try self.mentions_bound.clone(allocator);
        var lists = self.patterns.iterator();
        while (lists.next()) |entry| {
            try copy.patterns.put(allocator, entry.key_ptr.*, try entry.value_ptr.clone(allocator));
        }
        return copy;
    }

    /// Take `expr` and its subexpressions as parts.
    pub fn add(self: *Occurs, expr: ExprId) Error!void {
        const allocator = self.arena.allocator();
        const gop = try self.parts.getOrPut(allocator, expr);
        if (gop.found_existing) return;
        self.grew = true;
        const app = switch (self.theorem.interner.node(expr).*) {
            .app => |app| app,
            else => return,
        };
        const term = &self.context.env.terms.items[app.term_id];
        for (app.args, 0..) |arg, idx| {
            if (idx < term.args.len and term.args[idx].bound) {
                const bound_gop = try self.bound.getOrPut(allocator, arg);
                if (!bound_gop.found_existing and self.parts.contains(arg)) self.stale = true;
            }
            try self.add(arg);
        }
        if (!self.stale and try self.mentionsBound(expr)) try self.addPattern(app.term_id, expr);
    }

    pub fn isPart(self: *const Occurs, expr: ExprId) bool {
        return self.parts.contains(expr);
    }

    /// The pattern `expr` is an instance of, if it is one.
    pub fn patternOf(self: *Occurs, expr: ExprId) Error!?ExprId {
        try self.settle();
        return self.matchingPattern(expr, .part);
    }

    /// Whether a fact's statement occurs (see the file comment).
    pub fn statement(self: *Occurs, fact: ExprId) Error!bool {
        try self.settle();
        const app = switch (self.theorem.interner.node(fact).*) {
            .app => |app| app,
            else => return true,
        };
        const stated = AutoRules.of(self.context.provider_states).statementArgs(app.term_id) orelse
            return self.formula(fact);
        for (app.args, 0..) |arg, idx| {
            const ok = if (idx < 64 and (stated >> @intCast(idx)) & 1 != 0)
                try self.formula(arg)
            else
                try self.occurs(arg);
            if (!ok) return false;
        }
        return true;
    }

    fn formula(self: *Occurs, expr: ExprId) Error!bool {
        if (try self.occurs(expr)) return true;
        // Not an atom or a part, so an application.
        const app = self.theorem.interner.node(expr).app;
        const term = &self.context.env.terms.items[app.term_id];
        for (term.args) |info| {
            if (self.isFormulaSort(info.sort_name)) return false;
        }
        for (app.args) |arg| if (!try self.occurs(arg)) return false;
        return true;
    }

    /// A part, an instance of a pattern, or a context whose members occur.
    fn occurs(self: *Occurs, expr: ExprId) Error!bool {
        if (try self.plain(expr)) return true;
        if (self.occurs_memo.get(expr)) |known| return known;
        const app = self.theorem.interner.node(expr).app;
        var ok = false;
        if (self.context.registry.hasStructuralCombiner(app.term_id)) {
            ok = true;
            for (app.args) |arg| {
                if (!try self.occurs(arg)) {
                    ok = false;
                    break;
                }
            }
        }
        if (!ok) ok = (try self.matchingPattern(expr, .part)) != null;
        try self.occurs_memo.put(self.arena.allocator(), expr, ok);
        return ok;
    }

    /// What a pattern's bound variable may stand for: a part, a variable or
    /// meta, or a pattern written over again with other names for its bound
    /// variables.
    fn plain(self: *Occurs, expr: ExprId) Error!bool {
        if (self.parts.contains(expr)) return true;
        switch (self.theorem.interner.node(expr).*) {
            .variable, .placeholder => return true,
            .app => {},
        }
        if (self.plain_memo.get(expr)) |known| return known;
        const ok = (try self.matchingPattern(expr, .name)) != null;
        try self.plain_memo.put(self.arena.allocator(), expr, ok);
        return ok;
    }

    /// Another name for a bound variable: a meta, a variable some part
    /// binds, or one minted since. A variable the theorem states things
    /// about is a term like any other, and not this.
    fn isName(self: *const Occurs, expr: ExprId) bool {
        return switch (self.theorem.interner.node(expr).*) {
            .app => false,
            .placeholder => true,
            .variable => |variable| variable == .dummy_var or self.bound.contains(expr),
        };
    }

    /// What a pattern's bound variables may stand for in a match.
    const Allowed = enum { name, part };

    fn matchingPattern(self: *Occurs, expr: ExprId, allowed: Allowed) Error!?ExprId {
        const app = switch (self.theorem.interner.node(expr).*) {
            .app => |app| app,
            else => return null,
        };
        const list = self.patterns.get(app.term_id) orelse return null;
        const base = self.values.items.len;
        defer self.values.shrinkRetainingCapacity(base);
        for (list.items) |pattern| {
            self.values.shrinkRetainingCapacity(base);
            if (try self.matches(pattern, expr, base, allowed)) return pattern;
        }
        return null;
    }

    fn matches(self: *Occurs, pattern: ExprId, expr: ExprId, base: usize, allowed: Allowed) Error!bool {
        if (!try self.mentionsBound(pattern)) return pattern == expr;
        if (self.bound.contains(pattern)) {
            for (self.values.items[base..]) |entry| {
                if (entry.variable == pattern) return entry.value == expr;
            }
            const ok = switch (allowed) {
                .name => self.isName(expr),
                .part => try self.plain(expr),
            };
            if (!ok) return false;
            try self.values.append(self.arena.allocator(), .{ .variable = pattern, .value = expr });
            return true;
        }
        const pattern_app = switch (self.theorem.interner.node(pattern).*) {
            .app => |app| app,
            else => return false,
        };
        const expr_app = switch (self.theorem.interner.node(expr).*) {
            .app => |app| app,
            else => return false,
        };
        if (pattern_app.term_id != expr_app.term_id) return false;
        if (pattern_app.args.len != expr_app.args.len) return false;
        for (pattern_app.args, expr_app.args) |pattern_arg, expr_arg| {
            if (!try self.matches(pattern_arg, expr_arg, base, allowed)) return false;
        }
        return true;
    }

    fn mentionsBound(self: *Occurs, expr: ExprId) Error!bool {
        if (self.bound.contains(expr)) return true;
        if (self.mentions_bound.get(expr)) |known| return known;
        var mentions = false;
        switch (self.theorem.interner.node(expr).*) {
            .app => |app| for (app.args) |arg| {
                if (try self.mentionsBound(arg)) {
                    mentions = true;
                    break;
                }
            },
            .variable, .placeholder => {},
        }
        try self.mentions_bound.put(self.arena.allocator(), expr, mentions);
        return mentions;
    }

    fn addPattern(self: *Occurs, term_id: u32, expr: ExprId) Error!void {
        const gop = try self.patterns.getOrPut(self.arena.allocator(), term_id);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        try gop.value_ptr.append(self.arena.allocator(), expr);
    }

    /// Bring the patterns and the memos up to date with the parts.
    fn settle(self: *Occurs) Error!void {
        if (self.stale) {
            self.stale = false;
            self.mentions_bound.clearRetainingCapacity();
            var lists = self.patterns.valueIterator();
            while (lists.next()) |list| list.clearRetainingCapacity();
            var parts = self.parts.keyIterator();
            while (parts.next()) |key| {
                const app = switch (self.theorem.interner.node(key.*).*) {
                    .app => |app| app,
                    else => continue,
                };
                if (try self.mentionsBound(key.*)) try self.addPattern(app.term_id, key.*);
            }
        }
        if (self.grew) {
            self.grew = false;
            self.plain_memo.clearRetainingCapacity();
            self.occurs_memo.clearRetainingCapacity();
        }
    }
};
