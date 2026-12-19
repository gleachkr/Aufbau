//! Explanation lowering for conversion?: turns an egraph explanation chain
//! into proof lines, as a `tactic.Fragment` (split out of conversion.zig;
//! the one construction site is conversion.zig's run()).
//!
//! The chain is lowered step by step on its own terms, but a line states
//! its sides as the checker's normalizer leaves them, and a step that
//! normalizer would redo by itself writes no line: a beta step's line
//! states the substituted term, and no substitution step has a line of its
//! own. A definition step writes no line either: the checker reads a term
//! through its definition on whichever line spans the two forms. Every
//! line is checked as it is written (see `emitLine`).

const std = @import("std");
const egraph = @import("./egraph.zig");
const types = @import("../../tactic/types.zig");
const Refs = @import("../../tactic/refs.zig");
const ProofScript = @import("../../proof_script.zig");
const Ref = ProofScript.Ref;
const tactic = @import("../../tactic/api.zig");
const Fragment = tactic.Fragment;
const expr_mod = @import("../../expr.zig");
const ExprId = expr_mod.ExprId;
const TheoremContext = expr_mod.TheoremContext;
const rewrite_registry = @import("../../rewrite_registry.zig");
const ResolvedRelation = rewrite_registry.ResolvedRelation;
const conversion_rules = @import("./rules.zig");
const ConversionRules = conversion_rules.ConversionRules;
const ConversionRule = conversion_rules.ConversionRule;
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
const Context = types.Context;
const no_span: ProofScript.Span = .{ .start = 0, .end = 0 };

const conversion = @import("./driver.zig");
const AcCert = conversion.AcCert;
const AcCertMap = conversion.AcCertMap;
const varIdForLeaf = conversion.varIdForLeaf;
const flattenAcExpr = conversion.flattenAcExpr;
const Normalizer = @import("../../normalizer.zig").Normalizer;
const Canonicalizer = @import("../../normalizer.zig").Canonicalizer;
const CheckedIr = @import("../../checked_ir.zig");
const CheckedLine = CheckedIr.CheckedLine;
const CompilerDiag = @import("../../diag.zig");
const Matching = @import("../../compiler/check/matching.zig");
const AcuiBag = @import("../../acui_bag.zig");
const BindingValidation = @import("../../binding_validation.zig");

/// A reference as it is written in a proof line: `#name`/`#index` for a
/// hypothesis, the label for an earlier line. Depends on nothing but the
/// allocator, so the driver can render one without a lowering attempt.
pub fn renderRefText(
    work: std.mem.Allocator,
    ref: ProofScript.Ref,
) ![]const u8 {
    return switch (ref) {
        .hyp => |hyp| if (hyp.name) |name|
            try std.fmt.allocPrint(work, "#{s}", .{name})
        else
            try std.fmt.allocPrint(work, "#{d}", .{hyp.index}),
        .line => |line| line.label,
        .application => error.UnexpectedInlineRef,
    };
}

/// Lowers one explanation into proof lines. Every emitted line asserts its
/// full conclusion, so unification replay solves all rule binders — no
/// explicit bindings are needed on any line.
/// A congruence step through `head` that its `@congr` rule `rule_id`
/// cannot justify: the rule's regular binder `arg_idx` may not mention
/// its bound binder `bound_idx` (rule binder indices), yet the step needs
/// it to.
pub const BlockedCongr = struct {
    /// Null when `rule_id` is the `@conversion` rule of the step itself.
    head: ?u32,
    rule_id: u32,
    arg_idx: usize,
    bound_idx: usize,
};

/// A proven formula a call may use.
pub const Fact = struct {
    /// What it states, inside the call's frame; null for a reference
    /// that does not resolve.
    expr: ?ExprId,
    source: Source,

    pub const Source = union(enum) {
        /// A line or hypothesis stating it at these parameters of the
        /// call's frame (none over bare relations).
        ref: struct { ref: Ref, params: []const ExprId = &.{} },
        /// The member `member` of the context at parameter `param`, by
        /// the `@conversion hypothesis` rule `rule_id`.
        hypothesis: struct {
            rule_id: u32,
            param: usize,
            combiner: u32,
            member: ExprId,
        },
    };
};

/// How a statement at one value of a frame parameter serves one at
/// another: not at all, as it stands (the two values are one context
/// under the laws of its `@acui` combiner), or through the
/// `@conversion weaken` rule named, when its context holds only some of
/// the other's members.
pub const Fit = union(enum) { no, same, smaller: u32 };

pub fn paramFit(
    work: std.mem.Allocator,
    context: *const Context,
    theorem: *const TheoremContext,
    frame: u32,
    param: usize,
    have: ExprId,
    want: ExprId,
) !Fit {
    if (have == want) return .same;
    // Neither need be headed by the combiner: the empty context against
    // a variable. The weaken rule names the combiner then.
    const combiner = contextCombiner(context, theorem, have) orelse
        contextCombiner(context, theorem, want) orelse blk: {
        const rule = (try factRule(work, context, frame, .weaken, param)) orelse return .no;
        break :blk AcuiBag.Combiner.provable(
            context.registry,
            context.env,
            rule.combiner,
        ) orelse return .no;
    };
    const had = try contextMembers(work, theorem, combiner, have);
    const wanted = try contextMembers(work, theorem, combiner, want);
    if (!combiner.law.isCommutative()) {
        return if (std.mem.eql(ExprId, had, wanted)) .same else .no;
    }
    // Both are sorted: every member had must be wanted, as often.
    var next: usize = 0;
    for (had) |member| {
        while (next < wanted.len and wanted[next] < member) next += 1;
        if (next == wanted.len or wanted[next] != member) return .no;
        next += 1;
    }
    if (had.len == wanted.len) return .same;
    const rule = (try factRule(work, context, frame, .weaken, param)) orelse return .no;
    return .{ .smaller = rule.rule_id };
}

/// The `@acui` combiner heading `expr`, read as a proof can follow it.
fn contextCombiner(
    context: *const Context,
    theorem: *const TheoremContext,
    expr: ExprId,
) ?AcuiBag.Combiner {
    return switch (theorem.interner.node(expr).*) {
        .app => |app| AcuiBag.Combiner.provable(
            context.registry,
            context.env,
            app.term_id,
        ),
        .variable, .placeholder => null,
    };
}

/// The members of a context as its combiner's laws count them: sorted
/// when their order is free, and once each when repeats are.
fn contextMembers(
    work: std.mem.Allocator,
    theorem: *const TheoremContext,
    combiner: AcuiBag.Combiner,
    expr: ExprId,
) ![]ExprId {
    var members: std.ArrayListUnmanaged(ExprId) = .empty;
    try combiner.spine().collect(work, theorem, expr, &members);
    if (combiner.law.isCommutative()) {
        std.mem.sort(ExprId, members.items, {}, std.sort.asc(ExprId));
    }
    if (combiner.law.isIdempotent()) return AcuiBag.mergeRepeats(members.items);
    return members.items;
}

/// The `@conversion hypothesis` or `weaken` rule of a frame parameter.
pub fn factRule(
    work: std.mem.Allocator,
    context: *const Context,
    frame: u32,
    kind: conversion_rules.FactRule.Kind,
    param: usize,
) !?conversion_rules.FactRule {
    const rules = ConversionRules.of(context.provider_states);
    for (try rules.factsIn(work, context.env, context.registry, frame)) |rule| {
        if (rule.kind == kind and rule.param == param) return rule;
    }
    return null;
}

/// A `@congr` rule and where its binders stand.
pub const Congr = struct {
    rule_id: u32,
    /// The rule binder at each parameter of the call's frame.
    params: []const usize,
    /// For each argument of the head, the rule binders of its old and
    /// new value; one binder twice for a bound argument.
    args: []const [2]usize,
    /// The bound arguments of the head the rule keeps a parameter apart
    /// from: beneath the head that parameter may not mention them.
    scoped: []const Scoped = &.{},

    pub const Scoped = struct { param: usize, arg: usize };
};

pub const CongrMap = std.AutoArrayHashMapUnmanaged(u32, Congr);

pub const Lowerer = struct {
    work: std.mem.Allocator,
    context: *const Context,
    theorem: *TheoremContext,
    eg: *egraph.EGraph,
    facts: []const Fact,
    /// The call's frame, and the parameters lines are written at: the
    /// goal's at the root of a chain. Beneath a binder whose congruence
    /// keeps a context apart from its variable they are the goal's less
    /// the context members mentioning that variable (see `paramsAt`), so
    /// the parameters are a function of the position in the term.
    frame: u32 = 0,
    params: []const ExprId = &.{},
    /// The `@congr` rules of the call's frame, by head.
    congr: *const CongrMap,
    ac_certs: *const AcCertMap,
    /// The goal formula as written: the endpoint the chain must reach
    /// (the canonical comb rendering is aligned to it at the final seam).
    goal_expr: ExprId,
    target_line: ProofScript.ProofLine,
    /// Set by `seedLabels`.
    labels: ProofScript.FreshLabels = .{ .base = "" },
    /// Safety valve: re-treeing seams are O(members²) lines each, so a
    /// runaway chain aborts the ref instead of flooding the buffer.
    lines_emitted: usize = 0,
    align_depth: usize = 0,
    /// Set when a null return came from an emission cap rather than a
    /// structural gap — the driver reports the two differently.
    cap_tripped: bool = false,
    /// Set when a null return came from a chain step under a head term
    /// with no registered `@congr` rule: the term id of that head. The
    /// driver names it in the failure report — a rewrite under an
    /// operator with no congruence rule can never be lifted into a
    /// proof line, and the fix (annotate a congruence theorem) is the
    /// theory author's, not the search's.
    missing_congr: ?u32 = null,
    /// Set when a null return came from a congruence step its `@congr`
    /// rule's dependency restrictions forbid (see `emitCongrLine`); the
    /// driver names the rule and binders in the failure report.
    blocked_congr: ?BlockedCongr = null,
    /// Lazily built checker-equivalent normalizer (see `acuiAbsorbs`).
    norm_state: ?*NormState = null,
    /// The normalizer the stated forms come from (see `reduced`).
    reducer: ?*Canonicalizer = null,
    /// The checker's walk at the marker, where every line is checked as
    /// it is written (see `emitLine`).
    trial: *tactic.Trial,
    /// The walk as `seedLabels` found it, and the labels of the lines
    /// put there since (see `release`).
    trial_mark: tactic.Trial.Mark = undefined,
    admitted: std.ArrayListUnmanaged([]const u8) = .empty,
    block_lines: []const ProofScript.ProofLine = &.{},
    /// The line already written for a request (formula, rule,
    /// references); see `emitLine`.
    line_memo: std.StringHashMapUnmanaged(Ref) = .{},
    /// The line that makes a statement: the lines cited to the call (see
    /// `seedKnown`) and each line written here. A statement is written
    /// once.
    known: std.AutoHashMapUnmanaged(ExprId, Ref) = .{},
    known_seeded: bool = false,
    /// The lines written so far, in order, with the rule and references
    /// of each and what it states by label.
    lines: std.ArrayListUnmanaged(tactic.NewLine) = .empty,
    drafts: std.ArrayListUnmanaged(Draft) = .empty,
    stated: std.StringHashMapUnmanaged(ExprId) = .{},

    const Draft = struct { rule_id: u32, refs: []const Ref };

    const NormState = struct {
        /// Proof lines the normalizer emits as it reduces; discarded —
        /// only the resulting expressions gate the grouping.
        lines: std.ArrayListUnmanaged(CheckedLine) = .empty,
        normalizer: Normalizer,
    };

    pub fn seedLabels(
        self: *Lowerer,
        block_lines: []const ProofScript.ProofLine,
    ) !void {
        self.labels = try .init(self.work, self.target_line.label, block_lines);
        self.block_lines = block_lines;
        self.trial_mark = self.trial.mark();
    }

    /// Take this attempt's lines out of the checker's walk again. The
    /// fragment it returned keeps them.
    pub fn release(self: *Lowerer) void {
        self.trial.rewind(self.trial_mark, self.admitted.items);
        self.admitted.clearRetainingCapacity();
    }

    fn ruleName(self: *Lowerer, rule_id: u32) []const u8 {
        return self.context.env.rules.items[rule_id].name;
    }

    fn relationForSort(self: *Lowerer, sort_name: []const u8) ?ResolvedRelation {
        return self.context.registry.resolveRelationAt(
            self.context.env,
            sort_name,
            self.frame,
        );
    }

    /// Relation governing a term (by its head's return sort). Null for a
    /// bare-variable term or an unrelated sort — both end the lowering.
    fn relationForTerm(
        self: *Lowerer,
        term: *const egraph.Term,
    ) ?ResolvedRelation {
        const sort_name = self.sortOfTerm(term) orelse return null;
        return self.relationForSort(sort_name);
    }

    fn sortOfTerm(self: *Lowerer, term: *const egraph.Term) ?[]const u8 {
        switch (self.eg.nodes.items[term.node].node) {
            .app => |app| {
                return self.context.env.terms.items[app.term_id].ret_sort_name;
            },
            .bag => |bag| {
                return self.context.env.terms.items[bag.term_id].ret_sort_name;
            },
            .leaf => |leaf| {
                const var_id = varIdForLeaf(leaf);
                return switch (var_id) {
                    .theorem_var => |idx| blk: {
                        if (idx >= self.theorem.arg_infos.len) break :blk null;
                        break :blk self.theorem.arg_infos[idx].sort_name;
                    },
                    .dummy_var => |idx| blk: {
                        const dummies = self.theorem.theorem_dummies.items;
                        if (idx >= dummies.len) break :blk null;
                        break :blk dummies[idx].sort_name;
                    },
                };
            },
        }
    }

    /// Rebuild a resolved term as an interned expression for rendering.
    fn termToExpr(
        self: *Lowerer,
        term: *const egraph.Term,
    ) error{ OutOfMemory, TooManyTheoremExprs }!?ExprId {
        switch (self.eg.nodes.items[term.node].node) {
            .leaf => |leaf| {
                return try self.theorem.interner.internVar(varIdForLeaf(leaf));
            },
            // A bag term denotes the right-nested comb over its children.
            .bag => |bag| {
                var idx = term.children.len - 1;
                var acc = (try self.termToExpr(
                    term.children[idx].?,
                )) orelse return null;
                while (idx > 0) {
                    idx -= 1;
                    const child = (try self.termToExpr(
                        term.children[idx].?,
                    )) orelse return null;
                    acc = try self.theorem.interner.internApp(
                        bag.term_id,
                        &.{ child, acc },
                    );
                }
                return acc;
            },
            .app => |app| {
                const args = try self.work.alloc(ExprId, app.children.len);
                for (app.children, term.children, 0..) |child, sub, idx| {
                    switch (child) {
                        .bound => |leaf| {
                            args[idx] = try self.theorem.interner.internVar(
                                varIdForLeaf(leaf),
                            );
                        },
                        .class => {
                            args[idx] = (try self.termToExpr(
                                sub.?,
                            )) orelse return null;
                        },
                    }
                }
                return try self.theorem.interner.internApp(app.term_id, args);
            },
        }
    }

    fn relExpr(
        self: *Lowerer,
        relation: ResolvedRelation,
        lhs: *const egraph.Term,
        rhs: *const egraph.Term,
    ) !?ExprId {
        const lhs_expr = (try self.termToExpr(lhs)) orelse return null;
        const rhs_expr = (try self.termToExpr(rhs)) orelse return null;
        return try self.relIds(relation, lhs_expr, rhs_expr);
    }

    fn relIds(
        self: *Lowerer,
        relation: ResolvedRelation,
        lhs: ExprId,
        rhs: ExprId,
    ) !ExprId {
        return try self.inFrame(try self.theorem.interner.internApp(
            relation.rel_term_id,
            &.{ lhs, rhs },
        ));
    }

    /// `body` as a line states it: inside the call's frame at the
    /// current parameters.
    fn inFrame(self: *Lowerer, body: ExprId) !ExprId {
        if (self.frame == 0) return body;
        return try self.context.registry.frame(self.frame).build(
            self.work,
            self.theorem,
            self.params,
            body,
        );
    }

    /// The reference citing fact `idx` at the current parameters, after
    /// writing the line that proves it there when no line states it so.
    /// Null when it does not hold there: a line resting on a context
    /// member the current parameters lack, or a hypothesis that is not
    /// one of their members.
    fn factRef(self: *Lowerer, idx: u32) !?Ref {
        const fact = self.facts[idx];
        switch (fact.source) {
            .ref => |stated| {
                if (self.frame == 0) return stated.ref;
                return try self.widen(
                    stated.ref,
                    fact.expr orelse return null,
                    stated.params,
                );
            },
            .hypothesis => |hyp| {
                const combiner = AcuiBag.Combiner.of(
                    self.context.registry,
                    self.context.env,
                    hyp.combiner,
                ) orelse return null;
                var members: std.ArrayListUnmanaged(ExprId) = .empty;
                try combiner.spine().collect(
                    self.work,
                    self.theorem,
                    self.params[hyp.param],
                    &members,
                );
                if (std.mem.indexOfScalar(ExprId, members.items, hyp.member) == null) {
                    return null;
                }
                return try self.emitLine(
                    try self.inFrame(fact.expr.?),
                    hyp.rule_id,
                    &.{},
                );
            },
        }
    }

    /// `label` proves `body` at the parameters `from`; the reference
    /// proving it at the current ones, through one `@conversion weaken`
    /// line per context that grows. Null when `from` holds a member the
    /// current parameters lack.
    fn widen(
        self: *Lowerer,
        label: Ref,
        body: ExprId,
        from: []const ExprId,
    ) !?Ref {
        if (from.ptr == self.params.ptr) return label;
        const stated = self.context.registry.frame(self.frame);
        const at = try self.work.dupe(ExprId, from);
        var out = label;
        for (at, self.params, 0..) |*have, want, param| {
            const fit = try paramFit(
                self.work,
                self.context,
                self.theorem,
                self.frame,
                param,
                have.*,
                want,
            );
            have.* = want;
            switch (fit) {
                .no => return null,
                .same => {},
                .smaller => |rule_id| out = (try self.emitLine(
                    try stated.build(self.work, self.theorem, at, body),
                    rule_id,
                    &.{out},
                )) orelse return null,
            }
        }
        return out;
    }

    /// The dependencies of `expr`; null when it cannot be classified.
    fn depsOf(self: *Lowerer, expr: ExprId) ?u55 {
        const info = BindingValidation.exprInfo(
            self.context.env,
            self.theorem,
            expr,
        ) catch return null;
        return info.deps;
    }

    /// `context`, the value of parameter `param`, less its members that
    /// mention `variable`. Null when they cannot be left out: no
    /// `@conversion weaken` rule splits the parameter, or nothing would
    /// remain and the context has no unit.
    fn contextLess(
        self: *Lowerer,
        param: usize,
        context: ExprId,
        variable: ExprId,
    ) !?ExprId {
        const mask = (self.depsOf(variable)) orelse return null;
        const deps = (self.depsOf(context)) orelse return null;
        if (deps & mask == 0) return context;
        const rule = (try factRule(self.work, self.context, self.frame, .weaken, param)) orelse
            return null;
        const combiner = AcuiBag.Combiner.provable(
            self.context.registry,
            self.context.env,
            rule.combiner,
        ) orelse return null;
        var members: std.ArrayListUnmanaged(ExprId) = .empty;
        try combiner.spine().collect(self.work, self.theorem, context, &members);
        var kept: std.ArrayListUnmanaged(ExprId) = .empty;
        for (members.items) |member| {
            const member_deps = (self.depsOf(member)) orelse return null;
            if (member_deps & mask == 0) try kept.append(self.work, member);
        }
        return try combiner.build(self.theorem, kept.items);
    }

    /// The current parameters less the context members that mention a
    /// variable a congruence keeps them apart from: `variables[k]` is the
    /// one at the head's argument `scoped[k].arg`. A member that cannot
    /// be left out stays, and the congruence line is then refused (see
    /// `emitCongrLine`).
    fn paramsLess(
        self: *Lowerer,
        scoped: []const Congr.Scoped,
        variables: []const ExprId,
    ) ![]const ExprId {
        var out: ?[]ExprId = null;
        for (scoped, variables) |entry, variable| {
            const current = if (out) |params|
                params[entry.param]
            else
                self.params[entry.param];
            const kept = (try self.contextLess(
                entry.param,
                current,
                variable,
            )) orelse continue;
            if (kept == current) continue;
            if (out == null) out = try self.work.dupe(ExprId, self.params);
            out.?[entry.param] = kept;
        }
        return if (out) |params| params else self.params;
    }

    /// The parameters lines beneath the application of `head` to `args`
    /// are written at; the current slice itself when nothing is left out.
    fn paramsUnder(
        self: *Lowerer,
        head: u32,
        args: []const ExprId,
    ) ![]const ExprId {
        if (self.frame == 0) return self.params;
        const layout = self.congr.get(head) orelse return self.params;
        if (layout.scoped.len == 0) return self.params;
        const variables = try self.work.alloc(ExprId, layout.scoped.len);
        for (layout.scoped, variables) |entry, *out| out.* = args[entry.arg];
        return try self.paramsLess(layout.scoped, variables);
    }

    /// `paramsUnder` for a resolved term.
    fn paramsUnderTerm(
        self: *Lowerer,
        term: *const egraph.Term,
    ) ![]const ExprId {
        if (self.frame == 0) return self.params;
        const app = switch (self.eg.nodes.items[term.node].node) {
            .app => |app| app,
            .leaf, .bag => return self.params,
        };
        const layout = self.congr.get(app.term_id) orelse return self.params;
        if (layout.scoped.len == 0) return self.params;
        const variables = try self.work.alloc(ExprId, layout.scoped.len);
        for (layout.scoped, variables) |entry, *out| {
            out.* = switch (app.children[entry.arg]) {
                .bound => |leaf| try self.theorem.interner.internVar(
                    varIdForLeaf(leaf),
                ),
                .class => return self.params,
            };
        }
        return try self.paramsLess(layout.scoped, variables);
    }

    /// The parameters the line citing `rule_id` at `bindings` is written
    /// at: the current ones less the context members mentioning a
    /// variable the rule binds where its parameter may not depend on it
    /// (see `ConversionRule.scoped`). Null, with the refusal noted, when
    /// such a member cannot be left out.
    fn paramsForRule(
        self: *Lowerer,
        rule_id: u32,
        bindings: []const ?egraph.BindingValue,
    ) !?[]const ExprId {
        if (self.frame == 0) return self.params;
        const conv = self.conversionRuleById(rule_id) orelse return self.params;
        if (conv.scoped.len == 0) return self.params;
        var scoped: std.ArrayListUnmanaged(Congr.Scoped) = .empty;
        var variables: std.ArrayListUnmanaged(ExprId) = .empty;
        var contexts: std.ArrayListUnmanaged(u32) = .empty;
        for (conv.scoped) |entry| {
            if (entry.bound >= bindings.len) continue;
            const leaf = switch (bindings[entry.bound] orelse continue) {
                .bound => |leaf| leaf,
                .term => continue,
            };
            try scoped.append(self.work, .{
                .param = entry.param,
                .arg = entry.bound,
            });
            try variables.append(
                self.work,
                try self.theorem.interner.internVar(varIdForLeaf(leaf)),
            );
            try contexts.append(self.work, entry.context);
        }
        const params = try self.paramsLess(scoped.items, variables.items);
        for (scoped.items, variables.items, contexts.items) |entry, variable, context| {
            const mask = self.depsOf(variable) orelse return null;
            const deps = self.depsOf(params[entry.param]) orelse return null;
            if (deps & mask == 0) continue;
            if (self.blocked_congr == null) self.blocked_congr = .{
                .head = null,
                .rule_id = rule_id,
                .arg_idx = context,
                .bound_idx = entry.arg,
            };
            return null;
        }
        return params;
    }

    /// The parameters at `path` below `root`, where `base` are those at
    /// the root: narrowed once per node passed (see `paramsUnder`).
    fn paramsAt(
        self: *Lowerer,
        base: []const ExprId,
        root: *const egraph.Term,
        path: []const u32,
    ) !?[]const ExprId {
        if (self.frame == 0) return base;
        const saved = self.params;
        defer self.params = saved;
        self.params = base;
        var term = root;
        for (path) |idx| {
            self.params = try self.paramsUnderTerm(term);
            if (idx >= term.children.len) return null;
            term = term.children[idx] orelse return null;
        }
        return self.params;
    }

    /// Lift `child`, proving the rewrite at `position` between the roots
    /// `before` and `after`, up to depth `target`: one congruence per
    /// level, innermost first (see `liftThrough`). `base` are the
    /// parameters at the root; on return the current ones are those at
    /// `target`.
    fn liftTo(
        self: *Lowerer,
        base: []const ExprId,
        child: Ref,
        before: *const egraph.Term,
        after: *const egraph.Term,
        position: []const u32,
        target: usize,
    ) !?Ref {
        var label = child;
        var depth = position.len;
        self.params = (try self.paramsAt(base, before, position)) orelse
            return null;
        while (depth > target) {
            depth -= 1;
            label = (try self.liftThrough(
                base,
                before,
                after,
                position[0..depth],
                &.{.{ .idx = position[depth], .label = label }},
            )) orelse return null;
        }
        return label;
    }

    /// An argument of a node and the reference proving how it moved.
    const Moved = struct { idx: u32, label: Ref };

    /// One congruence through the node at `prefix`, between the roots
    /// `before` and `after`, citing every argument in `moved`. The line
    /// is written at the parameters beneath the node, and a result whose
    /// context is smaller than the node's own is widened to it. `base`
    /// are the parameters at the root; on return the current ones are
    /// the node's.
    fn liftThrough(
        self: *Lowerer,
        base: []const ExprId,
        before: *const egraph.Term,
        after: *const egraph.Term,
        prefix: []const u32,
        moved: []const Moved,
    ) !?Ref {
        const before_parent = termAt(before, prefix) orelse return null;
        const after_parent = termAt(after, prefix) orelse return null;
        const outer = (try self.paramsAt(base, before, prefix)) orelse
            return null;
        self.params = outer;
        const inner = try self.paramsUnderTerm(before_parent);
        self.params = inner;
        const label = (try self.emitParentCongruence(
            before_parent,
            after_parent,
            moved,
        )) orelse return null;
        self.params = outer;
        if (outer.ptr == inner.ptr) return label;
        const relation = self.relationForTerm(before_parent) orelse
            return null;
        return try self.widen(
            label,
            try self.theorem.interner.internApp(relation.rel_term_id, &.{
                (try self.termToExpr(before_parent)) orelse return null,
                (try self.termToExpr(after_parent)) orelse return null,
            }),
            inner,
        );
    }

    fn sortOfExpr(self: *Lowerer, expr: ExprId) ?[]const u8 {
        switch (self.theorem.interner.node(expr).*) {
            .app => |app| {
                if (app.term_id >= self.context.env.terms.items.len) {
                    return null;
                }
                return self.context.env.terms.items[app.term_id].ret_sort_name;
            },
            .variable => |var_id| return switch (var_id) {
                .theorem_var => |idx| blk: {
                    if (idx >= self.theorem.arg_infos.len) break :blk null;
                    break :blk self.theorem.arg_infos[idx].sort_name;
                },
                .dummy_var => null,
            },
            .placeholder => return null,
        }
    }

    /// Write a line proving `formula` by `<rule> [refs...]` and return a
    /// reference to it. The line states `formula` as the checker's
    /// normalizer leaves it when it checks so stated; failing that, with
    /// each side reduced beneath its head only (what a congruence yields
    /// from references stated in reduced form: one through a head the
    /// normalizer removes must still show it, for the checker reads the
    /// rule's bound variable off it); failing that, `formula` itself.
    /// A reduced statement is preferred only when the checker's own
    /// conversion reaches it from `formula`: the lines join up through
    /// their reduced statements, and the target line, stated as the user
    /// wrote it, has to follow from them. Where no statement passes so,
    /// a reduced one is written all the same: a theory with no
    /// congruence for a relation's own head (`↔`) cannot convert a
    /// statement of it whole, yet a line citing one reads its sides off
    /// it, and each such line is checked as written (the target line in
    /// `finish`). Null when none checks. A request made before (chains
    /// re-cite one rule instance at several positions) returns the
    /// earlier line: a proof line is a fact any later line may
    /// reference.
    fn emitLine(
        self: *Lowerer,
        formula: ExprId,
        rule_id: u32,
        refs: []const Ref,
    ) !?Ref {
        const key = try self.lineKey('q', formula, rule_id, refs);
        if (self.line_memo.get(key)) |line| return line;
        const forms = [_]ExprId{
            try self.reduced(formula),
            try self.reducedBeneath(formula),
            formula,
        };
        // Each distinct form is written at most once: the reduced forms the
        // checker converts to, then `formula`, then the other reduced forms.
        var unconverted: [forms.len - 1]ExprId = undefined;
        var count: usize = 0;
        const written = for (forms, 0..) |form, at| {
            if (std.mem.indexOfScalar(ExprId, forms[0..at], form) != null) continue;
            if (form != formula and !try self.checkerConverts(formula, form)) {
                unconverted[count] = form;
                count += 1;
                continue;
            }
            if (try self.writeLine(form, rule_id, refs)) |line| break line;
        } else for (unconverted[0..count]) |form| {
            if (try self.writeLine(form, rule_id, refs)) |line| break line;
        } else return null;
        try self.line_memo.put(self.work, key, written);
        return written;
    }

    fn lineKey(
        self: *Lowerer,
        kind: u8,
        formula: ExprId,
        rule_id: u32,
        refs: []const Ref,
    ) ![]const u8 {
        var key = std.ArrayListUnmanaged(u8).empty;
        try key.print(self.work, "{c}{d}:{d}", .{ kind, formula, rule_id });
        for (refs) |ref| switch (ref) {
            // Only `unchanged` writes one, and it cites nothing.
            .application => |app| try key.print(self.work, ":{s}[]", .{app.rule_name}),
            .hyp, .line => try key.print(
                self.work,
                ":{s}",
                .{try renderRefText(self.work, ref)},
            ),
        };
        return key.items;
    }

    /// What the proof states where the call stands: each line cited to
    /// it, by its statement and by its statement in reduced form when
    /// the checker's conversion reaches that from it. The earliest line
    /// stands for a statement several make.
    fn seedKnown(self: *Lowerer) !void {
        if (self.known_seeded) return;
        self.known_seeded = true;
        for (self.facts) |fact| {
            const body = fact.expr orelse continue;
            const stated = switch (fact.source) {
                .ref => |stated| stated,
                .hypothesis => continue,
            };
            const says = if (self.frame == 0)
                body
            else
                try self.context.registry.frame(self.frame).build(
                    self.work,
                    self.theorem,
                    stated.params,
                    body,
                );
            const as_written = try self.known.getOrPut(self.work, says);
            if (!as_written.found_existing) as_written.value_ptr.* = stated.ref;
            const short = try self.reduced(says);
            if (short == says or self.known.contains(short)) continue;
            if (!try self.checkerConverts(says, short)) continue;
            try self.known.put(self.work, short, stated.ref);
        }
    }

    /// The line stating `form` by `<rule> [refs...]`, once the checker
    /// takes it as the next line of the proof. A statement the proof
    /// already makes needs no line: the line that makes it is returned.
    /// One whose two sides are the same term is stated by `refl`.
    fn writeLine(
        self: *Lowerer,
        form: ExprId,
        rule_id: u32,
        refs: []const Ref,
    ) !?Ref {
        for (refs) |ref| {
            if (ref != .line) continue;
            const said = self.stated.get(ref.line.label) orelse continue;
            if (said == form) return ref;
        }
        try self.seedKnown();
        if (self.known.get(form)) |line| return line;
        var rule = rule_id;
        var cited = refs;
        if (try self.reflFor(form)) |refl_id| {
            rule = refl_id;
            cited = &.{};
        }
        self.lines_emitted += 1;
        if (self.lines_emitted > 4096) {
            self.cap_tripped = true;
            return null;
        }
        const label = try self.labels.next(self.work);
        const new: tactic.NewLine = .{
            .label = label,
            .assertion = form,
            .by = try self.application(rule, cited),
        };
        if (!try self.trial.admit(new)) return null;
        try self.admitted.append(self.work, label);
        try self.lines.append(self.work, new);
        try self.drafts.append(self.work, .{
            .rule_id = rule,
            .refs = try self.work.dupe(Ref, cited),
        });
        try self.stated.put(self.work, label, form);
        const line: Ref = .{ .line = .{ .label = label, .span = no_span } };
        try self.known.put(self.work, form, line);
        return line;
    }

    /// `formula` with its two sides as the checker's normalizer leaves
    /// them: pending rewrites done, sums and products in its order.
    /// `formula` itself when it is not a relation's statement.
    fn reduced(self: *Lowerer, formula: ExprId) !ExprId {
        const read = (try self.readStatement(formula)) orelse return formula;
        return try self.statement(
            read,
            try self.reduce(read.sides[0]),
            try self.reduce(read.sides[1]),
        );
    }

    /// `formula` with the arguments of each side as the normalizer
    /// leaves them and the two heads as they stand.
    fn reducedBeneath(self: *Lowerer, formula: ExprId) !ExprId {
        const read = (try self.readStatement(formula)) orelse return formula;
        return try self.statement(
            read,
            try self.reducedArgs(read.sides[0]),
            try self.reducedArgs(read.sides[1]),
        );
    }

    fn reducedArgs(self: *Lowerer, expr: ExprId) !ExprId {
        const app = self.exprApp(expr) orelse return expr;
        const args = try self.work.alloc(ExprId, app.args.len);
        for (app.args, args) |arg, *slot| slot.* = try self.reduce(arg);
        return try self.theorem.interner.internApp(app.term_id, args);
    }

    /// The checker's normal form of `expr`; `expr` itself when the
    /// normalizer gives up.
    fn reduce(self: *Lowerer, expr: ExprId) !ExprId {
        const reducer = self.reducer orelse blk: {
            const made = try self.work.create(Canonicalizer);
            made.* = Canonicalizer.init(
                self.work,
                self.theorem,
                self.context.registry,
                self.context.env,
                {},
            );
            self.reducer = made;
            break :blk made;
        };
        return reducer.canonicalizeWithFreshBudget(expr) catch |err|
            switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => expr,
            };
    }

    /// `read` with other sides.
    fn statement(
        self: *Lowerer,
        read: Statement,
        lhs: ExprId,
        rhs: ExprId,
    ) !ExprId {
        const body = try self.theorem.interner.internApp(
            read.relation,
            &.{ lhs, rhs },
        );
        if (self.frame == 0) return body;
        return try self.context.registry.frame(self.frame).build(
            self.work,
            self.theorem,
            read.params,
            body,
        );
    }

    const Statement = struct {
        relation: u32,
        sides: [2]ExprId,
        /// The frame's parameters, as the statement has them.
        params: []const ExprId,
    };

    /// `form` read as a relation's statement in the call's frame.
    fn readStatement(self: *Lowerer, form: ExprId) !?Statement {
        var body = form;
        var params: []const ExprId = &.{};
        if (self.frame != 0) {
            const frame = self.context.registry.frame(self.frame);
            const found = try self.work.alloc(?ExprId, frame.params);
            body = frame.matchExpr(self.theorem, form, found) orelse
                return null;
            const given = try self.work.alloc(ExprId, found.len);
            for (found, given) |param, *slot| slot.* = param orelse return null;
            params = given;
        }
        const app = self.exprApp(body) orelse return null;
        if (app.args.len != 2) return null;
        const sort_name = self.sortOfExpr(app.args[0]) orelse return null;
        const relation = self.relationForSort(sort_name) orelse return null;
        if (relation.rel_term_id != app.term_id) return null;
        return .{
            .relation = app.term_id,
            .sides = .{ app.args[0], app.args[1] },
            .params = params,
        };
    }

    /// The `refl` rule of the relation `form` states, when its two sides
    /// are the same term.
    fn reflFor(self: *Lowerer, form: ExprId) !?u32 {
        const read = (try self.readStatement(form)) orelse return null;
        if (read.sides[0] != read.sides[1]) return null;
        const sort_name = self.sortOfExpr(read.sides[0]) orelse return null;
        return (self.relationForSort(sort_name) orelse return null).refl_id;
    }

    /// `rule [refs...]`, with no binding.
    fn application(
        self: *Lowerer,
        rule_id: u32,
        refs: []const Ref,
    ) !ProofScript.RuleApplication {
        return .{
            .rule_name = self.ruleName(rule_id),
            .rule_span = no_span,
            .refs = try self.work.dupe(Ref, refs),
            .span = no_span,
        };
    }

    /// Replace the redex at `position` in `term`, verifying it matches
    /// `before` structurally.
    fn replaceAt(
        self: *Lowerer,
        term: *const egraph.Term,
        position: []const u32,
        before: *const egraph.Term,
        after: *const egraph.Term,
    ) error{OutOfMemory}!?*const egraph.Term {
        if (position.len == 0) {
            if (!egraph.termEql(self.eg, term, before)) return null;
            return after;
        }
        const idx = position[0];
        if (idx >= term.children.len) return null;
        const child = term.children[idx] orelse return null;
        const replaced = (try self.replaceAt(
            child,
            position[1..],
            before,
            after,
        )) orelse return null;
        const children = try self.work.dupe(?*const egraph.Term, term.children);
        children[idx] = replaced;
        const rebuilt = try self.work.create(egraph.Term);
        rebuilt.* = .{ .node = term.node, .children = children };
        return rebuilt;
    }

    /// Emit the proof of `rel(current, next)` for one step: the rule
    /// instance, or the pool equation cited directly (through `symm` when
    /// traversed backwards), lifted through one `@congr` application per
    /// enclosing level with `refl` siblings, up to depth `lift_to` (0 =
    /// the chain root). Returns the label proving the relation at that
    /// level.
    fn emitStep(
        self: *Lowerer,
        step: egraph.Step,
        full_before: *const egraph.Term,
        full_after: *const egraph.Term,
        lift_to: usize,
    ) !?Ref {
        const base = self.params;
        defer self.params = base;
        self.params = (try self.paramsAt(base, full_before, step.position)) orelse
            return null;
        if (step.bag != null) {
            return try self.emitBagStep(step, full_before, full_after, lift_to, base);
        }
        const redex_relation = self.relationForTerm(step.before) orelse
            self.relationForTerm(step.after) orelse return null;
        var label: Ref = undefined;
        switch (step.source) {
            // Redex-level rule instance: a fresh line, since the rule
            // proves any instance.
            .rule => |rule_id| {
                // A rewrite the checker replays: one `refl` line states
                // the two forms in traversal order and the checker closes
                // it. No symm — refl is orientation-free here.
                if (self.replayed(rule_id)) {
                    const instance = (try self.relExpr(
                        redex_relation,
                        step.before,
                        step.after,
                    )) orelse return null;
                    if (!try self.checkerReplays(redex_relation, step.before, instance)) {
                        try self.noteUnreplayed(redex_relation);
                        return null;
                    }
                    label = (try self.emitLine(
                        instance,
                        redex_relation.refl_id,
                        &.{},
                    )) orelse return null;
                } else {
                    const at = self.params;
                    const rule_params = (try self.paramsForRule(
                        rule_id,
                        step.bindings,
                    )) orelse return null;
                    self.params = rule_params;
                    const thm_lhs = if (step.needs_symm) step.after else step.before;
                    const thm_rhs = if (step.needs_symm) step.before else step.after;
                    const instance = (try self.relExpr(
                        redex_relation,
                        thm_lhs,
                        thm_rhs,
                    )) orelse return null;
                    const premise_labels = (try self.emitPremises(step)) orelse {
                        return null;
                    };
                    label = (try self.emitLine(
                        instance,
                        rule_id,
                        premise_labels,
                    )) orelse return null;
                    if (step.needs_symm) {
                        const flipped = (try self.relExpr(
                            redex_relation,
                            step.before,
                            step.after,
                        )) orelse return null;
                        label = (try self.emitLine(
                            flipped,
                            redex_relation.symm_id,
                            &.{label},
                        )) orelse return null;
                    }
                    self.params = at;
                    if (rule_params.ptr != at.ptr) {
                        label = (try self.widen(
                            label,
                            try self.theorem.interner.internApp(
                                redex_relation.rel_term_id,
                                &.{
                                    (try self.termToExpr(step.before)) orelse
                                        return null,
                                    (try self.termToExpr(step.after)) orelse
                                        return null,
                                },
                            ),
                            rule_params,
                        )) orelse return null;
                    }
                }
            },
            // The pool entry asserts rel(before, after) — or its flip —
            // in its own written form. Cite it (through symm when
            // traversed backwards); when the chain's canonical renderings
            // differ from the written sides (AC bags), align the seams.
            .pool_equation => |pool_idx| {
                label = (try self.factRef(pool_idx)) orelse return null;
                const written = self.facts[pool_idx].expr orelse return null;
                const wapp = self.exprApp(written) orelse return null;
                if (wapp.args.len != 2) return null;
                var w_before = wapp.args[0];
                var w_after = wapp.args[1];
                if (step.needs_symm) {
                    w_before = wapp.args[1];
                    w_after = wapp.args[0];
                    label = (try self.emitLine(
                        try self.relIds(redex_relation, w_before, w_after),
                        redex_relation.symm_id,
                        &.{label},
                    )) orelse return null;
                }
                const before_expr = (try self.termToExpr(
                    step.before,
                )) orelse return null;
                const after_expr = (try self.termToExpr(
                    step.after,
                )) orelse return null;
                if (before_expr != w_before and
                    !(try self.acuiAbsorbs(
                        redex_relation.sort_name,
                        before_expr,
                        w_before,
                    )))
                {
                    const pre = (try self.alignEmit(
                        before_expr,
                        w_before,
                        redex_relation.sort_name,
                    )) orelse return null;
                    label = (try self.emitLine(
                        try self.relIds(redex_relation, before_expr, w_after),
                        redex_relation.trans_id,
                        &.{ pre, label },
                    )) orelse return null;
                }
                if (w_after != after_expr and
                    !(try self.acuiAbsorbs(
                        redex_relation.sort_name,
                        w_after,
                        after_expr,
                    )))
                {
                    const post = (try self.alignEmit(
                        w_after,
                        after_expr,
                        redex_relation.sort_name,
                    )) orelse return null;
                    label = (try self.emitLine(
                        try self.relIds(
                            redex_relation,
                            before_expr,
                            after_expr,
                        ),
                        redex_relation.trans_id,
                        &.{ label, post },
                    )) orelse return null;
                }
            },
            // A splice re-tree: both endpoints carry the same member
            // multiset, so the whole step is one AC seam alignment.
            .ac_flatten => {
                const before_expr = (try self.termToExpr(
                    step.before,
                )) orelse return null;
                const after_expr = (try self.termToExpr(
                    step.after,
                )) orelse return null;
                label = (try self.alignEmit(
                    before_expr,
                    after_expr,
                    redex_relation.sort_name,
                )) orelse return null;
            },
            // The line relating the images of the two sides is the line
            // relating the sides: their relation is defined as that
            // statement, and the checker reads one for the other.
            .image => {
                const images = step.premises[0];
                label = (try self.emitEquation(
                    images,
                    (try self.termToExpr(images.from)) orelse return null,
                    (try self.termToExpr(images.to)) orelse return null,
                )) orelse return null;
                if (step.needs_symm) {
                    const relation = self.relationForTerm(images.from) orelse
                        return null;
                    label = (try self.emitLine(
                        try self.relIds(
                            relation,
                            (try self.termToExpr(images.to)) orelse return null,
                            (try self.termToExpr(images.from)) orelse return null,
                        ),
                        relation.symm_id,
                        &.{label},
                    )) orelse return null;
                }
            },
        }

        return try self.liftTo(
            base,
            label,
            full_before,
            full_after,
            step.position,
            lift_to,
        );
    }

    /// Lines proving a conditional-rule step's premises, one label per
    /// hypothesis in rule order, for the rule line's reference list. A
    /// fact premise is the pool entry carried across its e-class: the
    /// sub-chain proves `rel(written entry, premise instance)` (the same
    /// chain-and-lift emission as the main proof), then the sort's
    /// transport turns the entry into the instance; an identical instance
    /// cites the entry outright. An equational premise is its sub-chain
    /// alone (`refl` when the sides already coincide). Each states the
    /// premise in the rule's own tree shape, which the e-graph's
    /// rendering of an AC sum does not keep (`(q + p·r) + r` renders
    /// `q + (r + p·r)`); the chain aligns the seams. Null aborts the
    /// step (a cap or an unliftable sub-step).
    fn emitPremises(
        self: *Lowerer,
        step: egraph.Step,
    ) EmitError!?[]const Ref {
        if (step.premises.len == 0) return &.{};
        const rule = self.conversionRuleById(step.source.rule) orelse return null;
        const labels = try self.work.alloc(Ref, step.premises.len);
        for (step.premises, rule.premises, 0..) |premise, template, idx| {
            const to_expr = (try self.instantiateTemplate(
                template,
                step.bindings,
            )) orelse return null;
            switch (premise.kind) {
                .fact => {
                    const ref_label = (try self.factRef(premise.pool_index)) orelse
                        return null;
                    const written = self.facts[premise.pool_index].expr orelse
                        return null;
                    const relation = self.relationForSort(
                        self.sortOfExpr(to_expr) orelse return null,
                    ) orelse return null;
                    const chain = switch (try self.emitChain(
                        relation,
                        premise.from,
                        written,
                        to_expr,
                        premise.steps,
                    )) {
                        .label => |label| label,
                        .empty => {
                            labels[idx] = ref_label;
                            continue;
                        },
                        .failed => return null,
                    };
                    const transport_id = relation.transport_id orelse {
                        return null;
                    };
                    labels[idx] = (try self.emitLine(
                        try self.inFrame(to_expr),
                        transport_id,
                        &.{ chain, ref_label },
                    )) orelse return null;
                },
                .equation => {
                    const sides = self.exprApp(to_expr) orelse return null;
                    labels[idx] = (try self.emitEquation(
                        premise,
                        sides.args[0],
                        sides.args[1],
                    )) orelse return null;
                },
            }
        }
        return labels;
    }

    /// The line proving an equational premise `rel(from_expr, to_expr)`,
    /// renderings of its `from` and `to`: its sub-chain, or `refl` when
    /// the sides already coincide.
    fn emitEquation(
        self: *Lowerer,
        premise: egraph.Step.PremiseProof,
        from_expr: ExprId,
        to_expr: ExprId,
    ) EmitError!?Ref {
        const relation = self.relationForTerm(premise.from) orelse return null;
        return switch (try self.emitChain(
            relation,
            premise.from,
            from_expr,
            to_expr,
            premise.steps,
        )) {
            .label => |label| label,
            .empty => try self.emitLine(
                try self.relIds(relation, from_expr, from_expr),
                relation.refl_id,
                &.{},
            ),
            .failed => null,
        };
    }

    /// What a congruence line cites for an argument that stays as it is:
    /// `refl` of the argument's relation, applied in place. The checker
    /// reads its statement off the congruence line, so it takes no line
    /// of its own.
    fn unchanged(self: *Lowerer, relation: ResolvedRelation) !Ref {
        return .{ .application = try self.application(relation.refl_id, &.{}) };
    }

    /// One `@congr` application: `rel(f(..a..), f(..b..))` from the proof
    /// of each argument in `moved` and `refl` in place for every other
    /// regular arg.
    fn emitCongruence(
        self: *Lowerer,
        before_parent: *const egraph.Term,
        after_parent: *const egraph.Term,
        moved: []const Moved,
    ) !?Ref {
        const app = switch (self.eg.nodes.items[before_parent.node].node) {
            .app => |app| app,
            .leaf => return null,
            .bag => return null,
        };
        if (moved.len == 1 and self.liftsAsStated(app.term_id)) return moved[0].label;
        const congr_rule = self.congrRule(app.term_id) orelse return null;
        const decl = &self.context.env.terms.items[app.term_id];

        var ref_labels: std.ArrayListUnmanaged(Ref) = .empty;
        args: for (decl.args, 0..) |arg_info, idx| {
            if (arg_info.bound) continue;
            for (moved) |entry| {
                if (entry.idx != idx) continue;
                try ref_labels.append(self.work, entry.label);
                continue :args;
            }
            const relation = self.relationForSort(arg_info.sort_name) orelse
                return null;
            try ref_labels.append(self.work, try self.unchanged(relation));
        }

        return try self.emitCongrLine(
            app.term_id,
            congr_rule,
            (try self.termToExpr(before_parent)) orelse return null,
            (try self.termToExpr(after_parent)) orelse return null,
            ref_labels.items,
        );
    }

    /// Emit the `@congr` line `rel(from, to)` over two applications of
    /// `head` by its rule `congr_rule` (see `congrRule`), citing one proof
    /// per regular argument. Every congruence line the lowerer writes
    /// goes through here. Null when the instance breaks the rule's
    /// dependencies: a regular argument mentions a bound one the rule's
    /// binders keep apart (`[x := a] e` with `a` mentioning `x`, under an
    /// `sb_congr` whose `a1 a2` omit `x`). The reference then misses
    /// cleanly instead of writing a line the checker rejects.
    fn emitCongrLine(
        self: *Lowerer,
        head: u32,
        congr_rule: u32,
        from: ExprId,
        to: ExprId,
        ref_labels: []const Ref,
    ) AlignErr!?Ref {
        const decl = &self.context.env.terms.items[head];
        const from_args = (self.exprApp(from) orelse return null).args;
        const to_args = (self.exprApp(to) orelse return null).args;
        if (from_args.len != decl.args.len or to_args.len != decl.args.len) {
            return null;
        }
        const layout = self.congr.get(head) orelse return null;
        const bindings = try self.work.alloc(
            ExprId,
            self.context.env.rules.items[congr_rule].args.len,
        );
        for (layout.params, self.params) |binder, value| bindings[binder] = value;
        for (layout.args, from_args, to_args) |pair, old, new| {
            bindings[pair[0]] = old;
            bindings[pair[1]] = new;
        }
        const violation = CheckedIr.ruleDepViolation(
            self.context.env,
            self.theorem,
            congr_rule,
            bindings,
        ) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            // An argument the checker could not classify: decline
            // rather than emit a line it would reject.
            else => return null,
        };
        if (violation) |detail| {
            // Named only when one side of the clash is the bound binder
            // and the other the regular binder that may not mention it;
            // two bound binders given one variable restrict nothing a
            // theory author could relax.
            if (self.blocked_congr == null and
                detail.first_rule_bound != detail.second_rule_bound)
            {
                self.blocked_congr = if (detail.first_rule_bound) .{
                    .head = head,
                    .rule_id = congr_rule,
                    .arg_idx = detail.second_arg_idx,
                    .bound_idx = detail.first_arg_idx,
                } else .{
                    .head = head,
                    .rule_id = congr_rule,
                    .arg_idx = detail.first_arg_idx,
                    .bound_idx = detail.second_arg_idx,
                };
            }
            return null;
        }
        const relation = self.relationForSort(decl.ret_sort_name) orelse
            return null;
        return try self.emitLine(
            try self.relIds(relation, from, to),
            congr_rule,
            ref_labels,
        );
    }

    /// Whether a step beneath `head`, as its line states it, is the step
    /// at `head` itself: the relation of the argument is defined as the
    /// relation of the result at `head` (`EGraph.image_heads`).
    fn liftsAsStated(self: *const Lowerer, head: u32) bool {
        return self.eg.image_heads.contains(head);
    }

    /// The `@congr` rule lifting through `head`; null records the head
    /// as the gap the miss report names.
    fn congrRule(self: *Lowerer, head: u32) ?u32 {
        const congr = self.congr.get(head) orelse {
            self.missing_congr = head;
            return null;
        };
        return congr.rule_id;
    }

    // --- AC re-treeing -------------------------------------------------
    //
    // Bag interning makes AC equality definitional inside the egraph; the
    // proof debt comes due here. Chain formulas render bags as canonical
    // right-nested combs, and every seam between a canonical comb and
    // another tree of the same members (the written goal/reference, a rule
    // instance's own shape, a cited pool equation) is discharged by an
    // explicit chain of comm/assoc certificate steps.

    const Prim = enum { comm, assoc_ltr, assoc_rtl };

    /// A lifted child rewrite: the proving label and the rebuilt root.
    const Rewritten = struct { label: Ref, root: ExprId };

    /// Error set for the mutually recursive alignment family (emitLine's
    /// inferred set plus the interner's).
    const AlignErr = @typeInfo(
        @typeInfo(@TypeOf(emitLine)).@"fn".return_type.?,
    ).error_union.error_set || error{ OutOfMemory, TooManyTheoremExprs };

    fn exprApp(
        self: *Lowerer,
        expr: ExprId,
    ) ?@TypeOf(self.theorem.interner.node(expr).app) {
        return switch (self.theorem.interner.node(expr).*) {
            .app => |app| app,
            else => null,
        };
    }

    fn exprAt(self: *Lowerer, root: ExprId, path: []const u32) ?ExprId {
        var current = root;
        for (path) |idx| {
            const app = self.exprApp(current) orelse return null;
            if (idx >= app.args.len) return null;
            current = app.args[idx];
        }
        return current;
    }

    fn replaceExprAt(
        self: *Lowerer,
        root: ExprId,
        path: []const u32,
        replacement: ExprId,
    ) error{ OutOfMemory, TooManyTheoremExprs }!?ExprId {
        if (path.len == 0) return replacement;
        const app = self.exprApp(root) orelse return null;
        const idx = path[0];
        if (idx >= app.args.len) return null;
        const sub = (try self.replaceExprAt(
            app.args[idx],
            path[1..],
            replacement,
        )) orelse return null;
        const args = try self.work.dupe(ExprId, app.args);
        args[idx] = sub;
        return try self.theorem.interner.internApp(app.term_id, args);
    }

    /// Canonical form of an expression under the certified AC laws:
    /// members of certified heads flatten, canonicalize recursively, sort
    /// by interned id, and right-nest. Two expressions are alignable iff
    /// their canonical forms intern identically.
    fn canonKey(
        self: *Lowerer,
        expr: ExprId,
    ) error{ OutOfMemory, TooManyTheoremExprs }!ExprId {
        switch (self.theorem.interner.node(expr).*) {
            .variable, .placeholder => return expr,
            .app => |app| {
                if (app.args.len == 2 and
                    self.ac_certs.contains(app.term_id))
                {
                    var members: std.ArrayListUnmanaged(ExprId) = .empty;
                    try flattenAcExpr(
                        self.work,
                        self.theorem,
                        app.term_id,
                        expr,
                        &members,
                    );
                    const keys = try self.work.alloc(
                        ExprId,
                        members.items.len,
                    );
                    for (members.items, 0..) |member, idx| {
                        keys[idx] = try self.canonKey(member);
                    }
                    std.mem.sort(ExprId, keys, {}, std.sort.asc(ExprId));
                    var idx = keys.len - 1;
                    var acc = keys[idx];
                    while (idx > 0) {
                        idx -= 1;
                        acc = try self.theorem.interner.internApp(
                            app.term_id,
                            &.{ keys[idx], acc },
                        );
                    }
                    return acc;
                }
                const args = try self.work.alloc(ExprId, app.args.len);
                for (app.args, 0..) |arg, idx| {
                    args[idx] = try self.canonKey(arg);
                }
                return try self.theorem.interner.internApp(
                    app.term_id,
                    args,
                );
            },
        }
    }

    /// Replace the subexpression at `path` and lift the child's proof to
    /// the root through one `@congr` line per level with refl siblings.
    fn liftExprLabel(
        self: *Lowerer,
        root: ExprId,
        path: []const u32,
        replacement: ExprId,
        child_label: Ref,
    ) AlignErr!?Rewritten {
        if (path.len == 0) {
            return .{ .label = child_label, .root = replacement };
        }
        const app = self.exprApp(root) orelse return null;
        const idx = path[0];
        if (idx >= app.args.len) return null;
        const outer = self.params;
        defer self.params = outer;
        const inner = try self.paramsUnder(app.term_id, app.args);
        self.params = inner;
        const sub = (try self.liftExprLabel(
            app.args[idx],
            path[1..],
            replacement,
            child_label,
        )) orelse return null;
        const args = try self.work.dupe(ExprId, app.args);
        args[idx] = sub.root;
        const new_root = try self.theorem.interner.internApp(
            app.term_id,
            args,
        );
        if (self.liftsAsStated(app.term_id)) {
            return .{ .label = sub.label, .root = new_root };
        }
        const congr_rule = self.congrRule(app.term_id) orelse return null;
        const decl = &self.context.env.terms.items[app.term_id];
        var ref_labels: std.ArrayListUnmanaged(Ref) = .empty;
        for (decl.args, 0..) |arg_info, i| {
            if (arg_info.bound) continue;
            if (i == idx) {
                try ref_labels.append(self.work, sub.label);
                continue;
            }
            const child_rel = self.relationForSort(
                arg_info.sort_name,
            ) orelse return null;
            try ref_labels.append(self.work, try self.unchanged(child_rel));
        }
        var label = (try self.emitCongrLine(
            app.term_id,
            congr_rule,
            root,
            new_root,
            ref_labels.items,
        )) orelse return null;
        self.params = outer;
        if (inner.ptr != outer.ptr) {
            const relation = self.relationForSort(decl.ret_sort_name) orelse
                return null;
            label = (try self.widen(
                label,
                try self.theorem.interner.internApp(
                    relation.rel_term_id,
                    &.{ root, new_root },
                ),
                inner,
            )) orelse return null;
        }
        return .{ .label = label, .root = new_root };
    }

    /// Apply one certified law at `path`, emit its certificate line (with
    /// symm when traversed against the theorem's orientation), and lift it
    /// to the root. Returns the proving label and the rewritten root.
    fn emitPrimAt(
        self: *Lowerer,
        head: u32,
        cert: AcCert,
        root: ExprId,
        path: []const u32,
        prim: Prim,
    ) AlignErr!?Rewritten {
        const redex = self.exprAt(root, path) orelse return null;
        const ra = self.exprApp(redex) orelse return null;
        if (ra.term_id != head or ra.args.len != 2) return null;
        var redex_after: ExprId = undefined;
        var rule_id: u32 = undefined;
        var needs_symm = false;
        switch (prim) {
            .comm => {
                redex_after = try self.theorem.interner.internApp(
                    head,
                    &.{ ra.args[1], ra.args[0] },
                );
                rule_id = cert.comm_rule_id;
            },
            .assoc_ltr => {
                const inner = self.exprApp(ra.args[0]) orelse return null;
                if (inner.term_id != head) return null;
                const right = try self.theorem.interner.internApp(
                    head,
                    &.{ inner.args[1], ra.args[1] },
                );
                redex_after = try self.theorem.interner.internApp(
                    head,
                    &.{ inner.args[0], right },
                );
                rule_id = cert.assoc_rule_id;
                needs_symm = !cert.assoc_forward;
            },
            .assoc_rtl => {
                const inner = self.exprApp(ra.args[1]) orelse return null;
                if (inner.term_id != head) return null;
                const left = try self.theorem.interner.internApp(
                    head,
                    &.{ ra.args[0], inner.args[0] },
                );
                redex_after = try self.theorem.interner.internApp(
                    head,
                    &.{ left, inner.args[1] },
                );
                rule_id = cert.assoc_rule_id;
                needs_symm = cert.assoc_forward;
            },
        }
        const relation = self.relationForSort(
            self.sortOfExpr(redex) orelse return null,
        ) orelse return null;
        var label: Ref = undefined;
        if (needs_symm) {
            label = (try self.emitLine(
                try self.relIds(relation, redex_after, redex),
                rule_id,
                &.{},
            )) orelse return null;
            label = (try self.emitLine(
                try self.relIds(relation, redex, redex_after),
                relation.symm_id,
                &.{label},
            )) orelse return null;
        } else {
            label = (try self.emitLine(
                try self.relIds(relation, redex, redex_after),
                rule_id,
                &.{},
            )) orelse return null;
        }
        return try self.liftExprLabel(root, path, redex_after, label);
    }

    fn joinChain(
        self: *Lowerer,
        relation: ResolvedRelation,
        base_from: ExprId,
        chain: ?Ref,
        step_label: Ref,
        current: ExprId,
    ) !?Ref {
        const prev = chain orelse return step_label;
        return try self.emitLine(
            try self.relIds(relation, base_from, current),
            relation.trans_id,
            &.{ prev, step_label },
        );
    }

    fn collectAcLeaves(
        self: *Lowerer,
        head: u32,
        expr: ExprId,
        path: []const u32,
        members: *std.ArrayListUnmanaged(ExprId),
        paths: *std.ArrayListUnmanaged([]const u32),
    ) error{OutOfMemory}!void {
        const app = self.exprApp(expr);
        if (app != null and app.?.term_id == head and app.?.args.len == 2) {
            const left = try self.work.alloc(u32, path.len + 1);
            @memcpy(left[0..path.len], path);
            left[path.len] = 0;
            try self.collectAcLeaves(head, app.?.args[0], left, members, paths);
            const right = try self.work.alloc(u32, path.len + 1);
            @memcpy(right[0..path.len], path);
            right[path.len] = 1;
            try self.collectAcLeaves(head, app.?.args[1], right, members, paths);
            return;
        }
        try members.append(self.work, expr);
        try paths.append(self.work, path);
    }

    /// First spine position whose left child shares the head (the next
    /// left-to-right rotation toward the right-nested comb), or null when
    /// the tree is already a right comb.
    fn findLtrRedex(
        self: *Lowerer,
        head: u32,
        expr: ExprId,
    ) !?[]const u32 {
        var path: std.ArrayListUnmanaged(u32) = .empty;
        var current = expr;
        while (true) {
            const app = self.exprApp(current) orelse return null;
            if (app.term_id != head or app.args.len != 2) return null;
            const left = self.exprApp(app.args[0]);
            if (left != null and left.?.term_id == head and
                left.?.args.len == 2)
            {
                return path.items;
            }
            try path.append(self.work, 1);
            current = app.args[1];
        }
    }

    fn rotateLtr(
        self: *Lowerer,
        head: u32,
        root: ExprId,
        path: []const u32,
    ) !?ExprId {
        const redex = self.exprAt(root, path) orelse return null;
        const ra = self.exprApp(redex) orelse return null;
        const inner = self.exprApp(ra.args[0]) orelse return null;
        if (ra.term_id != head or inner.term_id != head) return null;
        const right = try self.theorem.interner.internApp(
            head,
            &.{ inner.args[1], ra.args[1] },
        );
        const rotated = try self.theorem.interner.internApp(
            head,
            &.{ inner.args[0], right },
        );
        return try self.replaceExprAt(root, path, rotated);
    }

    /// Swap the spine members at positions `s` and `s+1` of a `count`-wide
    /// right comb (three primitive steps, or one comm for the tail pair).
    fn emitCombSwap(
        self: *Lowerer,
        head: u32,
        cert: AcCert,
        relation: ResolvedRelation,
        base_from: ExprId,
        chain: *?Ref,
        current_in: ExprId,
        s: usize,
        count: usize,
    ) !?ExprId {
        var current = current_in;
        var path: std.ArrayListUnmanaged(u32) = .empty;
        for (0..s) |_| try path.append(self.work, 1);
        if (s + 2 == count) {
            const stepped = (try self.emitPrimAt(
                head,
                cert,
                current,
                path.items,
                .comm,
            )) orelse return null;
            current = stepped.root;
            chain.* = (try self.joinChain(
                relation,
                base_from,
                chain.*,
                stepped.label,
                current,
            )) orelse return null;
            return current;
        }
        var stepped = (try self.emitPrimAt(
            head,
            cert,
            current,
            path.items,
            .assoc_rtl,
        )) orelse return null;
        current = stepped.root;
        chain.* = (try self.joinChain(
            relation,
            base_from,
            chain.*,
            stepped.label,
            current,
        )) orelse return null;
        try path.append(self.work, 0);
        stepped = (try self.emitPrimAt(
            head,
            cert,
            current,
            path.items,
            .comm,
        )) orelse return null;
        current = stepped.root;
        chain.* = (try self.joinChain(
            relation,
            base_from,
            chain.*,
            stepped.label,
            current,
        )) orelse return null;
        _ = path.pop();
        stepped = (try self.emitPrimAt(
            head,
            cert,
            current,
            path.items,
            .assoc_ltr,
        )) orelse return null;
        current = stepped.root;
        chain.* = (try self.joinChain(
            relation,
            base_from,
            chain.*,
            stepped.label,
            current,
        )) orelse return null;
        return current;
    }

    /// Emit a proof of `rel(from, to)` for two expressions equal modulo
    /// the certified AC laws, recursively under congruence. Emits refl for
    /// identical expressions. Null aborts the ref (clean miss).
    /// `sort_hint` supplies the sort when the expression itself cannot
    /// (a dummy variable has no interned sort); the congruent descent
    /// passes each child's declared arg sort.
    fn alignEmit(
        self: *Lowerer,
        from: ExprId,
        to: ExprId,
        sort_hint: ?[]const u8,
    ) AlignErr!?Ref {
        if (self.align_depth >= 64) {
            self.cap_tripped = true;
            return null;
        }
        self.align_depth += 1;
        defer self.align_depth -= 1;
        const relation = self.relationForSort(
            self.sortOfExpr(from) orelse sort_hint orelse return null,
        ) orelse return null;
        if (from == to) {
            return try self.emitLine(
                try self.relIds(relation, from, from),
                relation.refl_id,
                &.{},
            );
        }
        const fa = self.exprApp(from) orelse return null;
        const ta = self.exprApp(to) orelse return null;
        if (fa.term_id != ta.term_id) return null;
        if (fa.args.len == 2 and self.ac_certs.get(fa.term_id) != null) {
            const cert = self.ac_certs.get(fa.term_id).?;
            return try self.alignAc(fa.term_id, cert, relation, from, to);
        }
        // Congruent descent: one @congr line over child alignments.
        const congr_rule = self.congrRule(fa.term_id) orelse return null;
        const decl = &self.context.env.terms.items[fa.term_id];
        if (decl.args.len != fa.args.len or fa.args.len != ta.args.len) {
            return null;
        }
        const outer = self.params;
        defer self.params = outer;
        const inner = try self.paramsUnder(fa.term_id, fa.args);
        self.params = inner;
        var ref_labels: std.ArrayListUnmanaged(Ref) = .empty;
        for (decl.args, fa.args, ta.args) |arg_info, fc, tc| {
            if (arg_info.bound) {
                if (fc != tc) return null;
                continue;
            }
            const label = (try self.alignEmit(
                fc,
                tc,
                arg_info.sort_name,
            )) orelse return null;
            try ref_labels.append(self.work, label);
        }
        const line = (try self.emitCongrLine(
            fa.term_id,
            congr_rule,
            from,
            to,
            ref_labels.items,
        )) orelse return null;
        self.params = outer;
        if (inner.ptr == outer.ptr) return line;
        return try self.widen(
            line,
            try self.theorem.interner.internApp(
                relation.rel_term_id,
                &.{ from, to },
            ),
            inner,
        );
    }

    /// The AC seam engine: align two trees over one certified head with
    /// equal member multisets. Route: align members in place, right-nest,
    /// bubble into the target's member order, un-nest into the target's
    /// exact shape.
    fn alignAc(
        self: *Lowerer,
        head: u32,
        cert: AcCert,
        relation: ResolvedRelation,
        from: ExprId,
        to: ExprId,
    ) AlignErr!?Ref {
        var from_members: std.ArrayListUnmanaged(ExprId) = .empty;
        var from_paths: std.ArrayListUnmanaged([]const u32) = .empty;
        try self.collectAcLeaves(head, from, &.{}, &from_members, &from_paths);
        var to_members: std.ArrayListUnmanaged(ExprId) = .empty;
        var to_paths: std.ArrayListUnmanaged([]const u32) = .empty;
        try self.collectAcLeaves(head, to, &.{}, &to_members, &to_paths);
        const count = from_members.items.len;
        if (to_members.items.len != count) return null;

        // Pair members: exact expressions first, canonical forms second.
        const pair = try self.work.alloc(?u32, count);
        @memset(pair, null);
        const taken = try self.work.alloc(bool, count);
        @memset(taken, false);
        for (0..count) |i| {
            for (0..count) |j| {
                if (taken[j]) continue;
                if (from_members.items[i] == to_members.items[j]) {
                    pair[i] = @intCast(j);
                    taken[j] = true;
                    break;
                }
            }
        }
        for (0..count) |i| {
            if (pair[i] != null) continue;
            const key = try self.canonKey(from_members.items[i]);
            for (0..count) |j| {
                if (taken[j]) continue;
                if (key == try self.canonKey(to_members.items[j])) {
                    pair[i] = @intCast(j);
                    taken[j] = true;
                    break;
                }
            }
            if (pair[i] == null) return null;
        }

        var chain: ?Ref = null;
        var current = from;
        // Phase 1: align member expressions at their original positions
        // (tree shape is preserved, so the recorded paths stay valid).
        for (0..count) |i| {
            const target_member = to_members.items[pair[i].?];
            if (from_members.items[i] == target_member) continue;
            const sub = (try self.alignEmit(
                from_members.items[i],
                target_member,
                self.context.env.terms.items[head].args[0].sort_name,
            )) orelse return null;
            const lifted = (try self.liftExprLabel(
                current,
                from_paths.items[i],
                target_member,
                sub,
            )) orelse return null;
            current = lifted.root;
            chain = (try self.joinChain(
                relation,
                from,
                chain,
                lifted.label,
                current,
            )) orelse return null;
        }
        // Phase 2: right-nest.
        while (try self.findLtrRedex(head, current)) |path| {
            const stepped = (try self.emitPrimAt(
                head,
                cert,
                current,
                path,
                .assoc_ltr,
            )) orelse return null;
            current = stepped.root;
            chain = (try self.joinChain(
                relation,
                from,
                chain,
                stepped.label,
                current,
            )) orelse return null;
        }
        // Phase 3: bubble the comb members into the target's order. After
        // phase 1 the comb holds the target member expressions in the
        // source's member order.
        const arr = try self.work.alloc(ExprId, count);
        for (0..count) |i| arr[i] = to_members.items[pair[i].?];
        const want = to_members.items;
        for (0..count) |i| {
            if (arr[i] == want[i]) continue;
            var j = i + 1;
            while (j < count) : (j += 1) {
                if (arr[j] == want[i]) break;
            }
            if (j == count) return null;
            while (j > i) : (j -= 1) {
                current = (try self.emitCombSwap(
                    head,
                    cert,
                    relation,
                    from,
                    &chain,
                    current,
                    j - 1,
                    count,
                )) orelse return null;
                std.mem.swap(ExprId, &arr[j - 1], &arr[j]);
            }
        }
        // Phase 4: un-nest into `to`'s exact shape by reversing the plan
        // that right-nests `to`.
        var to_plan: std.ArrayListUnmanaged([]const u32) = .empty;
        var sim = to;
        while (try self.findLtrRedex(head, sim)) |path| {
            try to_plan.append(self.work, path);
            sim = (try self.rotateLtr(head, sim, path)) orelse return null;
        }
        if (sim != current) return null;
        var k = to_plan.items.len;
        while (k > 0) {
            k -= 1;
            const stepped = (try self.emitPrimAt(
                head,
                cert,
                current,
                to_plan.items[k],
                .assoc_rtl,
            )) orelse return null;
            current = stepped.root;
            chain = (try self.joinChain(
                relation,
                from,
                chain,
                stepped.label,
                current,
            )) orelse return null;
        }
        if (current != to) return null;
        return chain orelse try self.emitLine(
            try self.relIds(relation, from, to),
            relation.refl_id,
            &.{},
        );
    }

    fn conversionRuleById(
        self: *Lowerer,
        rule_id: u32,
    ) ?ConversionRule {
        const rules = ConversionRules.of(self.context.provider_states);
        for (rules.conversions.items) |conv| {
            if (conv.rule_id == rule_id) return conv;
        }
        // `@compute` enrollments cite through the same rule id space and
        // lower identically (their unions are ordinary rule unions).
        for (rules.computes.items) |comp| {
            if (comp.rule_id == rule_id) return comp;
        }
        return null;
    }

    fn instantiateTemplate(
        self: *Lowerer,
        template: TemplateExpr,
        bindings: []const ?egraph.BindingValue,
    ) error{ OutOfMemory, TooManyTheoremExprs }!?ExprId {
        switch (template) {
            .binder => |idx| {
                const binding = bindings[idx] orelse return null;
                return switch (binding) {
                    .term => |term| try self.termToExpr(term),
                    .bound => |leaf| try self.theorem.interner.internVar(
                        varIdForLeaf(leaf),
                    ),
                };
            },
            .app => |app| {
                const args = try self.work.alloc(ExprId, app.args.len);
                for (app.args, 0..) |arg, idx| {
                    args[idx] = (try self.instantiateTemplate(
                        arg,
                        bindings,
                    )) orelse return null;
                }
                return try self.theorem.interner.internApp(
                    app.term_id,
                    args,
                );
            },
        }
    }

    /// One extracted rewrite whose redex lives in a bag: the rule instance
    /// in the theorem's own tree shape, wrapped with the extension comb,
    /// aligned at both seams to the canonical comb renderings the chain
    /// traverses, and lifted through the enclosing structure.
    fn emitBagStep(
        self: *Lowerer,
        step: egraph.Step,
        full_before: *const egraph.Term,
        full_after: *const egraph.Term,
        lift_to: usize,
        base: []const ExprId,
    ) !?Ref {
        const info = step.bag.?;
        const rule_id = step.source.rule;
        const sides: struct { lhs: TemplateExpr, rhs: TemplateExpr } =
            if (conversion.defRuleTermId(rule_id)) |term_id| blk: {
                const def_conv = ConversionRules.of(self.context.provider_states).defByTerm(
                    term_id,
                ) orelse return null;
                break :blk .{ .lhs = def_conv.lhs, .rhs = def_conv.rhs };
            } else blk: {
                const conv = self.conversionRuleById(rule_id) orelse {
                    return null;
                };
                break :blk .{ .lhs = conv.lhs, .rhs = conv.rhs };
            };
        const lhs_inst = (try self.instantiateTemplate(
            sides.lhs,
            step.bindings,
        )) orelse return null;
        const rhs_inst = (try self.instantiateTemplate(
            sides.rhs,
            step.bindings,
        )) orelse return null;
        const redex_relation = self.relationForSort(
            self.sortOfExpr(lhs_inst) orelse return null,
        ) orelse return null;
        var inst_before = lhs_inst;
        var inst_after = rhs_inst;
        if (step.needs_symm) {
            inst_before = rhs_inst;
            inst_after = lhs_inst;
        }
        var label: Ref = undefined;
        if (conversion.defRuleTermId(rule_id) != null or
            self.replayed(rule_id))
        {
            // A def step in a bag, like a replayed rewrite (see
            // `emitStep`), lowers as one orientation-free `refl` line; the
            // swap above already put the instances in traversal order.
            const instance = try self.relIds(
                redex_relation,
                inst_before,
                inst_after,
            );
            if (self.replayed(rule_id) and !try self.checkerConverts(
                try self.relIds(redex_relation, inst_before, inst_before),
                instance,
            )) {
                try self.noteUnreplayed(redex_relation);
                return null;
            }
            label = (try self.emitLine(
                instance,
                redex_relation.refl_id,
                &.{},
            )) orelse return null;
        } else {
            const at = self.params;
            const rule_params = (try self.paramsForRule(
                rule_id,
                step.bindings,
            )) orelse return null;
            self.params = rule_params;
            const premise_labels = (try self.emitPremises(step)) orelse {
                return null;
            };
            label = (try self.emitLine(
                try self.relIds(redex_relation, lhs_inst, rhs_inst),
                rule_id,
                premise_labels,
            )) orelse return null;
            if (step.needs_symm) {
                label = (try self.emitLine(
                    try self.relIds(redex_relation, inst_before, inst_after),
                    redex_relation.symm_id,
                    &.{label},
                )) orelse return null;
            }
            self.params = at;
            if (rule_params.ptr != at.ptr) {
                label = (try self.widen(
                    label,
                    try self.theorem.interner.internApp(
                        redex_relation.rel_term_id,
                        &.{ inst_before, inst_after },
                    ),
                    rule_params,
                )) orelse return null;
            }
        }

        // Extension: complement of the matched member indices on a bag
        // endpoint (both endpoints carry the same representatives).
        var head: u32 = 0;
        var ext_exprs: std.ArrayListUnmanaged(ExprId) = .empty;
        const before_node = self.eg.nodes.items[step.before.node].node;
        const after_node = self.eg.nodes.items[step.after.node].node;
        if (before_node == .bag) {
            head = before_node.bag.term_id;
            for (step.before.children, 0..) |child, idx| {
                if (std.mem.indexOfScalar(
                    u32,
                    info.matched_before,
                    @intCast(idx),
                ) != null) continue;
                const expr = (try self.termToExpr(child.?)) orelse {
                    return null;
                };
                try ext_exprs.append(self.work, expr);
            }
        } else if (after_node == .bag) {
            head = after_node.bag.term_id;
            for (step.after.children, 0..) |child, idx| {
                if (std.mem.indexOfScalar(
                    u32,
                    info.matched_after,
                    @intCast(idx),
                ) != null) continue;
                const expr = (try self.termToExpr(child.?)) orelse {
                    return null;
                };
                try ext_exprs.append(self.work, expr);
            }
        } else {
            return null;
        }

        var x_before = inst_before;
        var x_after = inst_after;
        var step_label = label;
        if (ext_exprs.items.len != 0) {
            var idx = ext_exprs.items.len - 1;
            var ext_comb = ext_exprs.items[idx];
            while (idx > 0) {
                idx -= 1;
                ext_comb = try self.theorem.interner.internApp(
                    head,
                    &.{ ext_exprs.items[idx], ext_comb },
                );
            }
            x_before = try self.theorem.interner.internApp(
                head,
                &.{ inst_before, ext_comb },
            );
            x_after = try self.theorem.interner.internApp(
                head,
                &.{ inst_after, ext_comb },
            );
            const congr_rule = self.congrRule(head) orelse return null;
            const ext_rel = self.relationForSort(
                self.sortOfExpr(ext_comb) orelse return null,
            ) orelse return null;
            step_label = (try self.emitCongrLine(
                head,
                congr_rule,
                x_before,
                x_after,
                &.{ label, try self.unchanged(ext_rel) },
            )) orelse return null;
        }

        // Seam alignments to the canonical comb renderings.
        const before_expr = (try self.termToExpr(step.before)) orelse {
            return null;
        };
        const after_expr = (try self.termToExpr(step.after)) orelse {
            return null;
        };
        const seam_rel = self.relationForSort(
            self.sortOfExpr(before_expr) orelse return null,
        ) orelse return null;
        var chain = step_label;
        if (before_expr != x_before and
            !(try self.acuiAbsorbs(
                seam_rel.sort_name,
                before_expr,
                x_before,
            )))
        {
            const pre = (try self.alignEmit(
                before_expr,
                x_before,
                seam_rel.sort_name,
            )) orelse return null;
            chain = (try self.emitLine(
                try self.relIds(seam_rel, before_expr, x_after),
                seam_rel.trans_id,
                &.{ pre, chain },
            )) orelse return null;
        }
        if (x_after != after_expr and
            !(try self.acuiAbsorbs(
                seam_rel.sort_name,
                x_after,
                after_expr,
            )))
        {
            const post = (try self.alignEmit(
                x_after,
                after_expr,
                seam_rel.sort_name,
            )) orelse return null;
            chain = (try self.emitLine(
                try self.relIds(seam_rel, before_expr, after_expr),
                seam_rel.trans_id,
                &.{ chain, post },
            )) orelse return null;
        }

        return try self.liftTo(
            base,
            chain,
            full_before,
            full_after,
            step.position,
            lift_to,
        );
    }

    /// The congruence through one node citing `moved`. A bag takes one
    /// member at a time (see `parksArguments`).
    fn emitParentCongruence(
        self: *Lowerer,
        before_parent: *const egraph.Term,
        after_parent: *const egraph.Term,
        moved: []const Moved,
    ) !?Ref {
        return switch (self.eg.nodes.items[before_parent.node].node) {
            .bag => if (moved.len == 1) try self.emitBagCongruence(
                before_parent,
                after_parent,
                moved[0].idx,
                moved[0].label,
            ) else null,
            else => try self.emitCongruence(
                before_parent,
                after_parent,
                moved,
            ),
        };
    }

    /// Congruence lift of one member proof through a bag's canonical
    /// comb: binary `@congr` lines down the spine to the changed member.
    fn emitBagCongruence(
        self: *Lowerer,
        before_parent: *const egraph.Term,
        after_parent: *const egraph.Term,
        changed_idx: u32,
        child_label: Ref,
    ) !?Ref {
        const bag = switch (self.eg.nodes.items[before_parent.node].node) {
            .bag => |bag| bag,
            else => return null,
        };
        const head = bag.term_id;
        const congr_rule = self.congrRule(head) orelse return null;
        const count = before_parent.children.len;
        if (after_parent.children.len != count) return null;
        if (changed_idx >= count) return null;

        // Suffix combs of both renderings.
        const before_combs = try self.work.alloc(ExprId, count);
        const after_combs = try self.work.alloc(ExprId, count);
        var idx = count;
        while (idx > 0) {
            idx -= 1;
            const bc = (try self.termToExpr(
                before_parent.children[idx].?,
            )) orelse return null;
            const ac = (try self.termToExpr(
                after_parent.children[idx].?,
            )) orelse return null;
            if (idx == count - 1) {
                before_combs[idx] = bc;
                after_combs[idx] = ac;
            } else {
                before_combs[idx] = try self.theorem.interner.internApp(
                    head,
                    &.{ bc, before_combs[idx + 1] },
                );
                after_combs[idx] = try self.theorem.interner.internApp(
                    head,
                    &.{ ac, after_combs[idx + 1] },
                );
            }
        }

        var label = child_label;
        const m: usize = changed_idx;
        // Sorts come from the head's declaration, not the expressions: a
        // bare member can be a dummy variable, which has no interned sort.
        const head_decl = &self.context.env.terms.items[head];
        if (m != count - 1) {
            const tail_rel = self.relationForSort(
                head_decl.args[1].sort_name,
            ) orelse return null;
            label = (try self.emitCongrLine(
                head,
                congr_rule,
                before_combs[m],
                after_combs[m],
                &.{ label, try self.unchanged(tail_rel) },
            )) orelse return null;
        }
        var i = m;
        while (i > 0) {
            i -= 1;
            const member_rel = self.relationForSort(
                head_decl.args[0].sort_name,
            ) orelse return null;
            label = (try self.emitCongrLine(
                head,
                congr_rule,
                before_combs[i],
                after_combs[i],
                &.{ try self.unchanged(member_rel), label },
            )) orelse return null;
        }
        return label;
    }

    // --- What the checker redoes ---------------------------------------
    //
    // The checker compares what a line derives with what it states up to
    // its normalizer (the `@rewrite` registry and the `@acui` laws). A
    // step that normalizer redoes by itself therefore needs no line: the
    // lines around it already agree across it.

    /// The lazily built checker-equivalent normalizer (the `@rewrite`
    /// registry applied to fixpoint). The proof lines it emits are
    /// discarded: only the resulting expressions are compared.
    fn normState(self: *Lowerer) !*NormState {
        return self.norm_state orelse blk: {
            const state = try self.work.create(NormState);
            state.* = .{ .normalizer = undefined };
            state.normalizer = Normalizer.init(
                self.work,
                self.theorem,
                self.context.registry,
                self.context.env,
                &state.lines,
            );
            self.norm_state = state;
            break :blk state;
        };
    }

    /// The normalizer reset to a cold per-line state: empty cache and
    /// zero step count, the way the checker starts every line. A warm
    /// cache would hand back near-free normal forms the checker's own
    /// budget could stop short of, so acceptance judged against one
    /// long-lived cache can commit lines that later fail to check.
    fn lineNormState(self: *Lowerer) !*NormState {
        const state = try self.normState();
        state.normalizer.cache.clearRetainingCapacity();
        state.normalizer.step_count = 0;
        return state;
    }

    /// True when a rule of a bare relation is used in a frame: the
    /// checker replays the rewrite itself (`driver.joinsCall` admits only
    /// `@rewrite` rules), so the step is stated by a `refl` line of the
    /// frame's relation, or by no line at all when its two sides share
    /// the checker's normal form.
    fn replayed(self: *Lowerer, rule_id: u32) bool {
        if (self.frame == 0) return false;
        const conv = self.conversionRuleById(rule_id) orelse return false;
        return conv.frame == 0;
    }

    /// The checker would not replay a rewrite on a line of the frame.
    /// It reaches the rewritten side through a bare `@congr` rule for the
    /// relation's head and for each head of the frame around it: name the
    /// first that has none.
    fn noteUnreplayed(self: *Lowerer, relation: ResolvedRelation) !void {
        if (self.missing_congr != null) return;
        var heads: std.ArrayListUnmanaged(u32) = .empty;
        try heads.append(self.work, relation.rel_term_id);
        try self.context.registry.frame(self.frame).enclosingHeads(
            self.work,
            &heads,
        );
        for (heads.items) |head| {
            if (self.context.registry.getCongruenceRule(head) != null) continue;
            self.missing_congr = head;
            return;
        }
    }

    /// Whether the checker accepts `stated`, which relates `before` to
    /// another form of it, on a `refl` line.
    fn checkerReplays(
        self: *Lowerer,
        relation: ResolvedRelation,
        before: *const egraph.Term,
        stated: ExprId,
    ) !bool {
        const before_expr = (try self.termToExpr(before)) orelse return false;
        return try self.checkerConverts(
            try self.relIds(relation, before_expr, before_expr),
            stated,
        );
    }

    /// Whether the checker's conversion ladder turns a line deriving
    /// `derived` into one stating `stated`.
    fn checkerConverts(self: *Lowerer, derived: ExprId, stated: ExprId) !bool {
        var checked = std.ArrayListUnmanaged(CheckedLine).empty;
        defer {
            CheckedIr.deinitLines(self.work, checked.items);
            checked.deinit(self.work);
        }
        var scratch = CompilerDiag.Scratch.init(self.work);
        defer scratch.deinit();
        // The source line is never read: nothing the scratch lines prove
        // is kept.
        const accepted = Matching.convertTo(.{
            .allocator = self.work,
            .theorem = self.theorem,
            .registry = self.context.registry,
            .env = self.context.env,
            .checked = &checked,
            .scratch = &scratch,
            .debug = .none,
        }, .{ .ref = .{ .line = 0 } }, derived, stated) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return false,
        };
        return accepted != null;
    }

    /// True when the checker's own normalized validation closes the gap
    /// between two renderings without an explicit seam proof: the theory
    /// declares a structural (`@acui`) combiner, the formula relating the
    /// sides resolves to a relation the checker can transport across, and
    /// both sides share a normal form. Every line that spans a skipped
    /// seam (a trans join, a congruence lift, the transported target)
    /// binds its rule binders from cited references, so the stated-vs-
    /// derived comparison is the only thing the checker must replay —
    /// the normalized rung of the ladder `checkerAcceptsBigStep` runs.
    fn acuiAbsorbs(
        self: *Lowerer,
        sort_hint: ?[]const u8,
        from: ExprId,
        to: ExprId,
    ) !bool {
        if (from == to) return true;
        const relation = self.relationForSort(
            self.sortOfExpr(from) orelse sort_hint orelse return false,
        ) orelse return false;
        const formula = try self.relIds(relation, from, to);
        // A cold per-call replay of the checker's per-line run (see
        // `lineNormState`); a normalizer failure would be an error at
        // check time too, so it declines the skip rather than killing
        // the whole lowering.
        const state = try self.lineNormState();
        const line_relation = state.normalizer.resolveRelationForExpr(
            formula,
        ) orelse return false;
        if (line_relation.transport_id == null) return false;
        // In a frame the sides sit beneath the frame and the relation's
        // head, and the checker reaches them only through bare
        // congruences for both: compare the whole statements.
        if (self.frame != 0) {
            const same = try self.relIds(relation, from, from);
            const norm_same = state.normalizer.normalize(same) catch |err|
                switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return false,
                };
            const norm_formula = state.normalizer.normalize(formula) catch |err|
                switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return false,
                };
            return norm_same.result_expr == norm_formula.result_expr;
        }
        const norm_from = state.normalizer.normalize(from) catch |err|
            switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return false,
            };
        const norm_to = state.normalizer.normalize(to) catch |err|
            switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return false,
            };
        return norm_from.result_expr == norm_to.result_expr;
    }

    /// A step the checker redoes at whichever later line spans the gap
    /// emits nothing. One whose redex endpoints share a normal form: an
    /// `@rewrite` step, and an AC re-tree splice or unit-law fold when
    /// the theory declares the combiner `@acui`. And a definition step
    /// on a whole term, whose endpoints the checker reads one for the
    /// other through the definition (the matched dummy witness is the
    /// variable the unfolded form names).
    fn stepAbsorbed(self: *Lowerer, step: egraph.Step) !bool {
        if (step.bag == null) switch (step.source) {
            .rule => |rule_id| if (conversion.defRuleTermId(rule_id) != null) {
                return true;
            },
            else => {},
        };
        const before_expr = (try self.termToExpr(step.before)) orelse {
            return false;
        };
        const after_expr = (try self.termToExpr(step.after)) orelse {
            return false;
        };
        const sort_hint = if (self.relationForTerm(step.before)) |relation|
            relation.sort_name
        else
            null;
        return self.acuiAbsorbs(sort_hint, before_expr, after_expr);
    }

    /// Produce the replacement text for the whole placeholder line: the
    /// chain lines proving `rel(ref, goal)` followed by the original line
    /// transported from the ref. Null aborts this ref (clean miss). The
    /// chain's endpoints are the written reference and written goal; when
    /// bags are in play the canonical comb renderings the chain traverses
    /// are aligned to them at both seams.
    pub fn lower(
        self: *Lowerer,
        ref: u32,
        ref_term: *const egraph.Term,
        ref_expr: ExprId,
        steps: []const egraph.Step,
    ) !?Fragment {
        return try self.lowerOriented(
            ref,
            ref_term,
            ref_expr,
            self.goal_expr,
            steps,
            false,
        );
    }

    /// Reversed-orientation variant: walk the chain from the goal term to
    /// the reference and flip the finished chain with one `symm` line.
    /// When the reference is the reduced side (a `refl` line grounding a
    /// computation), the given explanation traverses the fold backwards,
    /// every rule through `symm`. The same steps reversed cite each rule
    /// as it is stated. The driver lowers both orientations and keeps the
    /// shorter emission.
    pub fn lowerReversed(
        self: *Lowerer,
        ref: u32,
        goal_term: *const egraph.Term,
        ref_expr: ExprId,
        reversed_steps: []const egraph.Step,
    ) !?Fragment {
        return try self.lowerOriented(
            ref,
            goal_term,
            self.goal_expr,
            ref_expr,
            reversed_steps,
            true,
        );
    }

    /// Equation goals: the target line itself asserts `rel(lhs, rhs)` for
    /// a registered relation and both sides landed in one e-class, so the
    /// lhs→rhs chain IS the goal — no pool reference, no transport. The
    /// target line takes the place of the chain's last line when that
    /// states the target verbatim; otherwise it restates it:
    /// `trans [refl(lhs), chain]` forward, one `symm [chain]` when the
    /// chain was lowered reversed, or a bare `refl` when the sides are
    /// structurally identical.
    pub fn lowerEquation(
        self: *Lowerer,
        start_term: *const egraph.Term,
        start_expr: ExprId,
        end_expr: ExprId,
        steps: []const egraph.Step,
        reversed: bool,
    ) !?Fragment {
        const root_relation = self.relationForTerm(start_term) orelse {
            return null;
        };
        const chain: ?Ref = switch (try self.emitChain(
            root_relation,
            start_term,
            start_expr,
            end_expr,
            steps,
        )) {
            .label => |label| label,
            .empty => null,
            .failed => return null,
        };
        if (chain) |label| {
            if (reversed) {
                return try self.finish(root_relation.symm_id, &.{label});
            } else {
                if (try self.endsWith(
                    label,
                    try self.relIds(root_relation, start_expr, end_expr),
                )) |fragment| return fragment;
                const refl_label = (try self.emitLine(
                    try self.relIds(root_relation, start_expr, start_expr),
                    root_relation.refl_id,
                    &.{},
                )) orelse return null;
                return try self.finish(
                    root_relation.trans_id,
                    &.{ refl_label, label },
                );
            }
        } else {
            return try self.finish(root_relation.refl_id, &.{});
        }
    }

    /// The fragment whose target line takes the place of the line `label`
    /// names: a line written here, whose rule and references prove
    /// `goal` as it is stated. Null otherwise.
    fn endsWith(self: *Lowerer, label: Ref, goal: ExprId) !?Fragment {
        if (label != .line) return null;
        const said = self.stated.get(label.line.label) orelse return null;
        const draft = for (self.lines.items, self.drafts.items) |line, draft| {
            if (std.mem.eql(u8, line.label, label.line.label)) break draft;
        } else return null;
        // A line that states the goal's sides in reduced form: its
        // justification must give them as written too.
        if (said != goal and
            !try self.provesTarget(goal, draft.rule_id, draft.refs))
        {
            return null;
        }
        return try self.fragmentBy(draft.rule_id, draft.refs);
    }

    fn lowerOriented(
        self: *Lowerer,
        ref: u32,
        start_term: *const egraph.Term,
        start_expr: ExprId,
        end_expr: ExprId,
        steps: []const egraph.Step,
        reversed: bool,
    ) !?Fragment {
        const root_relation = self.relationForTerm(start_term) orelse {
            return null;
        };
        const transport_id = root_relation.transport_id orelse return null;
        const ref_expr = if (reversed) end_expr else start_expr;

        var chain_label: ?Ref = switch (try self.emitChain(
            root_relation,
            start_term,
            start_expr,
            end_expr,
            steps,
        )) {
            .label => |label| label,
            .empty => null,
            .failed => return null,
        };
        // A reversed chain proves rel(goal, ref); the transport needs
        // rel(ref, goal), so flip it once at the root.
        if (reversed) {
            if (chain_label) |prev| {
                chain_label = (try self.emitLine(
                    try self.relIds(root_relation, end_expr, start_expr),
                    root_relation.symm_id,
                    &.{prev},
                )) orelse return null;
            }
        }
        if (chain_label == null) {
            // Zero steps: the two formulas are already structurally equal;
            // transport still needs a relation proof, so emit refl.
            chain_label = (try self.emitLine(
                try self.relIds(root_relation, ref_expr, ref_expr),
                root_relation.refl_id,
                &.{},
            )) orelse return null;
        }

        // The original line, verbatim label and assertion, transported.
        return try self.finish(
            transport_id,
            &.{ chain_label.?, (try self.factRef(ref)) orelse return null },
        );
    }

    const Chain = union(enum) {
        /// Label of the emitted line proving rel(start_expr, end_expr).
        label: Ref,
        /// No steps and no seams: the endpoints are structurally identical.
        empty,
        /// Emission aborted (a cap tripped or a step could not be lifted).
        failed,
    };

    /// One open composition frame: the running trans-composed label at
    /// `prefix`, spanning from the subterm as it stood when the frame
    /// opened (rendered once as `start_expr`) to the running term's
    /// subterm there. Frames stack strictly deeper, each prefix extending
    /// the one below, and every step lands at or below the top frame's
    /// prefix — so while a frame is open nothing above its prefix moves,
    /// and lifting its label later needs only its own start snapshot.
    ///
    /// A node's congruence line is written once, citing every argument
    /// that moved: a frame the chain leaves for another argument of the
    /// same node is `parked` on that node's frame, and the line through
    /// the node waits until the chain leaves the node (see `settle`).
    const Frame = struct {
        prefix: []const u32,
        start_root: *const egraph.Term,
        start_expr: ExprId,
        label: ?Ref,
        /// Finished frames one argument below this one, in the order
        /// they opened, whose labels the frame's label does not yet
        /// cover.
        parked: std.ArrayListUnmanaged(Frame) = .empty,
    };

    /// Whether the node at `prefix` takes its arguments' proofs in one
    /// congruence line. A bag is lifted through member by member, down
    /// its comb (see `emitBagCongruence`).
    fn parksArguments(
        self: *Lowerer,
        root: *const egraph.Term,
        prefix: []const u32,
    ) bool {
        const term = termAt(root, prefix) orelse return false;
        return self.eg.nodes.items[term.node].node == .app;
    }

    /// Leave `child`, a finished frame one argument below `host`, for the
    /// host's congruence line. A later run in an argument already parked
    /// joins onto the earlier one.
    fn park(
        self: *Lowerer,
        host: *Frame,
        child: Frame,
        current: *const egraph.Term,
    ) !bool {
        const at = host.prefix.len;
        for (host.parked.items) |*earlier| {
            if (earlier.prefix[at] != child.prefix[at]) continue;
            return try self.joinAtFrame(earlier, child.label.?, current);
        }
        try host.parked.append(self.work, child);
        return true;
    }

    /// Write the congruence line `frame` owes its parked arguments, from
    /// the node as it stood when the first of them opened to the running
    /// root `current`, and join it onto the frame's label.
    fn settle(
        self: *Lowerer,
        frame: *Frame,
        current: *const egraph.Term,
    ) !bool {
        const parked = frame.parked.items;
        if (parked.len == 0) return true;
        const moved = try self.work.alloc(Moved, parked.len);
        for (parked, moved) |child, *out| out.* = .{
            .idx = child.prefix[frame.prefix.len],
            .label = child.label.?,
        };
        const before = parked[0].start_root;
        frame.parked.clearRetainingCapacity();
        const base = self.params;
        const label = try self.liftThrough(
            base,
            before,
            current,
            frame.prefix,
            moved,
        );
        self.params = base;
        return try self.joinAtFrame(frame, label orelse return false, current);
    }

    /// Fold the top frame, which the chain is leaving, into the node
    /// that holds what comes next: the one at depth `shared` of its
    /// prefix, or the frame below's when that lies deeper. Where that
    /// node takes its arguments in one line the frame is parked on it;
    /// otherwise it is lifted through and joined there.
    fn foldTop(
        self: *Lowerer,
        frames: *std.ArrayListUnmanaged(Frame),
        shared: usize,
        current: *const egraph.Term,
    ) !bool {
        const top_at = frames.items.len - 1;
        if (!try self.settle(&frames.items[top_at], current)) return false;
        const top = frames.items[top_at];
        const below_len = frames.items[top_at - 1].prefix.len;
        // A frame opens only where later joins are expressible.
        var host = @max(shared, below_len);
        var host_expr: ?ExprId = null;
        while (host > below_len) : (host -= 1) {
            host_expr = try self.frameStartExpr(
                top.start_root,
                top.prefix[0..host],
            );
            if (host_expr != null) break;
        }
        if (self.parksArguments(top.start_root, top.prefix[0..host])) {
            const lifted = (try self.liftFrameTo(
                top,
                host + 1,
                current,
            )) orelse return false;
            const argument = termAt(top.start_root, top.prefix[0 .. host + 1]) orelse
                return false;
            const child: Frame = .{
                .prefix = top.prefix[0 .. host + 1],
                .start_root = top.start_root,
                .start_expr = (try self.termToExpr(argument)) orelse
                    return false,
                .label = lifted,
            };
            frames.items.len -= 1;
            if (host > below_len) try frames.append(self.work, .{
                .prefix = top.prefix[0..host],
                .start_root = top.start_root,
                .start_expr = host_expr.?,
                .label = null,
            });
            return try self.park(
                &frames.items[frames.items.len - 1],
                child,
                current,
            );
        }
        const lifted = (try self.liftFrameTo(top, host, current)) orelse
            return false;
        if (host > below_len) {
            frames.items[top_at] = .{
                .prefix = top.prefix[0..host],
                .start_root = top.start_root,
                .start_expr = host_expr.?,
                .label = lifted,
            };
            return true;
        }
        frames.items.len -= 1;
        return try self.joinAtFrame(
            &frames.items[frames.items.len - 1],
            lifted,
            current,
        );
    }

    /// Lift a frame's label from its own prefix up to depth `target`,
    /// one congruence per level, between the frame's start snapshot and
    /// the running root.
    fn liftFrameTo(
        self: *Lowerer,
        frame: Frame,
        target: usize,
        current: *const egraph.Term,
    ) !?Ref {
        const base = self.params;
        defer self.params = base;
        return try self.liftTo(
            base,
            frame.label.?,
            frame.start_root,
            current,
            frame.prefix,
            target,
        );
    }

    /// Trans-join a label proving the frame's subterm onward onto the
    /// frame's running label. `current` is the running root after the
    /// joined piece's last step.
    fn joinAtFrame(
        self: *Lowerer,
        frame: *Frame,
        label: Ref,
        current: *const egraph.Term,
    ) !bool {
        if (frame.label == null) {
            frame.label = label;
            return true;
        }
        const here = termAt(current, frame.prefix) orelse return false;
        const relation = self.relationForTerm(here) orelse return false;
        const end_expr = (try self.termToExpr(here)) orelse return false;
        const base = self.params;
        defer self.params = base;
        self.params = (try self.paramsAt(
            base,
            frame.start_root,
            frame.prefix,
        )) orelse return false;
        frame.label = (try self.emitLine(
            try self.relIds(relation, frame.start_expr, end_expr),
            relation.trans_id,
            &.{ frame.label.?, label },
        )) orelse return false;
        return true;
    }

    /// A frame can open at `prefix` only if later joins there are
    /// expressible: the subterm renders and its sort has a relation.
    /// Returns the rendered start expression, null otherwise.
    fn frameStartExpr(
        self: *Lowerer,
        root: *const egraph.Term,
        prefix: []const u32,
    ) !?ExprId {
        const sub = termAt(root, prefix) orelse return null;
        if (self.relationForTerm(sub) == null) return null;
        return try self.termToExpr(sub);
    }

    /// Explicit error type for the chain emitter: a conditional step's
    /// premise sub-chains recurse `emitChain -> emitStep -> emitPremises
    /// -> emitChain`, which an inferred set cannot resolve.
    const EmitError = anyerror;

    /// Emit the trans-composed conversion chain from `start_term` to
    /// `end_expr`: re-treeing seams at both ends, one stanza per step the
    /// checker does not redo, trans joins at the deepest shared position
    /// (see `Frame`).
    fn emitChain(
        self: *Lowerer,
        root_relation: ResolvedRelation,
        start_term: *const egraph.Term,
        start_expr: ExprId,
        end_expr: ExprId,
        steps: []const egraph.Step,
    ) EmitError!Chain {
        var current = start_term;
        var current_expr = (try self.termToExpr(start_term)) orelse {
            return .failed;
        };
        // Composition frames: instead of lifting every stanza to the root
        // and joining there, consecutive steps compose with the
        // sub-relation's `trans` at their deepest shared position, and
        // each composed run is lifted through the enclosing congruences
        // once — when the chain leaves its subtree.
        var frames: std.ArrayListUnmanaged(Frame) = .empty;
        try frames.append(self.work, .{
            .prefix = &.{},
            .start_root = start_term,
            .start_expr = start_expr,
            .label = null,
        });
        if (start_expr != current_expr and
            !(try self.acuiAbsorbs(
                root_relation.sort_name,
                start_expr,
                current_expr,
            )))
        {
            frames.items[0].label = (try self.alignEmit(
                start_expr,
                current_expr,
                root_relation.sort_name,
            )) orelse return .failed;
        }
        var step_idx: usize = 0;
        while (step_idx < steps.len) {
            const step = steps[step_idx];
            const next = (try self.replaceAt(
                current,
                step.position,
                step.before,
                step.after,
            )) orelse return .failed;
            // A step the checker will re-derive on its own emits nothing;
            // frames are still folded down to its position first, so the
            // silent replacement happens inside the top frame's subtree
            // and later lifts pair spines whose gaps all normalize away.
            const absorbed = try self.stepAbsorbed(step);
            // Fold the frames the step's position has left behind.
            while (true) {
                const top = frames.items[frames.items.len - 1];
                const lcp = lcpLen(top.prefix, step.position);
                if (lcp == top.prefix.len) break;
                if (!try self.foldTop(&frames, lcp, current)) return .failed;
            }
            if (absorbed) {
                // A step on the top frame's own node replaces the node:
                // what its arguments are owed is written while it stands.
                const top = &frames.items[frames.items.len - 1];
                if (step.position.len == top.prefix.len and
                    !try self.settle(top, current)) return .failed;
                current = next;
                current_expr = (try self.termToExpr(next)) orelse {
                    return .failed;
                };
                step_idx += 1;
                continue;
            }
            // Open a frame at the step's position (shortened past
            // subterms whose sort has no joinable relation), or join in
            // place when it lands on the top frame itself.
            const top_len = frames.items[frames.items.len - 1].prefix.len;
            var open_len = step.position.len;
            var open_expr: ?ExprId = null;
            while (open_len > top_len) : (open_len -= 1) {
                open_expr = try self.frameStartExpr(
                    current,
                    step.position[0..open_len],
                );
                if (open_expr != null) break;
            }
            const step_label = (try self.emitStep(
                step,
                current,
                next,
                open_len,
            )) orelse return .failed;
            if (open_len > top_len) {
                try frames.append(self.work, .{
                    .prefix = step.position[0..open_len],
                    .start_root = current,
                    .start_expr = open_expr.?,
                    .label = step_label,
                });
            } else {
                const top = &frames.items[frames.items.len - 1];
                if (!try self.settle(top, current)) return .failed;
                if (!try self.joinAtFrame(top, step_label, next)) {
                    return .failed;
                }
            }
            current = next;
            current_expr = (try self.termToExpr(next)) orelse return .failed;
            step_idx += 1;
        }
        // Fold everything still open down into the root frame.
        while (frames.items.len > 1) {
            if (!try self.foldTop(&frames, 0, current)) return .failed;
        }
        if (!try self.settle(&frames.items[0], current)) return .failed;
        var chain_label = frames.items[0].label;
        if (current_expr != end_expr and
            !(try self.acuiAbsorbs(
                root_relation.sort_name,
                current_expr,
                end_expr,
            )))
        {
            const seam = (try self.alignEmit(
                current_expr,
                end_expr,
                root_relation.sort_name,
            )) orelse return .failed;
            if (chain_label) |prev| {
                chain_label = (try self.emitLine(
                    try self.relIds(root_relation, start_expr, end_expr),
                    root_relation.trans_id,
                    &.{ prev, seam },
                )) orelse return .failed;
            } else {
                chain_label = seam;
            }
        }
        return if (chain_label) |label|
            .{ .label = label }
        else
            .empty;
    }

    /// The fragment whose target line is `<rule> [refs...]`. Null when
    /// the checker does not take the target line so justified: the
    /// lines it cites each check, but may state their sides in another
    /// form than the target does.
    fn finish(
        self: *Lowerer,
        rule_id: u32,
        refs: []const Ref,
    ) !?Fragment {
        const goal = try self.inFrame(self.goal_expr);
        if (!try self.provesTarget(goal, rule_id, refs)) return null;
        return try self.fragmentBy(rule_id, refs);
    }

    /// Whether the checker takes a line stating `goal` by
    /// `<rule> [refs...]` after the lines written so far.
    fn provesTarget(
        self: *Lowerer,
        goal: ExprId,
        rule_id: u32,
        refs: []const Ref,
    ) !bool {
        const at = self.trial.mark();
        const scratch = try self.labels.next(self.work);
        const admitted = try self.trial.admit(.{
            .label = scratch,
            .assertion = goal,
            .by = try self.application(rule_id, refs),
        });
        if (admitted) self.trial.rewind(at, &.{scratch});
        return admitted;
    }

    /// The fragment: the lines `rule [refs...]` rests on, and that
    /// application in the marker's place, proving the target line as it
    /// is stated.
    fn fragmentBy(
        self: *Lowerer,
        rule_id: u32,
        refs: []const Ref,
    ) !Fragment {
        const kept = try self.keep(refs);
        return .{
            .lines = kept.lines,
            .by = .{ .application = try self.application(
                rule_id,
                try self.renamed(&kept.names, refs),
            ) },
        };
    }

    const Kept = struct {
        lines: []const tactic.NewLine,
        /// The label each kept line was written under, to its own.
        names: std.StringHashMapUnmanaged([]const u8),
    };

    /// The written lines `roots` rest on, in order and labelled afresh:
    /// a line nothing cites (a `refl` asked for and then not needed, a
    /// lift of a step that came to nothing) is left out.
    fn keep(self: *Lowerer, roots: []const Ref) !Kept {
        const lines = self.lines.items;
        var index: std.StringHashMapUnmanaged(usize) = .{};
        for (lines, 0..) |line, idx| try index.put(self.work, line.label, idx);
        const live = try self.work.alloc(bool, lines.len);
        @memset(live, false);
        for (roots) |root| {
            if (root != .line) continue;
            if (index.get(root.line.label)) |idx| live[idx] = true;
        }
        // A line cites only lines written before it.
        var idx = lines.len;
        while (idx > 0) {
            idx -= 1;
            if (!live[idx]) continue;
            for (self.drafts.items[idx].refs) |ref| {
                if (ref != .line) continue;
                if (index.get(ref.line.label)) |cited| live[cited] = true;
            }
        }
        var labels: ProofScript.FreshLabels = try .init(
            self.work,
            self.target_line.label,
            self.block_lines,
        );
        var kept: Kept = .{ .lines = &.{}, .names = .{} };
        var out: std.ArrayListUnmanaged(tactic.NewLine) = .empty;
        for (lines, 0..) |line, at| {
            if (!live[at]) continue;
            const label = try labels.next(self.work);
            try kept.names.put(self.work, line.label, label);
            const draft = self.drafts.items[at];
            try out.append(self.work, .{
                .label = label,
                .assertion = line.assertion,
                .by = try self.application(
                    draft.rule_id,
                    try self.renamed(&kept.names, draft.refs),
                ),
            });
        }
        kept.lines = out.items;
        // What the driver compares the two orientations by.
        self.lines_emitted = out.items.len;
        return kept;
    }

    fn renamed(
        self: *Lowerer,
        names: *const std.StringHashMapUnmanaged([]const u8),
        refs: []const Ref,
    ) ![]const Ref {
        const out = try self.work.dupe(Ref, refs);
        for (out) |*ref| {
            if (ref.* != .line) continue;
            const label = names.get(ref.line.label) orelse continue;
            ref.* = .{ .line = .{ .label = label, .span = no_span } };
        }
        return out;
    }
};

fn lcpLen(a: []const u32, b: []const u32) usize {
    const n = @min(a.len, b.len);
    var i: usize = 0;
    while (i < n and a[i] == b[i]) i += 1;
    return i;
}

fn termAt(
    term: *const egraph.Term,
    position: []const u32,
) ?*const egraph.Term {
    var current = term;
    for (position) |idx| {
        if (idx >= current.children.len) return null;
        current = current.children[idx] orelse return null;
    }
    return current;
}
