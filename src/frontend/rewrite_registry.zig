const std = @import("std");
const GlobalEnv = @import("./env.zig").GlobalEnv;
const RuleDecl = @import("./env.zig").RuleDecl;
const TemplateExpr = @import("./rules.zig").TemplateExpr;
const Containers = @import("./containers.zig");
const MathSpan = @import("./parse_recovery.zig").MathSpan;

/// A relation bundle defines an equivalence relation on a sort, with the
/// theorem names needed to compose conversion proofs.
pub const RelationBundle = struct {
    sort_name: []const u8,
    rel_term_name: []const u8,
    refl_name: []const u8,
    trans_name: []const u8,
    symm_name: []const u8,
    transport_name: []const u8,
    /// The `@relation` annotation, for `firstUndeclaredLaw`.
    annotation_span: ?MathSpan = null,
    /// Resolved lazily from names.
    rel_term_id: ?u32 = null,
    refl_id: ?u32 = null,
    trans_id: ?u32 = null,
    symm_id: ?u32 = null,
    transport_id: ?u32 = null,
};

/// Resolved relation with all IDs known.
pub const ResolvedRelation = struct {
    /// The operand sort the relation equates.
    sort_name: []const u8,
    rel_term_id: u32,
    refl_id: u32,
    trans_id: u32,
    symm_id: u32,
    transport_id: ?u32,
};

/// A rewrite rule: lhs ~ rhs, indexed by the head term_id of lhs.
pub const RewriteRule = struct {
    rule_id: u32,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
    num_binders: usize,
    head_term_id: u32,
};

/// A special alpha-renaming rule used only by freshening.
pub const AlphaRule = struct {
    rule_id: u32,
    lhs: TemplateExpr,
    rhs: TemplateExpr,
    num_binders: usize,
    head_term_id: u32,
    old_idx: usize,
    new_idx: usize,
};

/// A congruence rule for a specific head term.
pub const CongruenceRule = struct {
    rule_id: u32,
    head_term_id: u32,
    num_binders: usize,
};

const UnitRule = struct {
    rule_id: u32,
    reversed: bool,
};

pub const StructuralCombiner = struct {
    unit_term_name: []const u8,
    assoc_name: []const u8,
    comm_name: ?[]const u8,
    idem_name: ?[]const u8,
    /// The `@acui` annotation, for `firstUndeclaredLaw`.
    annotation_span: ?MathSpan = null,
    unit_term_id: ?u32 = null,
    assoc_id: ?u32 = null,
    comm_id: ?u32 = null,
    idem_id: ?u32 = null,
    /// The unit laws, found as rules are declared (`noteUnitLaw`): a rule
    /// declared after a use is still found, and one the checker could not
    /// cite (a hypothesis, a bound binder) never is.
    left_unit_rule: ?UnitRule = null,
    right_unit_rule: ?UnitRule = null,

    /// Whether the unit laws let a proof remove the unit from either end of
    /// a bag, the one from the other side by commutativity.
    pub fn removesUnit(self: StructuralCombiner) bool {
        const left = self.left_unit_rule != null;
        const right = self.right_unit_rule != null;
        const comm = self.comm_name != null;
        return (left or (comm and right)) and (right or (comm and left));
    }
};

pub const ResolvedStructuralCombiner = struct {
    head_term_id: u32,
    unit_term_id: u32,
    assoc_id: u32,
    comm_id: ?u32,
    idem_id: ?u32,
    left_unit_rule_id: ?u32,
    left_unit_rule_reversed: bool,
    right_unit_rule_id: ?u32,
    right_unit_rule_reversed: bool,

    pub fn supportsLeftUnit(self: ResolvedStructuralCombiner) bool {
        return self.left_unit_rule_id != null or
            (self.comm_id != null and self.right_unit_rule_id != null);
    }

    pub fn supportsRightUnit(self: ResolvedStructuralCombiner) bool {
        return self.right_unit_rule_id != null or
            (self.comm_id != null and self.left_unit_rule_id != null);
    }
};

pub const RewriteRegistry = struct {
    allocator: std.mem.Allocator,
    /// Relation bundles keyed by sort name.
    relations: std.StringHashMap(RelationBundle),
    /// Rewrite rules indexed by LHS head term_id.
    rewrites_by_head: std.AutoHashMap(
        u32,
        std.ArrayListUnmanaged(RewriteRule),
    ),
    /// Alpha rules indexed by LHS head term_id.
    alpha_by_head: std.AutoHashMap(
        u32,
        std.ArrayListUnmanaged(AlphaRule),
    ),
    /// Congruence rules by head term_id.
    congr_by_head: std.AutoHashMap(u32, CongruenceRule),
    /// Fallback rules by rule_id.
    fallbacks: std.AutoHashMap(u32, u32),
    /// ACUI structural metadata by combiner head term_id.
    acui_by_head: std.AutoHashMap(u32, StructuralCombiner),

    pub fn init(allocator: std.mem.Allocator) RewriteRegistry {
        return .{
            .allocator = allocator,
            .relations = std.StringHashMap(RelationBundle).init(allocator),
            .rewrites_by_head = std.AutoHashMap(
                u32,
                std.ArrayListUnmanaged(RewriteRule),
            ).init(allocator),
            .alpha_by_head = std.AutoHashMap(
                u32,
                std.ArrayListUnmanaged(AlphaRule),
            ).init(allocator),
            .congr_by_head = std.AutoHashMap(u32, CongruenceRule).init(
                allocator,
            ),
            .fallbacks = std.AutoHashMap(u32, u32).init(allocator),
            .acui_by_head = std.AutoHashMap(u32, StructuralCombiner).init(
                allocator,
            ),
        };
    }

    /// How `clone` treats one field. Every field must be classified here:
    /// `clone` iterates the struct's fields and refuses to compile for a
    /// field the table does not list, so adding a collection to the
    /// registry cannot silently leave it out of recovery snapshots.
    const CloneKind = enum {
        /// The clone's owning allocator (the `allocator` argument).
        owner,
        /// A managed hash map of plain values, copied entry by entry.
        map,
        /// A managed hash map whose values are `ArrayListUnmanaged`s; each
        /// list is copied so later appends stay private to one side.
        list_map,
    };

    const clone_kinds = std.StaticStringMap(CloneKind).initComptime(.{
        .{ "allocator", .owner },
        .{ "relations", .map },
        .{ "rewrites_by_head", .list_map },
        .{ "alpha_by_head", .list_map },
        .{ "congr_by_head", .map },
        .{ "fallbacks", .map },
        .{ "acui_by_head", .map },
    });

    /// An independent copy of every collection, for recovery snapshots: the
    /// pipeline captures one before a declaration and reinstates it when
    /// the declaration fails, discarding whatever the declaration
    /// registered. Containers are copied; the rule payloads they hold
    /// (templates, names) are borrowed arena data that no path mutates, so
    /// both registries share them.
    pub fn clone(
        self: *const RewriteRegistry,
        allocator: std.mem.Allocator,
    ) !RewriteRegistry {
        var out: RewriteRegistry = undefined;
        inline for (comptime std.meta.fieldNames(RewriteRegistry)) |field_name| {
            const kind = comptime clone_kinds.get(field_name) orelse
                @compileError("RewriteRegistry.clone: classify field '" ++
                    field_name ++ "' in clone_kinds");
            const src = &@field(self, field_name);
            @field(out, field_name) = switch (kind) {
                .owner => allocator,
                .map => try Containers.cloneManagedMap(allocator, src),
                .list_map => try Containers.cloneManagedListMap(
                    allocator,
                    src,
                ),
            };
        }
        return out;
    }

    /// `spans` holds each annotation's span, or is empty where there are
    /// none (a proof-local item's annotations).
    pub fn processAnnotations(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        stmt_name: []const u8,
        annotations: []const []const u8,
        spans: []const MathSpan,
    ) !void {
        for (annotations, 0..) |ann, idx| {
            const span = if (idx < spans.len) spans[idx] else null;
            try self.processOneAnnotation(env, stmt_name, ann, span);
        }
    }

    fn processOneAnnotation(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        stmt_name: []const u8,
        annotation: []const u8,
        span: ?MathSpan,
    ) !void {
        var iter = std.mem.tokenizeAny(u8, annotation, " \t");
        const word = iter.next() orelse return;
        if (!std.mem.startsWith(u8, word, "@")) return;
        const directive = std.meta.stringToEnum(Directive, word[1..]) orelse return;
        switch (directive) {
            .relation => try self.processRelation(env, &iter, span),
            .rewrite => try self.processRewrite(env, stmt_name, &iter),
            .alpha => try self.processAlpha(env, stmt_name, &iter),
            .congr => try self.processCongr(env, stmt_name),
            .fallback => try self.processFallback(env, stmt_name, &iter),
            .acui => try self.processAcui(env, stmt_name, &iter, span),
        }
    }

    /// The annotations the registry reads, each `@` plus its tag name.
    /// `compiler/metadata.zig` checks at comptime that each is in its
    /// annotation table.
    pub const Directive = enum {
        relation,
        rewrite,
        alpha,
        congr,
        fallback,
        acui,
    };

    fn processRelation(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        iter: *std.mem.TokenIterator(u8, .any),
        span: ?MathSpan,
    ) !void {
        const sort_name = iter.next() orelse return;
        const rel_term = iter.next() orelse return;
        const refl = iter.next() orelse return;
        const trans = iter.next() orelse return;
        const symm = iter.next() orelse return;
        const transport = iter.next() orelse return;
        // Every rule already checked against the sort's relation was
        // checked against that one; a second bundle would be cited for
        // them unchecked.
        if (self.relations.contains(sort_name)) {
            return error.DuplicateRelationForSort;
        }

        const bundle: RelationBundle = .{
            .sort_name = sort_name,
            .rel_term_name = rel_term,
            .refl_name = refl,
            .trans_name = trans,
            .symm_name = symm,
            .transport_name = transport,
            .annotation_span = span,
        };
        // Members usually follow the annotation and are checked as they
        // are declared (`checkDeclaredMember`); these are the ones already
        // in scope, along with the laws of the sort's `@acui` combiners,
        // which relate by this relation.
        for (env.rules.items) |*rule| {
            try checkRelationMember(env, &bundle, rule);
        }
        if (env.term_names.get(rel_term)) |rel| {
            var combiners = self.acui_by_head.iterator();
            while (combiners.next()) |entry| {
                const head = entry.key_ptr.*;
                const head_sort = env.terms.items[head].ret_sort_name;
                if (!std.mem.eql(u8, head_sort, sort_name)) continue;
                for (env.rules.items, 0..) |*rule, rule_id| {
                    try checkAcuiLaw(env, head, entry.value_ptr, rel, rule);
                    try noteUnitLaw(env, head, entry.value_ptr, rel, @intCast(rule_id));
                }
            }
        }
        try self.relations.put(sort_name, bundle);
    }

    /// Check a newly declared rule against every `@relation` and `@acui`
    /// annotation that names it. Proof emission instantiates these laws
    /// positionally, so a law of any other shape compiles to proofs the
    /// verifier rejects. Run before the rule's own annotations; a rule
    /// annotated with its own bundle is checked by `processRelation`. An
    /// `@acui` law is checked once its sort has a `@relation` (emission
    /// cannot use the combiner before then; search reads only law names).
    /// A rule of unit-law shape is recorded as its combiner's unit law.
    pub fn checkDeclaredMember(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        rule_id: u32,
    ) !void {
        const rule = &env.rules.items[rule_id];
        var relations = self.relations.valueIterator();
        while (relations.next()) |bundle| {
            try checkRelationMember(env, bundle, rule);
        }
        // Every check runs before a unit law is noted, so a rejected rule
        // leaves the registry as it was: a declaration without directives
        // is registered without a recovery snapshot.
        var combiners = self.acui_by_head.iterator();
        while (combiners.next()) |entry| {
            const head = entry.key_ptr.*;
            const sort_name = env.terms.items[head].ret_sort_name;
            const rel = self.relationTermIdForSort(env, sort_name) orelse continue;
            try checkAcuiLaw(env, head, entry.value_ptr, rel, rule);
            var noted = entry.value_ptr.*;
            try noteUnitLaw(env, head, &noted, rel, rule_id);
        }
        combiners = self.acui_by_head.iterator();
        while (combiners.next()) |entry| {
            const head = entry.key_ptr.*;
            const sort_name = env.terms.items[head].ret_sort_name;
            const rel = self.relationTermIdForSort(env, sort_name) orelse continue;
            // The same note succeeded on a copy of these slots just now.
            noteUnitLaw(env, head, entry.value_ptr, rel, rule_id) catch unreachable;
        }
    }

    pub const UndeclaredLaw = struct {
        name: []const u8,
        annotation_span: ?MathSpan,
    };

    /// A name a `@relation` or `@acui` annotation gives that, once every
    /// statement is in, declares nothing: a relation term that is no term,
    /// or a law that is no rule. Laws may follow their annotation, so this
    /// is only known at the end; until then the law is simply unavailable.
    /// The earliest annotation's first such name; null when every name is
    /// declared.
    pub fn firstUndeclaredLaw(
        self: *const RewriteRegistry,
        env: *const GlobalEnv,
    ) ?UndeclaredLaw {
        var first: ?UndeclaredLaw = null;
        var relations = self.relations.valueIterator();
        while (relations.next()) |bundle| {
            const missing = if (env.term_names.get(bundle.rel_term_name) == null)
                bundle.rel_term_name
            else
                firstUndeclaredRule(env, &.{
                    bundle.refl_name,
                    bundle.trans_name,
                    bundle.symm_name,
                    bundle.transport_name,
                }) orelse continue;
            first = earlierLaw(first, .{ .name = missing, .annotation_span = bundle.annotation_span });
        }
        var combiners = self.acui_by_head.valueIterator();
        while (combiners.next()) |combiner| {
            const missing = firstUndeclaredRule(env, &.{
                combiner.assoc_name,
                combiner.comm_name orelse "_",
                combiner.idem_name orelse "_",
            }) orelse continue;
            first = earlierLaw(first, .{ .name = missing, .annotation_span = combiner.annotation_span });
        }
        return first;
    }

    /// True when `term_id` is the registered `@relation` term for the
    /// sort it relates.
    /// Whether `term_id` is the relation of its arguments' sort.
    pub fn isRelationTerm(
        self: *const RewriteRegistry,
        env: *const GlobalEnv,
        term_id: u32,
    ) bool {
        if (term_id >= env.terms.items.len) return false;
        const term = &env.terms.items[term_id];
        if (!term.available or term.args.len != 2) return false;
        return self.relationTermIdForSort(env, term.args[0].sort_name) ==
            term_id;
    }

    fn relationTermIdForSort(
        self: *const RewriteRegistry,
        env: *const GlobalEnv,
        sort_name: []const u8,
    ) ?u32 {
        const relation = self.getRelationForSort(sort_name) orelse return null;
        return env.term_names.get(relation.rel_term_name);
    }

    fn processRewrite(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        stmt_name: []const u8,
        iter: *std.mem.TokenIterator(u8, .any),
    ) !void {
        _ = iter;
        const rule_id = env.getRuleId(stmt_name) orelse return;
        const rule = &env.rules.items[rule_id];

        // Normalization cites the rule as a bare `rel(lhs, rhs)` step: no
        // premises to discharge, and `rel` the registered relation term
        // its lines are composed with.
        if (rule.hyps.len != 0) return error.RewriteRuleHasHypotheses;
        const app = switch (rule.concl) {
            .app => |app| app,
            .binder => return error.RewriteConclusionNotRelation,
        };
        if (app.args.len != 2 or !self.isRelationTerm(env, app.term_id)) {
            return error.RewriteConclusionNotRelation;
        }
        const lhs = app.args[0];
        const rhs = app.args[1];
        // Rewrites are indexed by their left side's head; a bare variable
        // would match everything and is never tried.
        const head_id = getHeadTermId(lhs) orelse return error.RewriteBareLhs;

        const gop = try self.rewrites_by_head.getOrPut(head_id);
        if (!gop.found_existing) {
            gop.value_ptr.* = .empty;
        }
        try gop.value_ptr.append(self.allocator, .{
            .rule_id = rule_id,
            .lhs = lhs,
            .rhs = rhs,
            .num_binders = rule.args.len,
            .head_term_id = head_id,
        });
    }

    fn processAlpha(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        stmt_name: []const u8,
        iter: *std.mem.TokenIterator(u8, .any),
    ) !void {
        const rule_id = env.getRuleId(stmt_name) orelse return;
        const rule = &env.rules.items[rule_id];

        const old_name = iter.next() orelse return error.InvalidAlphaAnnotation;
        const new_name = iter.next() orelse return error.InvalidAlphaAnnotation;
        if (iter.next() != null) return error.InvalidAlphaAnnotation;

        if (rule.hyps.len != 0) {
            return error.AlphaRuleHasHypotheses;
        }

        const old_idx = findRuleArgIndex(rule, old_name) orelse {
            return error.UnknownAlphaBinder;
        };
        const new_idx = findRuleArgIndex(rule, new_name) orelse {
            return error.UnknownAlphaBinder;
        };
        if (!rule.args[old_idx].bound or !rule.args[new_idx].bound) {
            return error.AlphaRequiresBoundBinders;
        }
        if (!std.mem.eql(
            u8,
            rule.args[old_idx].sort_name,
            rule.args[new_idx].sort_name,
        )) {
            return error.AlphaSortMismatch;
        }

        switch (rule.concl) {
            .app => |app| {
                // Freshening cites the rule as a `rel(lhs, rhs)` step of
                // the operand sort's registered relation, as `@rewrite`.
                if (app.args.len != 2 or !self.isRelationTerm(env, app.term_id)) {
                    return error.AlphaConclusionMustBeBinaryRelation;
                }
                const lhs = app.args[0];
                const rhs = app.args[1];
                const head_id = getHeadTermId(lhs) orelse {
                    return error.AlphaConclusionUnsupported;
                };

                const gop = try self.alpha_by_head.getOrPut(head_id);
                if (!gop.found_existing) {
                    gop.value_ptr.* = .empty;
                }
                try gop.value_ptr.append(self.allocator, .{
                    .rule_id = rule_id,
                    .lhs = lhs,
                    .rhs = rhs,
                    .num_binders = rule.args.len,
                    .head_term_id = head_id,
                    .old_idx = old_idx,
                    .new_idx = new_idx,
                });
            },
            else => return error.AlphaConclusionMustBeBinaryRelation,
        }
    }

    fn processCongr(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        stmt_name: []const u8,
    ) !void {
        const rule_id = env.getRuleId(stmt_name) orelse return;
        const rule = &env.rules.items[rule_id];
        const app = switch (rule.concl) {
            .app => |value| value,
            else => return error.InvalidCongruenceAnnotation,
        };
        if (app.args.len != 2) return error.InvalidCongruenceAnnotation;

        const head_id = try self.validateCongrRule(
            env,
            rule,
            app.args[0],
            app.args[1],
        );
        try self.validateCongrRelation(env, head_id, app.term_id);
        try self.congr_by_head.put(head_id, .{
            .rule_id = rule_id,
            .head_term_id = head_id,
            .num_binders = rule.args.len,
        });
    }

    fn validateCongrRule(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        rule: *const RuleDecl,
        lhs: TemplateExpr,
        rhs: TemplateExpr,
    ) !u32 {
        const lhs_app = switch (lhs) {
            .app => |value| value,
            else => return error.InvalidCongruenceAnnotation,
        };
        const rhs_app = switch (rhs) {
            .app => |value| value,
            else => return error.InvalidCongruenceAnnotation,
        };
        if (lhs_app.term_id != rhs_app.term_id) {
            return error.InvalidCongruenceAnnotation;
        }
        if (lhs_app.term_id >= env.terms.items.len) {
            return error.InvalidCongruenceAnnotation;
        }

        const term = &env.terms.items[lhs_app.term_id];
        if (!term.available) return error.InvalidCongruenceAnnotation;
        if (lhs_app.args.len != term.args.len or
            rhs_app.args.len != term.args.len)
        {
            return error.InvalidCongruenceAnnotation;
        }

        var binder_idx: usize = 0;
        var hyp_idx: usize = 0;
        for (term.args, lhs_app.args, rhs_app.args) |
            term_arg,
            lhs_arg,
            rhs_arg,
        | {
            try expectRuleArgCompatible(
                rule,
                binder_idx,
                term_arg,
                term_arg.bound,
            );

            if (term_arg.bound) {
                if (!isBinder(lhs_arg, binder_idx) or
                    !isBinder(rhs_arg, binder_idx))
                {
                    return error.CongruenceBinderOrderMismatch;
                }
                binder_idx += 1;
                continue;
            }

            const old_idx = binder_idx;
            const new_idx = binder_idx + 1;
            if (!isBinder(lhs_arg, old_idx) or !isBinder(rhs_arg, new_idx)) {
                return error.CongruenceBinderOrderMismatch;
            }
            try expectRuleArgCompatible(rule, new_idx, term_arg, false);
            // Congruence lifts instantiate old/new with arbitrary child
            // terms, which may contain any bound atom the head term
            // permits at this position. The rule binders must admit those
            // dependencies, or every lift over such a child violates
            // disjointness. Bit k indexes the k'th bound arg in both
            // masks: the rule's bound binders are exactly the term's
            // bound args, in order (enforced by this loop).
            if (term_arg.deps & ~rule.args[old_idx].deps != 0 or
                term_arg.deps & ~rule.args[new_idx].deps != 0)
            {
                return error.CongruenceBinderMissingDeps;
            }
            try self.validateCongrHyp(
                env,
                rule,
                hyp_idx,
                term_arg.sort_name,
                old_idx,
                new_idx,
            );
            binder_idx += 2;
            hyp_idx += 1;
        }
        if (binder_idx != rule.args.len or hyp_idx != rule.hyps.len) {
            return error.InvalidCongruenceAnnotation;
        }

        return lhs_app.term_id;
    }

    fn validateCongrRelation(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        head_id: u32,
        rel_term_id: u32,
    ) !void {
        if (head_id >= env.terms.items.len) {
            return error.InvalidCongruenceAnnotation;
        }
        const term = &env.terms.items[head_id];
        const relation = self.getRelationForSort(term.ret_sort_name) orelse {
            return error.InvalidCongruenceAnnotation;
        };
        const expected_rel_term_id = env.term_names.get(
            relation.rel_term_name,
        ) orelse {
            return error.InvalidCongruenceAnnotation;
        };
        if (rel_term_id != expected_rel_term_id) {
            return error.InvalidCongruenceAnnotation;
        }
    }

    fn validateCongrHyp(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        rule: *const RuleDecl,
        hyp_idx: usize,
        sort_name: []const u8,
        old_idx: usize,
        new_idx: usize,
    ) !void {
        if (hyp_idx >= rule.hyps.len) {
            return error.InvalidCongruenceAnnotation;
        }
        const hyp_app = switch (rule.hyps[hyp_idx]) {
            .app => |value| value,
            else => return error.InvalidCongruenceAnnotation,
        };
        if (hyp_app.args.len != 2) return error.InvalidCongruenceAnnotation;
        if (!isBinder(hyp_app.args[0], old_idx) or
            !isBinder(hyp_app.args[1], new_idx))
        {
            return error.CongruenceBinderOrderMismatch;
        }

        const relation = self.getRelationForSort(sort_name) orelse {
            return error.InvalidCongruenceAnnotation;
        };
        const rel_term_id = env.term_names.get(relation.rel_term_name) orelse {
            return error.InvalidCongruenceAnnotation;
        };
        if (hyp_app.term_id != rel_term_id) {
            return error.InvalidCongruenceAnnotation;
        }
    }

    fn processFallback(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        stmt_name: []const u8,
        iter: *std.mem.TokenIterator(u8, .any),
    ) !void {
        const rule_id = env.getRuleId(stmt_name) orelse return;
        if (self.fallbacks.contains(rule_id)) {
            return error.DuplicateFallbackAnnotation;
        }
        const target_name = iter.next() orelse {
            return error.InvalidFallbackAnnotation;
        };
        if (iter.next() != null) {
            return error.InvalidFallbackAnnotation;
        }
        const target_id = env.getRuleId(target_name) orelse {
            return error.UnknownFallbackRule;
        };
        try self.fallbacks.put(rule_id, target_id);
    }

    fn processAcui(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        stmt_name: []const u8,
        iter: *std.mem.TokenIterator(u8, .any),
        span: ?MathSpan,
    ) !void {
        const head_term_id = env.term_names.get(stmt_name) orelse return;

        const assoc_name = iter.next() orelse return;
        const comm_tok = iter.next() orelse return;
        const unit_term_name = iter.next() orelse return;
        const idem_tok = iter.next();

        const comm_name = if (!std.mem.eql(u8, comm_tok, "_"))
            comm_tok
        else
            null;
        const idem_name = if (idem_tok) |tok|
            if (!std.mem.eql(u8, tok, "_")) tok else null
        else
            null;

        // Bags flatten and rebuild `f(a, b)` over one sort, padding with
        // the unit constant; anything else recurses without end or emits
        // ill-sorted lines.
        const head = &env.terms.items[head_term_id];
        if (head.args.len != 2) return error.AcuiCombinerShape;
        for (head.args) |arg| {
            if (arg.bound or !std.mem.eql(u8, arg.sort_name, head.ret_sort_name)) {
                return error.AcuiCombinerShape;
            }
        }
        const unit_id = env.term_names.get(unit_term_name) orelse {
            return error.AcuiUnitShape;
        };
        const unit = &env.terms.items[unit_id];
        if (!unit.available or unit.args.len != 0 or
            !std.mem.eql(u8, unit.ret_sort_name, head.ret_sort_name))
        {
            return error.AcuiUnitShape;
        }

        var combiner: StructuralCombiner = .{
            .unit_term_name = unit_term_name,
            .assoc_name = assoc_name,
            .comm_name = comm_name,
            .idem_name = idem_name,
            .annotation_span = span,
        };
        if (self.relationTermIdForSort(env, head.ret_sort_name)) |rel| {
            for (env.rules.items, 0..) |*rule, rule_id| {
                try checkAcuiLaw(env, head_term_id, &combiner, rel, rule);
                try noteUnitLaw(env, head_term_id, &combiner, rel, @intCast(rule_id));
            }
        }
        try self.acui_by_head.put(head_term_id, combiner);
    }

    pub fn getRelationForSort(
        self: *const RewriteRegistry,
        sort_name: []const u8,
    ) ?*const RelationBundle {
        return if (self.relations.getPtr(sort_name)) |ptr| ptr else null;
    }

    pub fn getFallbackRule(
        self: *const RewriteRegistry,
        rule_id: u32,
    ) ?u32 {
        return self.fallbacks.get(rule_id);
    }

    /// True if `rule_id` is the *transport* rule of some `@relation` bundle
    /// (e.g. `mpbi`: `a ↔ b, a ⊢ b`). A transport rule has a bare-binder
    /// conclusion, so backward it matches every goal — yet it is a
    /// rewrite/congruence tool reached through the relation machinery, never a
    /// hand-applied backward proof step. Backward search therefore screens it
    /// from candidacy on *all* paths (`core/catalog.zig`, `apply.zig`); this is a
    /// deliberately different policy from the `@abstract` screen, which is
    /// generation-only, because a transport is useless backward in every mode.
    ///
    /// Keyed on the resolved transport *rule id*, not the source name, so a name
    /// collision can never screen the wrong rule; the id resolves lazily and
    /// caches into the bundle, mirroring `resolveRelation` (an as-yet-undefined
    /// transport name simply isn't screened until it resolves). The cheap
    /// `concl != .binder` early-out keeps the (tiny) relation scan off rules that
    /// cannot be a transport. A plain modus-ponens axiom (`ax_mp`/`mp`) shares
    /// the bare-conclusion shape but is NOT a relation member, so it is never
    /// screened (it stays load-bearing in Hilbert-style proofs).
    pub fn isRelationTransport(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        rule_id: u32,
    ) bool {
        if (env.rules.items[rule_id].concl != .binder) return false;
        var it = self.relations.valueIterator();
        while (it.next()) |bundle| {
            if (std.mem.eql(u8, bundle.transport_name, "_")) continue;
            if (bundle.transport_id == null) {
                bundle.transport_id = env.getRuleId(bundle.transport_name);
            }
            if (bundle.transport_id) |tid| {
                if (tid == rule_id) return true;
            }
        }
        return false;
    }

    pub fn resolveRelation(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        sort_name: []const u8,
    ) ?ResolvedRelation {
        const bundle = self.relations.getPtr(sort_name) orelse return null;

        if (bundle.rel_term_id == null) {
            bundle.rel_term_id = env.term_names.get(bundle.rel_term_name);
        }
        if (bundle.refl_id == null) {
            bundle.refl_id = env.getRuleId(bundle.refl_name);
        }
        if (bundle.trans_id == null) {
            bundle.trans_id = env.getRuleId(bundle.trans_name);
        }
        if (bundle.symm_id == null) {
            bundle.symm_id = env.getRuleId(bundle.symm_name);
        }
        const has_transport = !std.mem.eql(u8, bundle.transport_name, "_");
        if (has_transport and bundle.transport_id == null) {
            bundle.transport_id = env.getRuleId(bundle.transport_name);
        }

        const resolved = ResolvedRelation{
            .sort_name = bundle.sort_name,
            .rel_term_id = bundle.rel_term_id orelse return null,
            .refl_id = bundle.refl_id orelse return null,
            .trans_id = bundle.trans_id orelse return null,
            .symm_id = bundle.symm_id orelse return null,
            .transport_id = if (has_transport)
                (bundle.transport_id orelse return null)
            else
                null,
        };
        return resolved;
    }

    pub fn hasRewriteRules(self: *const RewriteRegistry) bool {
        return self.rewrites_by_head.count() != 0;
    }

    pub fn getRewriteRules(
        self: *const RewriteRegistry,
        head_term_id: u32,
    ) []const RewriteRule {
        if (self.rewrites_by_head.get(head_term_id)) |list| {
            return list.items;
        }
        return &.{};
    }

    pub fn getAlphaRules(
        self: *const RewriteRegistry,
        head_term_id: u32,
    ) []const AlphaRule {
        if (self.alpha_by_head.get(head_term_id)) |list| {
            return list.items;
        }
        return &.{};
    }

    pub fn getCongruenceRule(
        self: *const RewriteRegistry,
        head_term_id: u32,
    ) ?CongruenceRule {
        return self.congr_by_head.get(head_term_id);
    }

    pub fn hasStructuralCombiner(
        self: *const RewriteRegistry,
        head_term_id: u32,
    ) bool {
        return self.acui_by_head.contains(head_term_id);
    }

    pub fn hasStructuralCombiners(self: *const RewriteRegistry) bool {
        return self.acui_by_head.count() != 0;
    }

    pub fn resolveStructuralCombinerForSort(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        sort_name: []const u8,
    ) anyerror!?ResolvedStructuralCombiner {
        var found_head: ?u32 = null;
        var it = self.acui_by_head.iterator();
        while (it.next()) |entry| {
            const head_term_id = entry.key_ptr.*;
            if (head_term_id >= env.terms.items.len) continue;
            const term = &env.terms.items[head_term_id];
            if (!std.mem.eql(u8, term.ret_sort_name, sort_name)) continue;
            if (found_head) |existing| {
                if (existing != head_term_id) return null;
                continue;
            }
            found_head = head_term_id;
        }
        return if (found_head) |head_term_id|
            try self.resolveStructuralCombiner(env, head_term_id)
        else
            null;
    }

    pub fn resolveStructuralCombiner(
        self: *RewriteRegistry,
        env: *const GlobalEnv,
        head_term_id: u32,
    ) anyerror!?ResolvedStructuralCombiner {
        const combiner = self.acui_by_head.getPtr(head_term_id) orelse return null;
        const term_decl = if (head_term_id < env.terms.items.len)
            &env.terms.items[head_term_id]
        else
            return null;
        if (self.resolveRelation(env, term_decl.ret_sort_name) == null) {
            return null;
        }

        if (combiner.unit_term_id == null) {
            combiner.unit_term_id = env.term_names.get(combiner.unit_term_name);
        }
        if (combiner.assoc_id == null) {
            combiner.assoc_id = env.getRuleId(combiner.assoc_name);
        }
        if (combiner.comm_id == null and combiner.comm_name != null) {
            combiner.comm_id = env.getRuleId(combiner.comm_name.?);
        }
        if (combiner.idem_id == null and combiner.idem_name != null) {
            combiner.idem_id = env.getRuleId(combiner.idem_name.?);
        }

        return .{
            .head_term_id = head_term_id,
            .unit_term_id = combiner.unit_term_id orelse return null,
            .assoc_id = combiner.assoc_id orelse return null,
            .comm_id = combiner.comm_id,
            .idem_id = combiner.idem_id,
            .left_unit_rule_id = if (combiner.left_unit_rule) |rule|
                rule.rule_id
            else
                null,
            .left_unit_rule_reversed = if (combiner.left_unit_rule) |rule|
                rule.reversed
            else
                false,
            .right_unit_rule_id = if (combiner.right_unit_rule) |rule|
                rule.rule_id
            else
                null,
            .right_unit_rule_reversed = if (combiner.right_unit_rule) |rule|
                rule.reversed
            else
                false,
        };
    }
};

/// Record `rule_id` as a unit law of combiner `f` (unit `e`, relation
/// `rel`) when it has the shape normalization cites one at: one regular
/// binder, no hypotheses, and `rel (f e a) a` (left) or `rel (f a e) a`
/// (right), either side first. A second law for the same side is
/// `AmbiguousStructuralUnitRule`, reported at its declaration.
fn noteUnitLaw(
    env: *const GlobalEnv,
    f: u32,
    combiner: *StructuralCombiner,
    rel: u32,
    rule_id: u32,
) !void {
    const unit = env.term_names.get(combiner.unit_term_name) orelse return;
    const rule = &env.rules.items[rule_id];
    const sort_name = env.terms.items[f].ret_sort_name;
    const a: TemplateExpr = .{ .binder = 0 };
    const e: TemplateExpr = .{ .app = .{ .term_id = unit, .args = &.{} } };
    const ea = [_]TemplateExpr{ e, a };
    const ae = [_]TemplateExpr{ a, e };
    const sides = [_]struct { combined: TemplateExpr, slot: *?UnitRule }{
        .{ .combined = binaryApp(f, &ea), .slot = &combiner.left_unit_rule },
        .{ .combined = binaryApp(f, &ae), .slot = &combiner.right_unit_rule },
    };
    for (sides) |side| {
        const direct = [_]TemplateExpr{ side.combined, a };
        const reversed = [_]TemplateExpr{ a, side.combined };
        const is_reversed = if (lawShapeOk(rule, sort_name, 1, &.{}, binaryApp(rel, &direct)))
            false
        else if (lawShapeOk(rule, sort_name, 1, &.{}, binaryApp(rel, &reversed)))
            true
        else
            continue;
        if (side.slot.*) |existing| {
            if (existing.rule_id == rule_id) continue;
            return error.AmbiguousStructuralUnitRule;
        }
        side.slot.* = .{ .rule_id = rule_id, .reversed = is_reversed };
    }
}

const RelationRole = enum { refl, trans, symm, transport };

const AcuiLaw = enum { assoc, comm, idem };

/// The first of `names` that names no rule; `_` stands for no law.
fn firstUndeclaredRule(env: *const GlobalEnv, names: []const []const u8) ?[]const u8 {
    for (names) |name| {
        if (std.mem.eql(u8, name, "_")) continue;
        if (env.getRuleId(name) == null) return name;
    }
    return null;
}

/// Whichever of two undeclared laws is named earlier in the source; one
/// without a span (a proof-local item's annotation) comes last.
fn earlierLaw(
    current: ?RewriteRegistry.UndeclaredLaw,
    candidate: RewriteRegistry.UndeclaredLaw,
) RewriteRegistry.UndeclaredLaw {
    const kept = current orelse return candidate;
    const kept_span = kept.annotation_span orelse return candidate;
    const candidate_span = candidate.annotation_span orelse return kept;
    return if (candidate_span.start < kept_span.start) candidate else kept;
}

/// Check `rule` against each role of `bundle` it is named as.
fn checkRelationMember(
    env: *const GlobalEnv,
    bundle: *const RelationBundle,
    rule: *const RuleDecl,
) !void {
    const roles = [_]struct { name: []const u8, role: RelationRole }{
        .{ .name = bundle.refl_name, .role = .refl },
        .{ .name = bundle.trans_name, .role = .trans },
        .{ .name = bundle.symm_name, .role = .symm },
        .{ .name = bundle.transport_name, .role = .transport },
    };
    for (roles) |entry| {
        if (!std.mem.eql(u8, entry.name, rule.name)) continue;
        const rel = env.term_names.get(bundle.rel_term_name);
        if (rel == null or
            !relationLawShapeOk(rule, bundle.sort_name, rel.?, entry.role))
        {
            return switch (entry.role) {
                .refl => error.RelationReflShape,
                .trans => error.RelationTransShape,
                .symm => error.RelationSymmShape,
                .transport => error.RelationTransportShape,
            };
        }
    }
}

/// Check `rule` against each law of `combiner` (headed by `head_term_id`)
/// it is named as, with `rel` the relation term of the combiner's sort.
fn checkAcuiLaw(
    env: *const GlobalEnv,
    head_term_id: u32,
    combiner: *const StructuralCombiner,
    rel: u32,
    rule: *const RuleDecl,
) !void {
    const laws = [_]struct { name: ?[]const u8, law: AcuiLaw }{
        .{ .name = combiner.assoc_name, .law = .assoc },
        .{ .name = combiner.comm_name, .law = .comm },
        .{ .name = combiner.idem_name, .law = .idem },
    };
    const sort_name = env.terms.items[head_term_id].ret_sort_name;
    for (laws) |entry| {
        const name = entry.name orelse continue;
        if (!std.mem.eql(u8, name, rule.name)) continue;
        if (!acuiLawShapeOk(rule, sort_name, rel, head_term_id, entry.law)) {
            return switch (entry.law) {
                .assoc => error.AcuiAssocShape,
                .comm => error.AcuiCommShape,
                .idem => error.AcuiIdemShape,
            };
        }
    }
}

/// The shapes `normalizer/proof_emit.zig` and the conversion lowerer cite
/// relation laws at, binders in this order:
/// refl `(a): rel a a`, trans `(a b c): rel a b > rel b c > rel a c`,
/// symm `(a b): rel a b > rel b a`, transport `(a b): rel a b > a > b`.
fn relationLawShapeOk(
    rule: *const RuleDecl,
    sort_name: []const u8,
    rel: u32,
    role: RelationRole,
) bool {
    const a: TemplateExpr = .{ .binder = 0 };
    const b: TemplateExpr = .{ .binder = 1 };
    const c: TemplateExpr = .{ .binder = 2 };
    const aa = [_]TemplateExpr{ a, a };
    const ab = [_]TemplateExpr{ a, b };
    const ba = [_]TemplateExpr{ b, a };
    const bc = [_]TemplateExpr{ b, c };
    const ac = [_]TemplateExpr{ a, c };
    const rel_ab = binaryApp(rel, &ab);
    return switch (role) {
        .refl => lawShapeOk(rule, sort_name, 1, &.{}, binaryApp(rel, &aa)),
        .trans => lawShapeOk(
            rule,
            sort_name,
            3,
            &.{ rel_ab, binaryApp(rel, &bc) },
            binaryApp(rel, &ac),
        ),
        .symm => lawShapeOk(rule, sort_name, 2, &.{rel_ab}, binaryApp(rel, &ba)),
        .transport => lawShapeOk(rule, sort_name, 2, &.{ rel_ab, a }, b),
    };
}

/// The shapes `normalizer/proof_emit.zig` cites ACUI laws at, for
/// combiner `f`: assoc `(a b c): rel (f (f a b) c) (f a (f b c))`,
/// comm `(a b): rel (f a b) (f b a)`, idem `(a): rel (f a a) a`.
fn acuiLawShapeOk(
    rule: *const RuleDecl,
    sort_name: []const u8,
    rel: u32,
    f: u32,
    law: AcuiLaw,
) bool {
    const a: TemplateExpr = .{ .binder = 0 };
    const b: TemplateExpr = .{ .binder = 1 };
    const c: TemplateExpr = .{ .binder = 2 };
    const aa = [_]TemplateExpr{ a, a };
    const ab = [_]TemplateExpr{ a, b };
    const ba = [_]TemplateExpr{ b, a };
    const bc = [_]TemplateExpr{ b, c };
    switch (law) {
        .assoc => {
            const left = [_]TemplateExpr{ binaryApp(f, &ab), c };
            const right = [_]TemplateExpr{ a, binaryApp(f, &bc) };
            const sides = [_]TemplateExpr{
                binaryApp(f, &left),
                binaryApp(f, &right),
            };
            return lawShapeOk(rule, sort_name, 3, &.{}, binaryApp(rel, &sides));
        },
        .comm => {
            const sides = [_]TemplateExpr{ binaryApp(f, &ab), binaryApp(f, &ba) };
            return lawShapeOk(rule, sort_name, 2, &.{}, binaryApp(rel, &sides));
        },
        .idem => {
            const sides = [_]TemplateExpr{ binaryApp(f, &aa), a };
            return lawShapeOk(rule, sort_name, 1, &.{}, binaryApp(rel, &sides));
        },
    }
}

/// `rule` is exactly `binder_count` regular binders of `sort_name` with
/// these hypotheses and conclusion.
fn lawShapeOk(
    rule: *const RuleDecl,
    sort_name: []const u8,
    binder_count: usize,
    hyps: []const TemplateExpr,
    concl: TemplateExpr,
) bool {
    if (rule.args.len != binder_count or rule.hyps.len != hyps.len) return false;
    for (rule.args) |arg| {
        if (arg.bound or !std.mem.eql(u8, arg.sort_name, sort_name)) return false;
    }
    for (rule.hyps, hyps) |actual, expected| {
        if (!actual.eql(expected)) return false;
    }
    return rule.concl.eql(concl);
}

fn binaryApp(term_id: u32, args: *const [2]TemplateExpr) TemplateExpr {
    return .{ .app = .{ .term_id = term_id, .args = args } };
}

fn isBinder(template: TemplateExpr, expected_idx: usize) bool {
    return switch (template) {
        .binder => |idx| idx == expected_idx,
        else => false,
    };
}

fn expectRuleArgCompatible(
    rule: *const RuleDecl,
    binder_idx: usize,
    term_arg: anytype,
    expected_bound: bool,
) !void {
    if (binder_idx >= rule.args.len) return error.InvalidCongruenceAnnotation;
    const rule_arg = rule.args[binder_idx];
    if (rule_arg.bound != expected_bound) {
        return error.InvalidCongruenceAnnotation;
    }
    if (!std.mem.eql(u8, rule_arg.sort_name, term_arg.sort_name)) {
        return error.InvalidCongruenceAnnotation;
    }
}

fn getHeadTermId(template: TemplateExpr) ?u32 {
    return switch (template) {
        .app => |app| app.term_id,
        .binder => null,
    };
}

fn findRuleArgIndex(rule: *const RuleDecl, name: []const u8) ?usize {
    for (rule.arg_names, 0..) |arg_name, idx| {
        if (arg_name) |actual_name| {
            if (std.mem.eql(u8, actual_name, name)) return idx;
        }
    }
    return null;
}
