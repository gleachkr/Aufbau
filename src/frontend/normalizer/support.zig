const std = @import("std");
const ExprId = @import("../expr.zig").ExprId;
const ResolvedRelation = @import("../rewrite_registry.zig").ResolvedRelation;

/// The line index a proof-free normalizer reports for a step it would have
/// emitted. Non-null, so code that needs "some proof" of a step still sees
/// one; never an index into any line list.
pub const proof_free_line: usize = std.math.maxInt(usize);

/// Comptime-known: whether `self` (a normalizer pointer) has a proof sink.
pub inline fn emitsProofs(self: anytype) bool {
    const Engine = @typeInfo(@TypeOf(self)).pointer.child;
    return comptime @FieldType(Engine, "lines") != void;
}

/// Whether the theorem's memos of proof-free answers serve this engine: it
/// applies every law, and it has no scratch to note a clash in, and no
/// `all_provable` to note a step in, that an answer read from a memo no
/// longer meets.
pub fn sharesTheoremMemos(self: anytype) bool {
    if (emitsProofs(self)) return false;
    if (!self.rewrites or self.diag_scratch != null) return false;
    if (self.all_provable != null) return false;
    if (self.hidden_witness_provider != null) return false;
    self.theorem.assertDefOpsCacheIdentity(
        @intFromPtr(self.env),
        @intFromPtr(self.registry),
    );
    return true;
}

pub fn getExprSort(self: anytype, expr_id: ExprId) ?[]const u8 {
    const node = self.theorem.interner.node(expr_id);
    return switch (node.*) {
        .app => |app| if (app.term_id < self.env.terms.items.len)
            self.env.terms.items[app.term_id].ret_sort_name
        else
            null,
        .variable, .placeholder => self.theorem.currentLeafSortName(expr_id),
    };
}

pub fn resolveRelationForExpr(
    self: anytype,
    expr_id: ExprId,
) ?ResolvedRelation {
    const sort = getExprSort(self, expr_id) orelse return null;
    return self.registry.resolveRelation(self.env, sort);
}

/// The relation the engine's steps on `expr_id` are stated in. A proof-free
/// normalizer states nothing, so it does not look one up: it gets a stand-in
/// that no proof-free step reads, and normalizes sorts the proof-producing
/// normalizer has to leave alone.
pub fn relationFor(self: anytype, expr_id: ExprId) ?ResolvedRelation {
    if (emitsProofs(self)) return resolveRelationForExpr(self, expr_id);
    return .{
        .sort_name = "",
        .rel_term_id = undefined,
        .refl_id = undefined,
        .trans_id = undefined,
        .symm_id = undefined,
        .transport_id = null,
    };
}

/// Notes, for a proof-free normalizer asked to (`all_provable`), a
/// congruence step under `term_id`: whether the proof-producing normalizer
/// could surely state it, whichever arguments change. What
/// `ProofEmit.emitCongruenceLine` looks up is looked up here; the
/// dependencies of the step's arguments are checked on their own.
pub fn noteCongruence(self: anytype, term_id: u32) void {
    if (self.all_provable != true) return;
    self.all_provable = canStateCongruence(self, term_id);
}

/// `noteCongruence` for a rewrite or structural step on `expr_id`, which
/// needs only its sort's relation.
pub fn noteStep(self: anytype, expr_id: ExprId) void {
    if (self.all_provable != true) return;
    self.all_provable = resolveRelationForExpr(self, expr_id) != null;
}

fn canStateCongruence(self: anytype, term_id: u32) bool {
    if (term_id >= self.env.terms.items.len) return false;
    const term = &self.env.terms.items[term_id];
    const congr = self.registry.getCongruenceRule(term_id) orelse return false;
    var num_binders: usize = 0;
    for (term.args) |arg| {
        num_binders += if (arg.bound) 1 else 2;
        if (!arg.bound and
            self.registry.resolveRelation(self.env, arg.sort_name) == null) return false;
    }
    return num_binders == congr.num_binders and
        self.registry.resolveRelation(self.env, term.ret_sort_name) != null;
}
