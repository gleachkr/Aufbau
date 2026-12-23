const ExprId = @import("../expr.zig").ExprId;
const ChildNorm = @import("./child_norm.zig");
const DebugTrace = @import("../debug.zig");
const Support = @import("./support.zig");
const Acui = @import("./acui.zig");
const ProofEmit = @import("./proof_emit.zig");
const Types = @import("./types.zig");

const NormalizeResult = Types.NormalizeResult;

pub fn normalize(self: anytype, expr_id: ExprId) anyerror!NormalizeResult {
    // No law applies to a leaf.
    if (self.theorem.interner.node(expr_id).* != .app) {
        return .{ .result_expr = expr_id, .conv_line_idx = null };
    }
    const shared = Support.sharesTheoremMemos(self);
    if (shared) {
        if (self.theorem.normal_forms.get(expr_id)) |found| return found;
    }
    const entry = try self.cache.getOrPut(self.allocator, expr_id);
    if (entry.found_existing) {
        const cached = entry.value_ptr.* orelse return rewriteCycle(self);
        DebugTrace.traceNormalization(
            self.debug,
            "normalization cache hit for expr #{d}",
            .{expr_id},
        );
        return cached;
    }
    // Null while in progress: meeting the expression again before it has
    // a result means the rewrite rules lead back to it, and would forever.
    entry.value_ptr.* = null;
    errdefer _ = self.cache.remove(expr_id);

    const result = try normalizeUncached(self, expr_id);
    if (shared) {
        _ = self.cache.remove(expr_id);
        try self.theorem.normal_forms.put(self.theorem.allocator, expr_id, result);
        return result;
    }
    try self.cache.put(self.allocator, expr_id, result);
    return result;
}

/// A rewrite step past `step_limit`: the rules may not terminate, and a
/// form cut short is not a normal form, so nothing may build on it.
fn rewriteStepLimit(self: anytype, rule_id: u32) error{RewriteStepLimit} {
    if (self.diag_scratch) |scratch| {
        scratch.record(error.RewriteStepLimit, .{
            .rewrite_step_limit = .{ .rule_id = rule_id },
        });
    }
    return error.RewriteStepLimit;
}

fn rewriteCycle(self: anytype) error{RewriteCycle} {
    if (self.diag_scratch) |scratch| {
        if (self.last_rule_id) |rule_id| {
            scratch.record(error.RewriteCycle, .{
                .rewrite_cycle = .{ .rule_id = rule_id },
            });
        }
    }
    return error.RewriteCycle;
}

pub fn normalizeUncached(
    self: anytype,
    expr_id: ExprId,
) anyerror!NormalizeResult {
    DebugTrace.traceNormalization(
        self.debug,
        "normalizing expr #{d}",
        .{expr_id},
    );
    if (!Support.emitsProofs(self)) {
        if (try Acui.normalizeCommutativeBag(self, expr_id)) |result| {
            return result;
        }
    }
    const node = self.theorem.interner.node(expr_id);

    const unchanged: NormalizeResult = .{
        .result_expr = expr_id,
        .conv_line_idx = null,
    };
    // Where the head's `@congr` rule may not carry the arguments' rewrites,
    // they stay as they are: a `@rewrite` rule of the head's may still take
    // them out of there, and otherwise the expression is its own normal
    // form. The clash stays in the scratch, for a caller whose conversion
    // then fails to report.
    const child_result: NormalizeResult = switch (node.*) {
        .app => |app| ChildNorm.normalizeChildren(self, expr_id, app) catch |err| switch (err) {
            error.DepViolation => unchanged,
            else => return err,
        },
        .variable, .placeholder => unchanged,
    };

    const relation = Support.relationFor(self, expr_id) orelse {
        DebugTrace.traceNormalization(
            self.debug,
            "expr #{d} has no registered normalization relation",
            .{expr_id},
        );
        return child_result;
    };

    var current = child_result.result_expr;
    var current_proof = child_result.conv_line_idx;

    while (true) {
        const current_node = self.theorem.interner.node(current);
        if (current_node.* != .app) break;
        const app = current_node.app;
        const acui = try self.registry.resolveStructuralCombiner(
            self.env,
            app.term_id,
        ) orelse break;
        const structural = try Acui.normalizeStructural(
            self,
            current,
            relation,
            acui,
        );
        if (structural.result_expr == current and
            structural.conv_line_idx == null)
        {
            break;
        }
        current_proof = try ProofEmit.composeTransitivity(
            self,
            relation,
            expr_id,
            current,
            structural.result_expr,
            current_proof,
            structural.conv_line_idx,
        );
        current = structural.result_expr;
    }

    while (true) {
        const cur_node = self.theorem.interner.node(current);
        const head_id = switch (cur_node.*) {
            .app => |app| app.term_id,
            .variable => break,
            .placeholder => break,
        };

        if (!self.rewrites) break;
        const rules = self.registry.getRewriteRules(head_id);
        var applied = false;
        for (rules) |rule| {
            const match_result = try ProofEmit.tryApplyRule(
                self,
                relation,
                current,
                rule,
            );
            if (match_result) |step_result| {
                if (self.step_count >= self.step_limit) {
                    return rewriteStepLimit(self, rule.rule_id);
                }
                self.step_count += 1;
                // The rule of the innermost step still being normalized,
                // which closes any cycle met below it.
                const outer_rule_id = self.last_rule_id;
                self.last_rule_id = rule.rule_id;
                const rhs_norm = normalize(self, step_result.result_expr) catch |err| {
                    self.last_rule_id = outer_rule_id;
                    return err;
                };
                self.last_rule_id = outer_rule_id;
                const rhs_proof = try ProofEmit.composeTransitivity(
                    self,
                    relation,
                    current,
                    step_result.result_expr,
                    rhs_norm.result_expr,
                    step_result.conv_line_idx,
                    rhs_norm.conv_line_idx,
                );
                current_proof = try ProofEmit.composeTransitivity(
                    self,
                    relation,
                    expr_id,
                    current,
                    rhs_norm.result_expr,
                    current_proof,
                    rhs_proof,
                );
                DebugTrace.traceNormalization(
                    self.debug,
                    "rewrite step advanced expr #{d} to expr #{d}",
                    .{ current, rhs_norm.result_expr },
                );
                current = rhs_norm.result_expr;
                applied = true;
                break;
            }
        }
        if (!applied) break;
    }

    if (current != child_result.result_expr) Support.noteStep(self, expr_id);
    DebugTrace.traceNormalization(
        self.debug,
        "normalization finished: expr #{d} -> expr #{d}",
        .{ expr_id, current },
    );
    return .{
        .result_expr = current,
        .conv_line_idx = current_proof,
    };
}
