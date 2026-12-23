const ExprId = @import("../expr.zig").ExprId;
const ResolvedRelation = @import("../rewrite_registry.zig").ResolvedRelation;
const ResolvedStructuralCombiner =
    @import("../rewrite_registry.zig").ResolvedStructuralCombiner;
const Target = @import("./acui/target.zig");
const Normalize = @import("./acui/normalize.zig");
const Types = @import("./types.zig");

const NormalizeResult = Types.NormalizeResult;
const CommonTargetResult = Types.CommonTargetResult;

pub fn buildAcuiCommonTarget(
    self: anytype,
    acui: ResolvedStructuralCombiner,
    lhs: ExprId,
    rhs: ExprId,
) anyerror!?CommonTargetResult {
    return try Target.buildAcuiCommonTarget(self, acui, lhs, rhs);
}

pub fn normalizeCommutativeBag(
    self: anytype,
    expr_id: ExprId,
) anyerror!?NormalizeResult {
    return try Normalize.normalizeCommutativeBag(self, expr_id);
}

pub fn normalizeStructural(
    self: anytype,
    expr_id: ExprId,
    relation: ResolvedRelation,
    acui: ResolvedStructuralCombiner,
) anyerror!NormalizeResult {
    return try Normalize.normalizeStructural(self, expr_id, relation, acui);
}
