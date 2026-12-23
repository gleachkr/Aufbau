const ExprId = @import("../expr.zig").ExprId;

pub const NormalizeResult = struct {
    result_expr: ExprId,
    /// Index into the lines array of the conversion proof line,
    /// or null if the expression is unchanged (refl).
    conv_line_idx: ?usize,
};

pub const CommonTargetResult = struct {
    target_expr: ExprId,
    lhs_conv_line_idx: ?usize,
    rhs_conv_line_idx: ?usize,
};

/// A pair `buildCommonTarget` compared, and the combiner of the bag whose
/// members they are (`buildMemberCommonTarget`), if any.
pub const CommonTargetPair = packed struct(u128) {
    lhs: ExprId,
    rhs: ExprId,
    /// 0 when not `enclosed`.
    enclosing_head: u32,
    enclosed: bool,
    _: u31 = 0,
};

pub const AcuiLeaf = struct {
    old_expr: ExprId,
    new_expr: ExprId,
    is_def: bool,
    conv_line_idx: ?usize = null,
};
