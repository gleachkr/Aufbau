//! The parameters `auto?` takes: `depth:`, `budget:`, `cuts:` and `new:`.

const std = @import("std");
const tunables = @import("../../tactic/tunables.zig");
const ParamSpec = @import("../../tactic/api.zig").ParamSpec;
const GenerateOptions = @import("./options.zig").GenerateOptions;

/// The `budget` parameter is written in billions of weighted work ticks —
/// per the `GlobalBudget` calibration, one unit ≈ 1 second of search work.
pub const ticks_per_budget_unit: u64 = 1_000_000_000;

/// Public so the failure report can clamp its "try '<param>: N'" suggestions
/// to values validation will accept.
pub const max_depth_value: u64 = 64;
pub const max_budget_value: u64 = 100_000;
const max_new_value: u64 = 64;

pub const specs = [_]ParamSpec{
    .{ .name = "depth", .min = 1, .max = max_depth_value },
    .{ .name = "budget", .min = 0, .max = max_budget_value },
    .{ .name = "cuts", .min = 0, .max = 1 },
    .{ .name = "new", .min = 0, .max = max_new_value },
};

const Param = enum { depth, budget, cuts, new };

/// Overlay the valid parameters onto `options`. Unknown names and
/// out-of-range values are skipped (never applied, never fatal) — they are
/// surfaced to the author separately by `tunables.validateSearchParams`.
/// Later duplicates win, matching the reading order of the source list.
pub fn apply(options: *GenerateOptions, params: []const tunables.SearchParam) void {
    for (params) |param| {
        if (!tunables.accepted(&specs, param)) continue;
        switch (std.meta.stringToEnum(Param, param.name).?) {
            .depth => options.max_depth = @as(usize, @intCast(param.value)),
            .budget => options.global_budget = if (param.value == 0)
                null
            else
                param.value * ticks_per_budget_unit,
            .cuts => options.relaxed = param.value != 0,
            .new => options.forward.max_new_in_row = @as(usize, @intCast(param.value)),
        }
    }
}
