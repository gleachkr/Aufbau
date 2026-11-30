//! The parameters `conversion?` takes: `iters:` and `nodes:`.

const std = @import("std");
const tunables = @import("../../tactic/tunables.zig");
const ParamSpec = @import("../../tactic/api.zig").ParamSpec;
const Options = @import("./driver.zig").Options;

/// Public so the failure report can clamp its "try '<param>: N'" suggestions
/// to values validation will accept.
pub const max_iters_value: u64 = 10_000;
pub const max_nodes_value: u64 = 1_000_000;

pub const specs = [_]ParamSpec{
    .{ .name = "iters", .min = 1, .max = max_iters_value },
    .{ .name = "nodes", .min = 1, .max = max_nodes_value },
};

const Param = enum { iters, nodes };

/// Overlay the valid parameters onto the egraph options; an unknown name
/// or an out-of-range value is skipped, and the last of a name wins.
pub fn apply(options: *Options, params: []const tunables.SearchParam) void {
    for (params) |param| {
        if (!tunables.accepted(&specs, param)) continue;
        switch (std.meta.stringToEnum(Param, param.name).?) {
            .iters => options.max_iterations = @intCast(param.value),
            .nodes => options.max_nodes = @intCast(param.value),
        }
    }
}
