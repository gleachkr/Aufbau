//! Per-call search tunables: the `name: INTEGER` parameters a proof author
//! can put on an `auto?` placeholder (`auto? (depth: 8, budget: 6)`) to
//! widen ONE search without touching the engine defaults. The defaults stay
//! the bench-anchored global operating point; a per-call override scopes the
//! extra cost to the one goal the author is actively working on.
//!
//! The parser accepts the parameter form only on search placeholders
//! (`proof_script.zig:parsePlaceholderBindings`), so nothing here is
//! reachable from a real rule application. Unknown names and out-of-range
//! values are skipped by `applySearchParams` and reported as editor
//! diagnostics via `validateSearchParams` — a typo'd parameter never
//! silently changes the search, and never blocks it either.

const std = @import("std");
const types = @import("./types.zig");
const ProofScript = @import("../../proof_script.zig");
const Diag = @import("../../diag.zig");
const ConversionOptions = @import("./conversion.zig").Options;

pub const SearchParam = ProofScript.SearchParam;
pub const Span = ProofScript.Span;
pub const GenerateOptions = types.GenerateOptions;
const Tactic = @import("./tactic.zig").Tactic;
const ParamSpec = @import("./tactic.zig").ParamSpec;

/// The `budget` parameter is written in billions of weighted work ticks —
/// per the `GlobalBudget` calibration, one unit ≈ 1 second of search work.
pub const ticks_per_budget_unit: u64 = 1_000_000_000;

/// Public so the failure report can clamp its "try '<param>: N'" suggestions
/// to values validation will accept.
pub const max_depth_value: u64 = 64;
pub const max_nodes_value: u64 = 1_000_000;
pub const max_budget_value: u64 = 100_000;
pub const max_iters_value: u64 = 10_000;

pub const auto_specs = [_]ParamSpec{
    .{ .name = "depth", .min = 1, .max = max_depth_value },
    .{ .name = "budget", .min = 0, .max = max_budget_value },
};

pub const conversion_specs = [_]ParamSpec{
    .{ .name = "iters", .min = 1, .max = max_iters_value },
    .{ .name = "nodes", .min = 1, .max = max_nodes_value },
};

const AutoParam = enum { depth, budget };
const ConversionParam = enum { iters, nodes };

/// Whether `table` has a parameter of `param`'s name whose bounds hold its
/// value.
fn accepted(table: []const ParamSpec, param: SearchParam) bool {
    for (table) |spec| {
        if (!std.mem.eql(u8, spec.name, param.name)) continue;
        return param.value >= spec.min and param.value <= spec.max;
    }
    return false;
}

/// Overlay the valid parameters onto `options`. Unknown names and
/// out-of-range values are skipped (never applied, never fatal) — they are
/// surfaced to the author separately by `validateSearchParams`. Later
/// duplicates win, matching the reading order of the source list.
pub fn applySearchParams(
    options: *GenerateOptions,
    params: []const SearchParam,
) void {
    for (params) |param| {
        if (!accepted(&auto_specs, param)) continue;
        switch (std.meta.stringToEnum(AutoParam, param.name).?) {
            .depth => options.max_depth = @as(usize, @intCast(param.value)),
            .budget => options.global_budget = if (param.value == 0)
                null
            else
                param.value * ticks_per_budget_unit,
        }
    }
}

/// One rejected search parameter, with the source span to underline and an
/// allocator-owned message.
pub const ParamIssue = struct {
    span: Span,
    message: []const u8,
};

/// Overlay the valid `conversion?` parameters (`iters`, `nodes`) onto the
/// egraph options; same skip semantics as `applySearchParams`.
pub fn applyConversionParams(
    options: *ConversionOptions,
    params: []const SearchParam,
) void {
    for (params) |param| {
        if (!accepted(&conversion_specs, param)) continue;
        switch (std.meta.stringToEnum(ConversionParam, param.name).?) {
            .iters => options.max_iterations = @intCast(param.value),
            .nodes => options.max_nodes = @intCast(param.value),
        }
    }
}

/// Check a placeholder's parameter list and return an issue per rejected
/// entry (unknown name, out-of-range value, or any parameter on a
/// placeholder that accepts none). Messages come from the diagnostic
/// catalogue in the active locale and are allocated on `allocator`;
/// the returned slice is owned by the caller.
pub fn validateSearchParams(
    allocator: std.mem.Allocator,
    tactic: *const Tactic,
    params: []const SearchParam,
) ![]ParamIssue {
    var issues = std.ArrayListUnmanaged(ParamIssue).empty;
    errdefer {
        for (issues.items) |issue| allocator.free(issue.message);
        issues.deinit(allocator);
    }
    for (params) |param| {
        if (tactic.params.len == 0) {
            try appendIssue(
                allocator,
                &issues,
                param.span,
                "search_params_not_tunable",
                .{tactic.marker},
            );
            continue;
        }
        const spec = tactic.param(param.name) orelse {
            var known = std.ArrayListUnmanaged(u8).empty;
            defer known.deinit(allocator);
            for (tactic.params, 0..) |each, idx| {
                if (idx != 0) try known.appendSlice(allocator, ", ");
                try known.appendSlice(allocator, each.name);
            }
            try appendIssue(
                allocator,
                &issues,
                param.name_span,
                "search_param_unknown",
                .{ tactic.marker, param.name, known.items },
            );
            continue;
        };
        if (param.value < spec.min or param.value > spec.max) {
            try appendIssue(
                allocator,
                &issues,
                param.value_span,
                "search_param_out_of_range",
                .{ spec.name, spec.min, spec.max },
            );
        }
    }
    return try issues.toOwnedSlice(allocator);
}

fn appendIssue(
    allocator: std.mem.Allocator,
    issues: *std.ArrayListUnmanaged(ParamIssue),
    span: Span,
    comptime message_name: []const u8,
    args: anytype,
) !void {
    const message = try Diag.allocMessage(allocator, message_name, args);
    errdefer allocator.free(message);
    try issues.append(allocator, .{ .span = span, .message = message });
}
