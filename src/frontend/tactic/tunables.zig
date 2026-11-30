//! Per-call tunables: the `name: INTEGER` parameters a proof author can put
//! on a search marker (`auto? (depth: 8, budget: 6)`) to widen ONE call
//! without touching the defaults. Which names a marker takes, and their
//! bounds, are its tactic's (`Tactic.params`).
//!
//! The parser accepts the parameter form only on search markers
//! (`proof_script.zig:parsePlaceholderBindings`), so nothing here is
//! reachable from a real rule application. A tactic skips unknown names and
//! out-of-range values (`accepted`), and `validateSearchParams` reports them
//! as editor diagnostics: a typo'd parameter never silently changes the
//! call, and never blocks it either.

const std = @import("std");
const ProofScript = @import("../proof_script.zig");
const Diag = @import("../diag.zig");

pub const SearchParam = ProofScript.SearchParam;
pub const Span = ProofScript.Span;
const Tactic = @import("./api.zig").Tactic;
const ParamSpec = @import("./api.zig").ParamSpec;

/// Whether `table` has a parameter of `param`'s name whose bounds hold its
/// value.
pub fn accepted(table: []const ParamSpec, param: SearchParam) bool {
    for (table) |spec| {
        if (!std.mem.eql(u8, spec.name, param.name)) continue;
        return param.value >= spec.min and param.value <= spec.max;
    }
    return false;
}

/// One rejected search parameter, with the source span to underline and an
/// allocator-owned message.
pub const ParamIssue = struct {
    span: Span,
    message: []const u8,
};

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
