//! The retry action of a missed call: the marker with its parameter list
//! rewritten to the values its tactic advises.

const std = @import("std");
const types = @import("../types.zig");
const ProofScript = @import("../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const text_util = @import("../../text_util.zig");
const SourceSuggestion = types.SourceSuggestion;
const ParamValue = @import("../api.zig").ParamValue;

/// The code action for a retry: the placeholder with its parameter list
/// rewritten to carry the raised values of `retry`. Bindings and every
/// parameter the retry does not set are kept verbatim. Requesting code
/// actions again on the edited placeholder runs the larger search.
pub fn retrySuggestion(
    allocator: std.mem.Allocator,
    proof_src: []const u8,
    application: RuleApplication,
    retry: []const ParamValue,
) !SourceSuggestion {
    return .{
        .title = try text_util.allocRender(allocator, writeRetryTitle, .{retry}),
        .replacement = try text_util.allocRender(
            allocator,
            writeRetryReplacement,
            .{ proof_src, application, retry },
        ),
        .replace_span = .{
            .start = application.rule_span.start,
            .end = (application.binding_list_span orelse
                application.rule_span).end,
        },
    };
}

fn writeRetryTitle(w: *std.Io.Writer, retry: []const ParamValue) std.Io.Writer.Error!void {
    try w.writeAll("Retry with ");
    try writeParams(w, retry);
}

/// `retry` as `name: value` pairs joined by ", ".
fn writeParams(w: *std.Io.Writer, retry: []const ParamValue) std.Io.Writer.Error!void {
    for (retry, 0..) |param, idx| {
        if (idx != 0) try w.writeAll(", ");
        try w.print("{s}: {d}", .{ param.name, param.value });
    }
}

/// The placeholder with its parameter list rewritten: bindings, then the
/// parameters `retry` leaves alone, then the ones it raises.
fn writeRetryReplacement(
    w: *std.Io.Writer,
    proof_src: []const u8,
    application: RuleApplication,
    retry: []const ParamValue,
) std.Io.Writer.Error!void {
    try w.print("{s} (", .{application.rule_name});
    for (application.arg_bindings) |binding| {
        try w.print("{s}, ", .{proof_src[binding.span.start..binding.span.end]});
    }
    kept: for (application.search_params) |param| {
        for (retry) |raised| {
            if (std.mem.eql(u8, raised.name, param.name)) continue :kept;
        }
        try w.print("{s}, ", .{proof_src[param.span.start..param.span.end]});
    }
    try writeParams(w, retry);
    try w.writeByte(')');
}
