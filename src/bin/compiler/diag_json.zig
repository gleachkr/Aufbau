//! JSON rendering of structured diagnostic fields shared by the wasm
//! frontend. Lives outside `wasm.zig` (which only builds for wasm32) so the
//! exhaustive `DiagnosticDetail` switch is analyzed by the native unit-test
//! build: adding a detail variant without a JSON rendering fails
//! `zig build test-unit` instead of surfacing later in the web-demo build.
const std = @import("std");
const mm0 = @import("mm0");

/// Write each field of `fields` into the object `jw` has open.
pub fn writeFields(jw: *std.json.Stringify, fields: anytype) !void {
    inline for (comptime std.meta.fieldNames(@TypeOf(fields))) |name| {
        try jw.objectField(name);
        try jw.write(@field(fields, name));
    }
}

/// `diag.detail`: null, or an object whose `kind` is the detail's tag.
pub fn writeDetail(
    jw: *std.json.Stringify,
    gpa: std.mem.Allocator,
    diag: mm0.CompilerDiagnostic,
) !void {
    if (diag.detail == .none) return jw.write(null);
    var summary: std.Io.Writer.Allocating = .init(gpa);
    defer summary.deinit();

    try jw.beginObject();
    try writeFields(jw, .{ .kind = @tagName(diag.detail) });
    switch (diag.detail) {
        .none => unreachable,
        .omitted_diagnostics => |info| {
            try mm0.writeCompilerOmittedDiagnosticsSummary(&summary.writer, info.count);
            try writeFields(jw, .{
                .summary = summary.written(),
                .count = info.count,
            });
        },
        .unknown_math_token => |info| try writeFields(jw, .{ .token = info.token }),
        .name_suggestion => |info| try writeFields(jw, .{ .suggestion = info.suggestion }),
        .expected_char => |info| try writeFields(jw, .{ .expected = &[1]u8{info.ch} }),
        .open_goal => |info| try writeFields(jw, .{ .goal = info.goal }),
        .tactic_failure => |info| try writeFields(jw, .{
            .goal = info.goal,
            .reason = info.reason,
            .stop = info.stop,
            .exhaustive = info.exhaustive,
        }),
        .tactic_parameter => |info| try writeFields(jw, .{ .problem = info.problem }),
        .proof_heap => |info| try writeFields(jw, .{ .heapLen = info.heap_len }),
        .missing_binder_assignment => |info| try writeFields(jw, .{
            .binder = info.binder_name,
            .path = info.path,
        }),
        .inference_failure => |info| try writeFields(jw, .{
            .path = info.path,
            .firstUnsolvedBinder = info.first_unsolved_binder_name,
        }),
        .dep_violation => |info| {
            try mm0.writeCompilerDepViolationSummary(&summary.writer, info);
            try writeFields(jw, .{
                .summary = summary.written(),
                .firstArgName = info.first_arg_name,
                .secondArgName = info.second_arg_name,
                .firstArgIndex = info.first_arg_idx,
                .secondArgIndex = info.second_arg_idx,
                .firstDeps = info.first_deps,
                .secondDeps = info.second_deps,
                .firstBound = info.first_bound,
                .secondBound = info.second_bound,
                .firstAssigned = info.first_binding_text,
                .secondAssigned = info.second_binding_text,
            });
        },
        .definition_body => |info| try writeFields(jw, .{
            .summary = mm0.compilerDiagnosticSummary(diag),
            .declaredSort = info.declared_sort_name,
            .actualSort = info.actual_sort_name,
            .bodyDeps = info.body_deps,
            .hiddenBinderCount = info.hidden_binder_count,
        }),
        .missing_congruence_rule => |info| {
            try mm0.writeCompilerMissingCongruenceRuleSummary(&summary.writer, info);
            try writeFields(jw, .{
                .reason = info.reason,
                .summary = summary.written(),
                .term = info.term_name,
                .sort = info.sort_name,
                .argIndex = info.arg_index,
            });
        },
        .hypothesis_ref => |info| try writeFields(jw, .{
            .index = info.index,
            .name = info.name,
        }),
        .premise_mismatch => |info| try writeFields(jw, .{
            .premise = info.premise,
            .index = info.hypothesis_index,
            .name = info.hypothesis_name,
        }),
        .unused_parameter => |info| try writeFields(jw, .{ .parameter = info.parameter_name }),
        .local_term_reference => |info| try writeFields(jw, .{ .term = info.term_name }),
        .rewrite_cycle => |info| try writeFields(jw, .{ .rule = info.rule_name }),
        .rewrite_step_limit => |info| try writeFields(jw, .{ .rule = info.rule_name }),
        .missing_transport => |info| try writeFields(jw, .{ .sort = info.sort_name }),
    }
    try jw.endObject();
}

/// The keys every JSON note has besides its data; no note field may take one.
const note_keys = [_][]const u8{ "message", "source", "file", "spanStart", "spanEnd", "kind" };

/// `message`'s data into the note object `jw` has open: `kind`, its tag,
/// then each payload field under its camelCase name. A `names` field is the
/// list of names, not the joined text.
pub fn writeNoteData(jw: *std.json.Stringify, message: mm0.CompilerNoteMessage) !void {
    try writeFields(jw, .{ .kind = @tagName(message) });
    switch (message) {
        inline else => |payload| {
            const Payload = @TypeOf(payload);
            if (Payload == void) return;
            inline for (comptime std.meta.fieldNames(Payload)) |name| {
                try jw.objectField(comptime noteKey(name));
                if (comptime std.mem.eql(u8, name, "names")) {
                    try jw.beginArray();
                    var it = std.mem.splitSequence(u8, @field(payload, name), mm0.compiler_note_name_separator);
                    while (it.next()) |each| try jw.write(each);
                    try jw.endArray();
                } else {
                    try jw.write(@field(payload, name));
                }
            }
        },
    }
}

/// `name` in camelCase, which must not be one of `note_keys`.
fn noteKey(comptime name: []const u8) []const u8 {
    comptime {
        @setEvalBranchQuota(10_000);
        var out: []const u8 = "";
        var upper = false;
        for (name) |ch| {
            if (ch == '_') {
                upper = true;
            } else {
                out = out ++ &[1]u8{if (upper) std.ascii.toUpper(ch) else ch};
                upper = false;
            }
        }
        for (note_keys) |taken| {
            if (std.mem.eql(u8, out, taken)) @compileError("a note field takes the JSON key " ++ out);
        }
        return out;
    }
}

/// `message`'s data as a JSON object, parsed back.
fn parseNote(message: mm0.CompilerNoteMessage) !std.json.Parsed(std.json.Value) {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    var jw: std.json.Stringify = .{ .writer = &out.writer };
    try jw.beginObject();
    try writeNoteData(&jw, message);
    try jw.endObject();
    return std.json.parseFromSlice(std.json.Value, std.testing.allocator, out.written(), .{});
}

// Instantiates `writeNoteData` for every variant, so a note field that would
// take a reserved key fails the native build.
test "a note's data is its kind and its fields, names as a list" {
    var parsed = try parseNote(.{ .names_clash_terms = .{
        .names = "?a, ?b",
        .line = "l2",
        .lhs = "p",
        .rhs = "q",
    } });
    defer parsed.deinit();
    const note = parsed.value.object;
    try std.testing.expectEqualStrings("names_clash_terms", note.get("kind").?.string);
    const names = note.get("names").?.array.items;
    try std.testing.expectEqual(@as(usize, 2), names.len);
    try std.testing.expectEqualStrings("?a", names[0].string);
    try std.testing.expectEqualStrings("?b", names[1].string);
    try std.testing.expectEqualStrings("l2", note.get("line").?.string);
    try std.testing.expectEqualStrings("q", note.get("rhs").?.string);

    var bare = try parseNote(.search_placeholder_meaning);
    defer bare.deinit();
    try std.testing.expectEqual(@as(usize, 1), bare.value.object.count());

    var camel = try parseNote(.{ .local_notation_token = .{ .term_name = "f", .token = "+" } });
    defer camel.deinit();
    try std.testing.expectEqualStrings("f", camel.value.object.get("termName").?.string);
}

/// `diag`'s detail, parsed back from the JSON `writeDetail` makes.
fn parseDetail(diag: mm0.CompilerDiagnostic) !std.json.Parsed(std.json.Value) {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    var jw: std.json.Stringify = .{ .writer = &out.writer };
    try writeDetail(&jw, std.testing.allocator, diag);
    return std.json.parseFromSlice(
        std.json.Value,
        std.testing.allocator,
        out.written(),
        .{},
    );
}

// The value of this test is that it *instantiates* `writeDetail`, which
// analyzes every switch arm natively: a `DiagnosticDetail` variant without a
// rendering fails here rather than in the wasm-only web-demo build.
test "detail renders as parseable JSON with its source token escaped" {
    var parsed = try parseDetail(.{
        .kind = .generic,
        .err = error.AbstractConflict,
        .detail = .{ .unknown_math_token = .{ .token = "t\\p\"\x01" } },
    });
    defer parsed.deinit();

    const detail = parsed.value.object;
    try std.testing.expectEqualStrings("unknown_math_token", detail.get("kind").?.string);
    try std.testing.expectEqualStrings("t\\p\"\x01", detail.get("token").?.string);
}

test "premise mismatch reports a named hypothesis by name only" {
    var parsed = try parseDetail(.{
        .kind = .hypothesis_mismatch,
        .err = error.HypothesisMismatch,
        .detail = .{ .premise_mismatch = .{ .premise = 2, .hypothesis_name = "h" } },
    });
    defer parsed.deinit();

    const detail = parsed.value.object;
    try std.testing.expectEqual(@as(i64, 2), detail.get("premise").?.integer);
    try std.testing.expect(detail.get("index").? == .null);
    try std.testing.expectEqualStrings("h", detail.get("name").?.string);
}

test "none detail renders as null" {
    var parsed = try parseDetail(.{
        .kind = .generic,
        .err = error.AbstractConflict,
    });
    defer parsed.deinit();

    try std.testing.expect(parsed.value == .null);
}
