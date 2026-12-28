const std = @import("std");
const CompilerDiag = @import("../diag.zig");
const Diagnostic = CompilerDiag.Diagnostic;
const DiagnosticDetail = CompilerDiag.DiagnosticDetail;
const DiagnosticPhase = CompilerDiag.DiagnosticPhase;
const DiagnosticSource = CompilerDiag.DiagnosticSource;
const GlobalEnv = @import("../env.zig").GlobalEnv;
const Span = @import("../proof_script.zig").Span;
const Imports = @import("../imports.zig");
const text_util = @import("../text_util.zig");

pub const DiagnosticSink = struct {
    /// How many warnings are kept before others are only counted. One that
    /// says a proof is unfinished is kept past it, as hosts go by those to
    /// tell whether a proof is done.
    pub const max_warnings = 32;
    pub const max_kept_warnings = 256;
    pub const max_primary_diagnostics = 256;

    source: []const u8,
    proof_source: ?[]const u8,
    /// When a source is a join of several files, how joined offsets map
    /// back to (file, offset) so reports name the right file.
    mm0_mapping: ?Imports.Mapping = null,
    proof_mapping: ?Imports.Mapping = null,
    last_diagnostic: ?Diagnostic,
    primary_diagnostic_storage: [max_primary_diagnostics]Diagnostic =
        undefined,
    primary_diagnostic_count: usize = 0,
    /// Told as an analysis settles primary diagnostics: a host that prints
    /// them (`reportNewPrimary`) has then shown what was found even if the
    /// analysis takes long or is stopped.
    on_primary_settled: ?*const fn (*DiagnosticSink) void = null,
    /// How many of the primary diagnostics are reported.
    reported_primary_count: usize = 0,
    dropped_primary_diagnostic_count: usize = 0,
    dropped_mm0_primary_diagnostic_count: usize = 0,
    dropped_proof_primary_diagnostic_count: usize = 0,
    warning_storage: [max_kept_warnings]Diagnostic = undefined,
    warning_count: usize = 0,
    dropped_warning_count: usize = 0,
    warnings_as_errors: bool = false,
    /// The texts of the primary diagnostics and the warnings.
    reported_texts: Texts = .{},
    /// The texts of the last diagnostic, when `passing` does not have them.
    last_texts: Texts = .{},
    /// While a theorem is checked, where the texts of the last diagnostic
    /// go: a check sets many that it puts aside again or drops, and their
    /// texts are to last as long as the check, and no longer.
    passing: ?std.mem.Allocator = null,

    pub fn init(
        source: []const u8,
        proof_source: ?[]const u8,
    ) DiagnosticSink {
        return .{
            .source = source,
            .proof_source = proof_source,
            .last_diagnostic = null,
        };
    }

    /// `init` on `allocator`: a sink is some 700 KB, too much for the stack
    /// of a check that is part of a search or a tactic.
    pub fn create(
        allocator: std.mem.Allocator,
        source: []const u8,
        proof_source: ?[]const u8,
    ) !*DiagnosticSink {
        const self = try allocator.create(DiagnosticSink);
        // Field by field: one initializer would write the arrays too, and
        // `init` would have its result on the stack first.
        const empty: DiagnosticSink = comptime .init("", null);
        inline for (@typeInfo(DiagnosticSink).@"struct".field_names) |name| {
            if (@TypeOf(@field(self, name)) == Texts) {
                @field(self, name).len = 0;
            } else if (@typeInfo(@TypeOf(@field(self, name))) != .array) {
                @field(self, name) = @field(empty, name);
            }
        }
        self.source = source;
        self.proof_source = proof_source;
        return self;
    }

    pub fn clear(self: *DiagnosticSink) void {
        self.reported_texts.len = 0;
        self.last_texts.len = 0;
        self.last_diagnostic = null;
        self.primary_diagnostic_count = 0;
        self.reported_primary_count = 0;
        self.dropped_primary_diagnostic_count = 0;
        self.dropped_mm0_primary_diagnostic_count = 0;
        self.dropped_proof_primary_diagnostic_count = 0;
        self.warning_count = 0;
        self.dropped_warning_count = 0;
    }

    pub fn primaryDiagnostics(
        self: *const DiagnosticSink,
    ) []const Diagnostic {
        return self.primary_diagnostic_storage[0..self.primary_diagnostic_count];
    }

    pub fn warningDiagnostics(
        self: *const DiagnosticSink,
    ) []const Diagnostic {
        return self.warning_storage[0..self.warning_count];
    }

    pub fn omittedPrimaryDiagnostic(
        self: *const DiagnosticSink,
        source: DiagnosticSource,
    ) ?Diagnostic {
        const count = self.droppedPrimaryDiagnosticCount(source);
        if (count == 0) return null;
        return .{
            .kind = .omitted_diagnostics,
            .err = error.DiagnosticsOmitted,
            .source = source,
            .detail = .{ .omitted_diagnostics = .{ .count = count } },
        };
    }

    pub fn addPrimaryDiagnostic(
        self: *DiagnosticSink,
        diag: Diagnostic,
    ) void {
        const primary = self.stableDiagnostic(.reported, diag);
        if (self.primary_diagnostic_count >=
            self.primary_diagnostic_storage.len)
        {
            self.dropped_primary_diagnostic_count += 1;
            switch (primary.source) {
                .mm0 => self.dropped_mm0_primary_diagnostic_count += 1,
                .proof => self.dropped_proof_primary_diagnostic_count += 1,
            }
            return;
        }
        self.primary_diagnostic_storage[self.primary_diagnostic_count] =
            primary;
        self.primary_diagnostic_count += 1;
    }

    /// Where the next primary diagnostic goes, for `primarySince`.
    pub fn primaryMark(self: *const DiagnosticSink) usize {
        return self.primary_diagnostic_count;
    }

    /// The primary diagnostics added since `mark`, to reorder in place.
    pub fn primarySince(self: *DiagnosticSink, mark: usize) []Diagnostic {
        return self.primary_diagnostic_storage[mark..self.primary_diagnostic_count];
    }

    pub fn addWarning(self: *DiagnosticSink, diag: Diagnostic) void {
        var warning = self.stableDiagnostic(.reported, diag);
        warning.severity = .warning;
        const room: usize = switch (diag.err) {
            error.SorryLine, error.OpenGoal => max_kept_warnings,
            else => max_warnings,
        };
        if (self.warning_count >= room) {
            self.dropped_warning_count += 1;
            return;
        }
        self.warning_storage[self.warning_count] = warning;
        self.warning_count += 1;
    }

    /// Each warning takes the stderr lock on its own, so one failed write
    /// (which stays sticky until unlock) does not drop the ones after it.
    pub fn reportWarnings(self: *const DiagnosticSink) void {
        for (self.warningDiagnostics()) |diag| self.reportDiagnostic(diag);
        if (self.dropped_warning_count != 0) {
            var buffer: [256]u8 = undefined;
            const stderr = &std.debug.lockStderr(&buffer).file_writer.interface;
            defer std.debug.unlockStderr();
            stderr.print(
                "{s}: ",
                .{CompilerDiag.severityLabel(.warning)},
            ) catch return;
            CompilerDiag.writeOmittedWarningsSummary(
                stderr,
                self.dropped_warning_count,
            ) catch return;
            stderr.writeByte('\n') catch return;
        }
    }

    /// The primary diagnostics so far are in their final order.
    pub fn primarySettled(self: *DiagnosticSink) void {
        if (self.on_primary_settled) |tell| tell(self);
    }

    /// The primary diagnostics not reported yet.
    pub fn reportNewPrimary(self: *DiagnosticSink) void {
        for (self.primaryDiagnostics()[self.reported_primary_count..]) |diag| self.reportDiagnostic(diag);
        self.reported_primary_count = self.primary_diagnostic_count;
    }

    /// Every primary diagnostic not reported yet, then a count of those that
    /// did not fit.
    pub fn reportPrimaryDiagnostics(self: *DiagnosticSink) void {
        self.reportNewPrimary();
        for ([_]DiagnosticSource{ .mm0, .proof }) |source| {
            if (self.omittedPrimaryDiagnostic(source)) |omitted| {
                self.reportDiagnostic(omitted);
            }
        }
    }

    pub fn reportError(self: *const DiagnosticSink, err: anyerror) void {
        if (self.last_diagnostic) |diag| {
            if (diag.err == err) {
                self.reportDiagnostic(diag);
                return;
            }
        }
        std.debug.print("{s}: {s}\n", .{
            CompilerDiag.severityLabel(.@"error"),
            CompilerDiag.errorSummary(err),
        });
    }

    pub fn promoteWarningsToErrors(self: *DiagnosticSink) !void {
        if (!self.warnings_as_errors) return;
        const warnings = self.warningDiagnostics();
        if (warnings.len == 0) return;

        var diag = warnings[0];
        diag.severity = .@"error";
        self.setDiagnostic(diag);
        return diag.err;
    }

    pub fn reportDiagnostic(
        self: *const DiagnosticSink,
        diag: Diagnostic,
    ) void {
        var buffer: [256]u8 = undefined;
        const stderr = &std.debug.lockStderr(&buffer).file_writer.interface;
        defer std.debug.unlockStderr();
        self.writeDiagnostic(stderr, diag) catch return;
    }

    fn writeDiagnostic(
        self: *const DiagnosticSink,
        stderr: *std.Io.Writer,
        diag: Diagnostic,
    ) std.Io.Writer.Error!void {
        try stderr.print(
            "{s}: ",
            .{CompilerDiag.severityLabel(diag.severity)},
        );
        try CompilerDiag.renderDiagnostic(stderr, diag, "\n  ");
        try stderr.writeByte('\n');
        try self.writeDiagnosticNotes(stderr, diag);
        try self.writeDiagnosticRelated(stderr, diag);
        try self.writeDiagnosticLocation(stderr, diag);
    }

    pub fn setMapping(
        self: *DiagnosticSink,
        source: DiagnosticSource,
        new_mapping: ?Imports.Mapping,
    ) void {
        switch (source) {
            .mm0 => self.mm0_mapping = new_mapping,
            .proof => self.proof_mapping = new_mapping,
        }
    }

    /// The file a diagnostic's span lies in, when the source is a join
    /// with a mapping; null otherwise.
    pub fn diagnosticFileLabel(
        self: *const DiagnosticSink,
        diag: Diagnostic,
    ) ?[]const u8 {
        const span = diag.span orelse return null;
        const m = self.mapping(diag.source) orelse return null;
        const hit = m.locateSpan(.{ .start = span.start, .end = span.end }) orelse
            return null;
        return hit.label;
    }

    /// The file and file-local span a joined-source span lies in, when the
    /// source is a join with a mapping; null otherwise (the span then
    /// indexes the whole source text as given).
    pub fn locateInFile(
        self: *const DiagnosticSink,
        source: DiagnosticSource,
        span: Span,
    ) ?Imports.Mapping.Located {
        const m = self.mapping(source) orelse return null;
        return m.locateSpan(.{ .start = span.start, .end = span.end });
    }

    fn mapping(
        self: *const DiagnosticSink,
        source: DiagnosticSource,
    ) ?Imports.Mapping {
        return switch (source) {
            .mm0 => self.mm0_mapping,
            .proof => self.proof_mapping,
        };
    }

    fn writeDiagnosticLocation(
        self: *const DiagnosticSink,
        stderr: *std.Io.Writer,
        diag: Diagnostic,
    ) std.Io.Writer.Error!void {
        const span = diag.span orelse return;
        const located = self.locateSpan(diag.source, span) orelse return;
        try writeSpanLocation(stderr, "", located.info, located.span);
    }

    fn writeDiagnosticNotes(
        self: *const DiagnosticSink,
        stderr: *std.Io.Writer,
        diag: Diagnostic,
    ) std.Io.Writer.Error!void {
        for (diag.noteSlice()) |note| {
            try stderr.print("  {s}: ", .{CompilerDiag.noteHeading()});
            try CompilerDiag.renderNoteMessage(stderr, note.message);
            try stderr.writeByte('\n');
            const span = note.span orelse continue;
            const located = self.locateSpan(note.source, span) orelse continue;
            try writeSpanLocation(
                stderr,
                CompilerDiag.noteHeading(),
                located.info,
                located.span,
            );
        }
    }

    fn writeDiagnosticRelated(
        self: *const DiagnosticSink,
        stderr: *std.Io.Writer,
        diag: Diagnostic,
    ) std.Io.Writer.Error!void {
        for (diag.relatedSlice()) |related| {
            try stderr.print(
                "  {s}: ",
                .{CompilerDiag.relatedHeading()},
            );
            try CompilerDiag.renderRelatedLabel(stderr, related.label);
            try stderr.writeByte('\n');
            const located = self.locateSpan(related.source, related.span) orelse
                continue;
            try writeSpanLocation(
                stderr,
                CompilerDiag.relatedHeading(),
                located.info,
                located.span,
            );
        }
    }

    fn sourceInfo(
        self: *const DiagnosticSink,
        source: DiagnosticSource,
    ) ?SourceInfo {
        return switch (source) {
            .mm0 => .{
                .label = "source",
                .text = self.source,
            },
            .proof => .{
                .label = "proof",
                .text = self.proof_source orelse return null,
            },
        };
    }

    const LocatedSpan = struct {
        info: SourceInfo,
        span: Span,
    };

    /// The text and label a span should be reported against: the joined
    /// file it came from when a mapping is set, else the whole source.
    fn locateSpan(
        self: *const DiagnosticSink,
        source: DiagnosticSource,
        span: Span,
    ) ?LocatedSpan {
        if (self.mapping(source)) |m| {
            if (m.locateSpan(.{ .start = span.start, .end = span.end })) |hit| {
                return .{
                    .info = .{ .label = hit.label, .text = hit.text },
                    .span = .{ .start = hit.span.start, .end = hit.span.end },
                };
            }
        }
        const info = self.sourceInfo(source) orelse return null;
        return .{ .info = info, .span = span };
    }

    pub fn setDiagnostic(self: *DiagnosticSink, diag: Diagnostic) void {
        self.last_diagnostic = self.stableDiagnostic(.last, diag);
    }

    /// The theorem whose check had `passing` is done, and what is there
    /// about to be freed: keep the last diagnostic.
    pub fn endPassing(self: *DiagnosticSink) void {
        self.passing = null;
        const last = self.last_diagnostic orelse return;
        // Texts that are in `last_texts` already move towards its start, in
        // the order they are in.
        self.last_texts.len = 0;
        self.last_diagnostic = self.stableDiagnostic(.last, last);
    }

    pub fn setIfMissing(self: *DiagnosticSink, diag: Diagnostic) void {
        if (self.getDiagnostic() != null) return;
        self.setDiagnostic(diag);
    }

    pub fn setProof(self: *DiagnosticSink, diag: Diagnostic) void {
        var proof_diag = diag;
        proof_diag.source = .proof;
        self.setDiagnostic(proof_diag);
    }

    pub fn maybeSetProof(self: *DiagnosticSink, diag: Diagnostic) void {
        self.setProof(diag);
    }

    pub fn getDiagnostic(self: *const DiagnosticSink) ?Diagnostic {
        return self.last_diagnostic;
    }

    pub fn restoreDiagnostic(
        self: *DiagnosticSink,
        diag: ?Diagnostic,
    ) void {
        self.last_diagnostic = diag;
    }

    /// Which diagnostic a text is of.
    const Of = enum { reported, last };

    fn stableDiagnostic(self: *DiagnosticSink, of: Of, diag: Diagnostic) Diagnostic {
        var stable = diag;
        stable.theorem_name = self.stableString(of, diag.theorem_name);
        stable.block_name = self.stableString(of, diag.block_name);
        stable.line_label = self.stableString(of, diag.line_label);
        stable.rule_name = self.stableString(of, diag.rule_name);
        stable.name = self.stableString(of, diag.name);
        stable.expected_name = self.stableString(of, diag.expected_name);
        stable.detail = self.stableDiagnosticDetail(of, diag.detail);
        for (diag.noteSlice(), 0..) |note, idx| {
            stable.notes[idx] = .{
                .message = self.stableNoteMessage(of, note.message),
                .source = note.source,
                .span = note.span,
            };
        }
        for (diag.relatedSlice(), 0..) |related, idx| {
            stable.related[idx] = related;
        }
        return stable;
    }

    /// Stable-copies every string payload field of a note message, so new
    /// `NoteMessage` variants get the copy for free.
    fn stableNoteMessage(
        self: *DiagnosticSink,
        of: Of,
        message: CompilerDiag.NoteMessage,
    ) CompilerDiag.NoteMessage {
        switch (message) {
            inline else => |payload, tag| {
                const Payload = @TypeOf(payload);
                if (Payload == void) return message;
                var stable_payload = payload;
                const info = @typeInfo(Payload).@"struct";
                inline for (info.field_names, info.field_types) |name, field_type| {
                    if (field_type == []const u8) {
                        @field(stable_payload, name) =
                            self.stableRequiredString(
                                of,
                                @field(payload, name),
                            );
                    }
                }
                return @unionInit(
                    CompilerDiag.NoteMessage,
                    @tagName(tag),
                    stable_payload,
                );
            },
        }
    }

    fn stableDiagnosticDetail(
        self: *DiagnosticSink,
        of: Of,
        detail: DiagnosticDetail,
    ) DiagnosticDetail {
        return switch (detail) {
            .none => .none,
            .omitted_diagnostics => |info| .{ .omitted_diagnostics = info },
            .proof_heap => |info| .{ .proof_heap = info },
            .unknown_math_token => |info| .{ .unknown_math_token = .{
                .token = self.stableRequiredString(of, info.token),
            } },
            .name_suggestion => |info| .{ .name_suggestion = .{
                .suggestion = self.stableRequiredString(of, info.suggestion),
            } },
            .missing_binder_assignment => |info| .{
                .missing_binder_assignment = .{
                    .binder_name = self.stableRequiredString(of, info.binder_name),
                    .path = info.path,
                },
            },
            .inference_failure => |info| .{ .inference_failure = .{
                .path = info.path,
                .first_unsolved_binder_name = self.stableString(
                    of,
                    info.first_unsolved_binder_name,
                ),
            } },
            .dep_violation => |info| .{ .dep_violation = .{
                .first_arg_idx = info.first_arg_idx,
                .second_arg_idx = info.second_arg_idx,
                .first_arg_name = self.stableString(of, info.first_arg_name),
                .second_arg_name = self.stableString(of, info.second_arg_name),
                .first_deps = info.first_deps,
                .second_deps = info.second_deps,
                .first_bound = info.first_bound,
                .second_bound = info.second_bound,
                .first_rule_bound = info.first_rule_bound,
                .second_rule_bound = info.second_rule_bound,
                .first_binding_text = self.stableString(
                    of,
                    info.first_binding_text,
                ),
                .second_binding_text = self.stableString(
                    of,
                    info.second_binding_text,
                ),
            } },
            .definition_body => |info| .{ .definition_body = .{
                .declared_sort_name = self.stableRequiredString(
                    of,
                    info.declared_sort_name,
                ),
                .actual_sort_name = self.stableRequiredString(
                    of,
                    info.actual_sort_name,
                ),
                .body_deps = info.body_deps,
                .hidden_binder_count = info.hidden_binder_count,
            } },
            .missing_congruence_rule => |info| .{ .missing_congruence_rule = .{
                .reason = info.reason,
                .term_name = self.stableString(of, info.term_name),
                .sort_name = self.stableString(of, info.sort_name),
                .arg_index = info.arg_index,
            } },
            .hypothesis_ref => |info| .{ .hypothesis_ref = .{
                .index = info.index,
                .name = self.stableString(of, info.name),
            } },
            .premise_mismatch => |info| .{ .premise_mismatch = .{
                .premise = info.premise,
                .hypothesis_index = info.hypothesis_index,
                .hypothesis_name = self.stableString(of, info.hypothesis_name),
            } },
            .unused_parameter => |info| .{ .unused_parameter = .{
                .parameter_name = self.stableRequiredString(
                    of,
                    info.parameter_name,
                ),
            } },
            .rewrite_cycle => |info| .{ .rewrite_cycle = .{
                .rule_name = self.stableRequiredString(of, info.rule_name),
            } },
            .rewrite_step_limit => |info| .{ .rewrite_step_limit = .{
                .rule_name = self.stableRequiredString(of, info.rule_name),
            } },
            .missing_transport => |info| .{ .missing_transport = .{
                .sort_name = self.stableRequiredString(of, info.sort_name),
            } },
            .local_term_reference => |info| .{ .local_term_reference = .{
                .term_name = self.stableRequiredString(of, info.term_name),
            } },
            .expected_char => |info| .{ .expected_char = info },
            .open_goal => |info| .{ .open_goal = .{
                .goal = self.stableString(of, info.goal),
            } },
            .tactic_failure => |info| .{ .tactic_failure = .{
                .goal = self.stableString(of, info.goal),
                .reason = self.stableString(of, info.reason),
                .stop = self.stableString(of, info.stop),
                .exhaustive = info.exhaustive,
            } },
            .tactic_parameter => |info| .{ .tactic_parameter = .{
                .problem = self.stableRequiredString(of, info.problem),
            } },
        };
    }

    fn stableString(
        self: *DiagnosticSink,
        of: Of,
        value: ?[]const u8,
    ) ?[]const u8 {
        const actual = value orelse return null;
        return self.stableRequiredString(of, actual);
    }

    fn stableRequiredString(
        self: *DiagnosticSink,
        of: Of,
        value: []const u8,
    ) []const u8 {
        switch (of) {
            // One that a source has too: a replay (`check_memo.zig`) reports
            // a copy of it, and is to cut the texts where the check does.
            .reported => return self.reported_texts.copy(value),
            .last => {
                if (self.isStableSourceSlice(value)) return value;
                const passing = self.passing orelse return self.last_texts.copy(value);
                return passing.dupe(u8, value) catch ellipsis;
            },
        }
    }

    fn isStableSourceSlice(
        self: *const DiagnosticSink,
        value: []const u8,
    ) bool {
        if (isSubslice(self.source, value)) return true;
        if (self.proof_source) |proof_source| {
            if (isSubslice(proof_source, value)) return true;
        }
        return false;
    }

    fn droppedPrimaryDiagnosticCount(
        self: *const DiagnosticSink,
        source: DiagnosticSource,
    ) usize {
        return switch (source) {
            .mm0 => self.dropped_mm0_primary_diagnostic_count,
            .proof => self.dropped_proof_primary_diagnostic_count,
        };
    }
};

fn writeSpanLocation(
    stderr: *std.Io.Writer,
    prefix: []const u8,
    source_info: SourceInfo,
    span: Span,
) std.Io.Writer.Error!void {
    const info = lineCol(source_info.text, span.start);
    const line = source_info.text[info.line_start..info.line_end];

    if (prefix.len == 0) {
        try stderr.print(
            "  --> {s}:{d}:{d}\n",
            .{ source_info.label, info.line, info.column },
        );
    } else {
        try stderr.print(
            "  {s} --> {s}:{d}:{d}\n",
            .{ prefix, source_info.label, info.line, info.column },
        );
    }
    try stderr.print("  | {s}\n", .{line});
    try stderr.writeAll("  | ");

    const caret_start = span.start - info.line_start;
    const caret_end = if (span.end > span.start)
        @min(span.end, info.line_end)
    else
        @min(span.start + 1, info.line_end);
    const caret_len = @max(caret_end - span.start, 1);

    try stderr.splatByteAll(' ', caret_start);
    try stderr.splatByteAll('^', caret_len);
    try stderr.writeByte('\n');
}

const ellipsis = "…";

/// Room for the texts of diagnostics.
const Texts = struct {
    const size = 32768;

    bytes: [size]u8 = undefined,
    len: usize = 0,

    /// `text`, or as much of it as fits in an eighth of the room left, so
    /// that a long one leaves some for those after it.
    fn copy(self: *Texts, text: []const u8) []const u8 {
        const room = (size - self.len) / 8;
        const cut = text.len > room;
        if (cut and room < ellipsis.len) return ellipsis;
        const kept = if (cut) text_util.truncateUtf8(text, room - ellipsis.len) else text;
        const start = self.len;
        // `endPassing` moves texts within the room.
        @memmove(self.bytes[start..][0..kept.len], kept);
        self.len += kept.len;
        if (cut) {
            @memcpy(self.bytes[self.len..][0..ellipsis.len], ellipsis);
            self.len += ellipsis.len;
        }
        return self.bytes[start..self.len];
    }
};

const SourceInfo = struct {
    label: []const u8,
    text: []const u8,
};

const LineCol = struct {
    line: usize,
    column: usize,
    line_start: usize,
    line_end: usize,
};

fn isSubslice(owner: []const u8, value: []const u8) bool {
    const owner_start = @intFromPtr(owner.ptr);
    const owner_end = owner_start + owner.len;
    const value_start = @intFromPtr(value.ptr);
    const value_end = value_start + value.len;
    return value_start >= owner_start and value_end <= owner_end;
}

fn lineCol(src: []const u8, pos_raw: usize) LineCol {
    const pos = @min(pos_raw, src.len);
    var line: usize = 1;
    var column: usize = 1;
    var line_start: usize = 0;
    var i: usize = 0;

    while (i < pos) : (i += 1) {
        if (src[i] == '\n') {
            line += 1;
            column = 1;
            line_start = i + 1;
        } else {
            column += 1;
        }
    }

    var line_end = line_start;
    while (line_end < src.len and src[line_end] != '\n') : (line_end += 1) {}

    return .{
        .line = line,
        .column = column,
        .line_start = line_start,
        .line_end = line_end,
    };
}

test "a long text is cut, and leaves room for others" {
    var sink = DiagnosticSink.init("", null);
    const long = try std.testing.allocator.alloc(u8, 100_000);
    defer std.testing.allocator.free(long);
    @memset(long, 'x');
    for (0..100) |_| sink.addPrimaryDiagnostic(.{ .kind = .generic, .err = error.UnifyMismatch, .name = long });
    const shown = sink.primaryDiagnostics();
    try std.testing.expectEqual(4096, shown[0].name.?.len);
    try std.testing.expect(std.mem.endsWith(u8, shown[0].name.?, "x…"));
    try std.testing.expectEqualStrings("…", shown[99].name.?);
}

test "what a check puts aside takes no room from its last diagnostic" {
    var sink = DiagnosticSink.init("", null);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    sink.passing = arena.allocator();
    sink.setDiagnostic(.{ .kind = .generic, .err = error.UnifyMismatch, .name = "first" });
    const first = sink.getDiagnostic();
    for (0..10_000) |_| {
        sink.setDiagnostic(.{ .kind = .generic, .err = error.UnifyMismatch, .name = "another" });
    }
    sink.restoreDiagnostic(first);
    sink.endPassing();
    arena.deinit();
    try std.testing.expectEqualStrings("first", sink.getDiagnostic().?.name.?);
    // Again, from where it is now.
    sink.endPassing();
    try std.testing.expectEqualStrings("first", sink.getDiagnostic().?.name.?);
}
