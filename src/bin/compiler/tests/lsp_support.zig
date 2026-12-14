const std = @import("std");
const lsp = @import("lsp");
const mm0 = @import("mm0");
const lsp_server = @import("../lsp.zig");
const types = lsp.types.flat;
const CodeActionResult = lsp.ResultType("textDocument/codeAction");
const CodeActionItems = @typeInfo(CodeActionResult).optional.child;
const CodeActionItem = @typeInfo(CodeActionItems).pointer.child;
const Handler = lsp_server.Handler;

pub const TestTransport = struct {
    transport: lsp.Transport = .{ .vtable = &vtable },
    messages: [64][]const u8 = undefined,
    message_count: usize = 0,
    // Backs the copies made in `writeJsonMessage`: the caller's `message`
    // buffer is transient (freed once the write returns), so storing the slice
    // directly would leave `messages` dangling by the time a test asserts on
    // it. Deliberately page_allocator-backed and never freed — test-lifetime
    // storage outside the testing allocator's leak accounting.
    storage: std.heap.ArenaAllocator =
        std.heap.ArenaAllocator.init(std.heap.page_allocator),

    const vtable: lsp.Transport.VTable = .{
        .readJsonMessage = readJsonMessage,
        .writeJsonMessage = writeJsonMessage,
    };

    pub fn clearMessages(self: *TestTransport) void {
        self.message_count = 0;
    }

    pub fn containsMessage(self: *const TestTransport, needle: []const u8) bool {
        for (self.messages[0..self.message_count]) |message| {
            if (std.mem.containsAtLeast(u8, message, 1, needle)) {
                return true;
            }
        }
        return false;
    }

    /// Fail unless messages holding each of `needles` were written in
    /// that order.
    pub fn expectInOrder(self: *const TestTransport, needles: []const []const u8) !void {
        var next: usize = 0;
        for (self.messages[0..self.message_count]) |message| {
            if (next == needles.len) break;
            if (std.mem.containsAtLeast(u8, message, 1, needles[next])) next += 1;
        }
        if (next != needles.len) {
            std.debug.print("no message holds {s} after the earlier ones\n", .{needles[next]});
            return error.TestExpectedEqual;
        }
    }

    /// Whether the last diagnostics set published for `uri` is empty.
    pub fn lastPublishedNone(transport: *const TestTransport, uri: []const u8) bool {
        var key_buffer: [256]u8 = undefined;
        const key = std.fmt.bufPrint(&key_buffer, "\"uri\":\"{s}\"", .{uri}) catch unreachable;
        var index = transport.message_count;
        while (index > 0) {
            index -= 1;
            const message = transport.messages[index];
            if (!std.mem.containsAtLeast(u8, message, 1, "publishDiagnostics")) continue;
            if (!std.mem.containsAtLeast(u8, message, 1, key)) continue;
            return std.mem.containsAtLeast(u8, message, 1, "\"diagnostics\":[]");
        }
        return false;
    }

    /// Whether the first URI each message names is one of `uris`; the
    /// first that is not is printed.
    pub fn publishedOnlyFor(transport: *const TestTransport, uris: []const []const u8) bool {
        const field = "\"uri\":\"";
        for (transport.messages[0..transport.message_count]) |message| {
            const start = std.mem.indexOf(u8, message, field) orelse continue;
            const rest = message[start + field.len ..];
            const uri = rest[0 .. std.mem.indexOfScalar(u8, rest, '"') orelse rest.len];
            for (uris) |known| {
                if (std.mem.eql(u8, uri, known)) break;
            } else {
                std.debug.print("message names an unknown URI: {s}\n", .{uri});
                return false;
            }
        }
        return true;
    }

    /// Whether an empty diagnostics set was published for `uri`.
    pub fn publishedNone(transport: *const TestTransport, uri: []const u8) bool {
        for (transport.messages[0..transport.message_count]) |message| {
            if (!std.mem.containsAtLeast(u8, message, 1, uri)) continue;
            if (std.mem.containsAtLeast(u8, message, 1, "\"diagnostics\":[]")) {
                return true;
            }
        }
        return false;
    }

    /// Whether a message about `uri` holding `needle` was written.
    pub fn published(
        transport: *const TestTransport,
        uri: []const u8,
        needle: []const u8,
    ) bool {
        for (transport.messages[0..transport.message_count]) |message| {
            if (!std.mem.containsAtLeast(u8, message, 1, uri)) continue;
            if (std.mem.containsAtLeast(u8, message, 1, needle)) return true;
        }
        return false;
    }

    /// The ranges of the last diagnostics set the transport saw for `uri`.
    pub fn publishedRanges(
        transport: *const TestTransport,
        arena: std.mem.Allocator,
        uri: []const u8,
    ) ![]const types.Range {
        const Published = struct {
            params: struct {
                uri: []const u8,
                diagnostics: []const struct { range: types.Range },
            },
        };
        var ranges: ?[]const types.Range = null;
        for (transport.messages[0..transport.message_count]) |message| {
            if (!std.mem.containsAtLeast(u8, message, 1, "publishDiagnostics")) continue;
            const parsed = try std.json.parseFromSliceLeaky(
                Published,
                arena,
                message,
                .{ .ignore_unknown_fields = true },
            );
            if (!std.mem.eql(u8, parsed.params.uri, uri)) continue;
            const out = try arena.alloc(types.Range, parsed.params.diagnostics.len);
            for (parsed.params.diagnostics, out) |diagnostic, *range| range.* = diagnostic.range;
            ranges = out;
        }
        return ranges orelse error.ExpectedDiagnostics;
    }

    pub fn readJsonMessage(
        _: *lsp.Transport,
        _: std.Io,
        _: std.mem.Allocator,
    ) lsp.Transport.ReadError![]u8 {
        return error.EndOfStream;
    }

    pub fn writeJsonMessage(
        transport: *lsp.Transport,
        _: std.Io,
        message: []const u8,
    ) lsp.Transport.WriteError!void {
        const self: *TestTransport = @fieldParentPtr(
            "transport",
            transport,
        );
        if (self.message_count >= self.messages.len) unreachable;
        const copy = self.storage.allocator().dupe(u8, message) catch
            unreachable;
        self.messages[self.message_count] = copy;
        self.message_count += 1;
    }
};

/// A handler with the transport it writes to and an arena for requests.
pub const Session = struct {
    transport: TestTransport,
    handler: Handler,
    arena_state: std.heap.ArenaAllocator,
    /// Whether changed documents are left pending (`analyzeLater`).
    later: bool,

    /// A session served as the native server serves one, with every
    /// analysis run to its end as soon as it is pending.
    pub fn init(self: *Session) void {
        self.initServed(.{ .queued = .{ .context = self, .stopFn = neverStop } });
    }

    /// A session served as the browser worker serves one.
    pub fn initSerial(self: *Session) void {
        self.initServed(.serial);
    }

    /// A browser-worker session whose handler and requests allocate from
    /// `allocator`.
    pub fn initSerialWith(self: *Session, allocator: std.mem.Allocator) void {
        self.initAllocating(allocator, .serial);
    }

    fn initServed(self: *Session, host: lsp_server.Host) void {
        self.initAllocating(std.testing.allocator, host);
    }

    fn initAllocating(self: *Session, allocator: std.mem.Allocator, host: lsp_server.Host) void {
        self.later = false;
        self.transport = .{};
        self.handler = Handler.init(
            allocator,
            std.testing.io,
            &self.transport.transport,
            host,
        );
        self.arena_state = std.heap.ArenaAllocator.init(allocator);
    }

    pub fn deinit(self: *Session) void {
        self.handler.deinit();
        self.arena_state.deinit();
    }

    pub fn arena(self: *Session) std.mem.Allocator {
        return self.arena_state.allocator();
    }

    /// Open the document `uri` with `text`, as a client does.
    pub fn open(self: *Session, uri: []const u8, text: []const u8) !void {
        try self.handler.@"textDocument/didOpen"(self.arena(), .{ .textDocument = .{
            .uri = uri,
            .languageId = .{ .custom_value = "aufbau" },
            .version = 1,
            .text = text,
        } });
        try self.settle();
    }

    /// Replace the text of the open document `uri`.
    pub fn change(self: *Session, uri: []const u8, version: i32, text: []const u8) !void {
        try self.handler.@"textDocument/didChange"(self.arena(), .{
            .textDocument = .{ .uri = uri, .version = version },
            .contentChanges = &.{
                .{ .text_document_content_change_whole_document = .{ .text = text } },
            },
        });
        try self.settle();
    }

    /// Close the document `uri`.
    pub fn close(self: *Session, uri: []const u8) !void {
        try self.handler.@"textDocument/didClose"(self.arena(), .{
            .textDocument = .{ .uri = uri },
        });
        try self.settle();
    }

    /// The answer to a code-action request at the first `needle` of `text`,
    /// the text of the document `uri`.
    pub fn codeActionsAt(
        self: *Session,
        uri: []const u8,
        text: []const u8,
        needle: []const u8,
    ) !CodeActionResult {
        const result = try self.handler.@"textDocument/codeAction"(
            self.arena(),
            try codeActionParamsAt(uri, text, needle),
        );
        // A search that ran left its marker's diagnostic to publish.
        try self.settle();
        return result;
    }

    /// The code actions offered there, of which there must be some.
    pub fn codeActions(
        self: *Session,
        uri: []const u8,
        text: []const u8,
        needle: []const u8,
    ) ![]const CodeActionItem {
        return expectCodeActionItems(try self.codeActionsAt(uri, text, needle));
    }

    // What the handler keeps, read here and nowhere else in the tests.

    /// The text of the open document at `uri`.
    pub fn documentText(self: *const Session, uri: []const u8) []const u8 {
        return self.handler.docs.get(uri).?.text;
    }

    /// The unit kept for the root whose proof file is `proof_uri`.
    fn unitOfProof(self: *const Session, proof_uri: []const u8) ?*const UnitState {
        var it = self.handler.units.valueIterator();
        while (it.next()) |state| {
            if (std.mem.eql(u8, state.*.proof_uri, proof_uri)) return state.*;
        }
        return null;
    }

    /// Where the search results kept for `proof_uri` lie; null when none
    /// are kept. Two requests answered from one search see one address.
    pub fn searchResults(self: *const Session, proof_uri: []const u8) ?[*]const Suggestion {
        const state = self.unitOfProof(proof_uri) orelse return null;
        const kept = state.search orelse return null;
        return kept.suggestions.ptr;
    }

    /// How many markers of `proof_uri` have a search outcome recorded.
    pub fn searchOutcomes(self: *const Session, proof_uri: []const u8) usize {
        const state = self.unitOfProof(proof_uri) orelse return 0;
        return state.outcomes.items.len;
    }

    /// The first search outcome recorded for `proof_uri`.
    pub fn searchOutcome(self: *const Session, proof_uri: []const u8) SearchStatus {
        return self.unitOfProof(proof_uri).?.outcomes.items[0].status;
    }

    /// The roots with a unit kept.
    pub fn keptUnits(self: *const Session) usize {
        return self.handler.units.count();
    }

    /// The proof checks so far: run, replayed from the memo, and kept in it.
    pub fn checks(self: *const Session) Checks {
        const memo = &self.handler.check_memo;
        return .{ .run = memo.misses, .replayed = memo.hits, .kept = memo.entries.count() };
    }

    const Suggestion = mm0.CompilerSupport.Search.SourceSuggestion;
    const SearchStatus = mm0.CompilerSupport.Search.SearchStatus;
    const Checks = struct { run: usize, replayed: usize, kept: usize };
    const UnitState = @typeInfo(@FieldType(@FieldType(Handler, "units").KV, "value")).pointer.child;

    /// Where the joined theory that requests on the root `mm0_uri` read lies.
    pub fn joinedTheory(self: *const Session, mm0_uri: []const u8) *const u8 {
        return &self.handler.units.get(mm0_uri).?.unit.mm0.joined.text[0];
    }

    /// The text of the theory file `file_uri` that requests on the root
    /// `mm0_uri` read.
    pub fn theoryFileText(self: *const Session, mm0_uri: []const u8, file_uri: []const u8) ![]const u8 {
        for (self.handler.units.get(mm0_uri).?.unit.mm0.files) |file| {
            if (std.mem.eql(u8, file.uri, file_uri)) return file.text;
        }
        return error.FileNotInUnit;
    }

    /// Leave documents that change pending until the test runs their
    /// analyses itself.
    pub fn analyzeLater(self: *Session) void {
        self.later = true;
    }

    /// Run the pending analyses, as the native server does once no input
    /// is waiting.
    pub fn settle(self: *Session) !void {
        if (!self.later) try self.handler.analyzePending();
    }

    pub fn neverStop(_: *anyopaque) bool {
        return false;
    }
};

pub fn testPosition(text: []const u8, needle: []const u8) !types.Position {
    const offset = std.mem.indexOf(u8, text, needle) orelse {
        return error.MissingNeedle;
    };
    return lsp.offsets.indexToPosition(text, offset, .@"utf-16");
}

pub fn testLastPosition(text: []const u8, needle: []const u8) !types.Position {
    const offset = std.mem.lastIndexOf(u8, text, needle) orelse {
        return error.MissingNeedle;
    };
    return lsp.offsets.indexToPosition(text, offset, .@"utf-16");
}

pub fn expectRangeText(
    text: []const u8,
    range: types.Range,
    expected: []const u8,
) !void {
    const loc = lsp.offsets.rangeToLoc(text, range, .@"utf-16");
    try std.testing.expectEqualStrings(expected, text[loc.start..loc.end]);
}

pub fn expectDefinitionLocation(
    result: lsp.ResultType("textDocument/definition"),
) !types.Location {
    const value = result orelse return error.ExpectedDefinition;
    return switch (value) {
        .definition => |definition| switch (definition) {
            .location => |location| location,
            else => error.ExpectedDefinitionLocation,
        },
        else => error.ExpectedDefinitionLocation,
    };
}

pub fn expectImplementationLocation(
    result: lsp.ResultType("textDocument/implementation"),
) !types.Location {
    const value = result orelse return error.ExpectedImplementation;
    return switch (value) {
        .definition => |definition| switch (definition) {
            .location => |location| location,
            else => error.ExpectedImplementationLocation,
        },
        else => error.ExpectedImplementationLocation,
    };
}

pub fn expectDocumentSymbols(
    result: lsp.ResultType("textDocument/documentSymbol"),
) ![]const types.DocumentSymbol {
    const value = result orelse return error.ExpectedDocumentSymbols;
    return switch (value) {
        .document_symbols => |symbols| symbols,
        else => error.ExpectedDocumentSymbols,
    };
}

pub fn expectCodeActionItems(
    result: CodeActionResult,
) ![]const CodeActionItem {
    return result orelse error.ExpectedCodeActions;
}

pub fn codeActionSingleEdit(
    action: types.CodeAction,
    uri: []const u8,
) ?types.TextEdit {
    const workspace_edit = action.edit orelse return null;
    const changes = workspace_edit.changes orelse return null;
    const edits = changes.map.get(uri) orelse return null;
    if (edits.len != 1) return null;
    return edits[0];
}

pub fn codeActionParamsAt(
    uri: []const u8,
    text: []const u8,
    needle: []const u8,
) !types.CodeActionParams {
    const position = try testPosition(text, needle);
    return .{
        .textDocument = .{ .uri = uri },
        .range = .{ .start = position, .end = position },
        .context = .{ .diagnostics = &.{} },
    };
}

pub const lsp_navigation_mm0_text =
    \\provable sort wff;
    \\term top: wff;
    \\axiom top_i: $ top $;
    \\axiom keep: $ top $ > $ top $;
    \\theorem main: $ top $ > $ top $;
;

pub const lsp_navigation_proof_text =
    \\main
    \\----
    \\l1: $ top $ by top_i []
    \\l2: $ top $ by keep [l1]
;

pub fn putLspNavigationDocuments(
    handler: *Handler,
    mm0_uri: []const u8,
    proof_uri: []const u8,
) !void {
    try handler.putDocument(mm0_uri, lsp_navigation_mm0_text, 1);
    try handler.putDocument(proof_uri, lsp_navigation_proof_text, 1);
}

pub const lsp_search_mm0_text =
    \\provable sort wff;
    \\term top: wff;
    \\axiom top_i: $ top $;
    \\axiom keep: $ top $ > $ top $;
    \\theorem main: $ top $ > $ top $;
;

pub const lsp_import_lib_text =
    \\provable sort wff;
    \\term top: wff;
    \\axiom top_i: $ top $;
;

pub const lsp_import_main_text =
    \\import "lib.mm0";
    \\theorem main: $ top $;
;

pub const lsp_import_proof_text =
    \\main
    \\----
    \\l1: $ top $ by top_i []
;
