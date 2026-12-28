//! What the language server tells the client about each file: the
//! diagnostics of an analysis, published on the files they lie in, and
//! the record of what each analysis read and published. `Handler` names
//! these as its own methods.

const std = @import("std");
const lsp = @import("lsp");
const mm0 = @import("mm0");
const protocol = @import("./protocol.zig");
const handler_mod = @import("../lsp.zig");
const uri_names = @import("./uris.zig");
const unit_mod = @import("./unit.zig");
const unit_state = @import("./unit_state.zig");

const types = lsp.types.flat;
const ArenaAllocator = mm0.ArenaAllocator;
const Handler = handler_mod.Handler;
const HoleInferenceSink = mm0.CompilerSupport.Context.HoleInferenceSink;
const LocatedDiagnostic = protocol.LocatedDiagnostic;
const LSP_SERVER_NAME = protocol.SERVER_NAME;
const Search = mm0.CompilerSupport.Search;
const Unit = unit_mod.Unit;
const UnitFailure = unit_mod.UnitFailure;
const UnitRoots = uri_names.UnitRoots;
const UnitSide = unit_mod.UnitSide;
const UnitState = unit_state.UnitState;
const documentKind = uri_names.documentKind;
const outcomeForPlaceholder = unit_state.outcomeForPlaceholder;
const pathToUri = uri_names.pathToUri;
const siblingPathForMm0 = uri_names.siblingPathForMm0;
const siblingPathForProof = uri_names.siblingPathForProof;
const uriToPath = uri_names.uriToPath;
const zeroRange = protocol.zeroRange;
const AnalysisOutcome = @import("./analysis.zig").AnalysisOutcome;

/// What the analysis of one open document touched: the other files it read
/// (so the document is analysed again when one of them changes) and the
/// closed files it published diagnostics for (so those are cleared when they
/// drop out).
pub const Report = struct {
    deps: []const []const u8,
    published: []const []const u8,

    pub fn deinit(self: *Report, allocator: std.mem.Allocator) void {
        freeUriList(allocator, self.deps);
        freeUriList(allocator, self.published);
        self.* = undefined;
    }
};

pub fn dupeUriList(
    allocator: std.mem.Allocator,
    uris: []const []const u8,
) ![]const []const u8 {
    const owned = try allocator.alloc([]const u8, uris.len);
    var filled: usize = 0;
    errdefer {
        for (owned[0..filled]) |uri| allocator.free(uri);
        allocator.free(owned);
    }
    for (uris, 0..) |uri, index| {
        owned[index] = try allocator.dupe(u8, uri);
        filled = index + 1;
    }
    return owned;
}

pub fn freeUriList(allocator: std.mem.Allocator, uris: []const []const u8) void {
    for (uris) |uri| allocator.free(uri);
    allocator.free(uris);
}

pub fn uriListContains(uris: []const []const u8, uri: []const u8) bool {
    for (uris) |candidate| {
        if (std.mem.eql(u8, candidate, uri)) return true;
    }
    return false;
}

/// Does the open document at `uri` report its own diagnostics (a `.mm0`
/// file, or a `.auf` file with a sibling theory)? A root's analysis
/// leaves such files alone; it publishes for closed files and for
/// library proof files that have no analysis of their own.
pub fn ownsDiagnostics(
    self: *Handler,
    arena: std.mem.Allocator,
    uri: []const u8,
) bool {
    if (!self.docs.contains(uri)) return false;
    const path = uriToPath(arena, uri) catch return true;
    return switch (documentKind(path)) {
        .mm0, .other => true,
        // The analysis of the theory it is for reports on it.
        .script => false,
        .proof => blk: {
            const mm0_path = siblingPathForProof(arena, path) catch
                break :blk true;
            break :blk self.sources().exists(arena, mm0_path);
        },
    };
}

/// Publish the diagnostics of one analysis, each on the file it lies
/// in. The roots always receive a set (an empty one clears them); other
/// files receive theirs only when they do not report on themselves
/// (`ownsDiagnostics`), and closed ones only when there is something to
/// report and the analysis checked them. Records what the analysis read
/// and published under `record_uri`.
pub fn publishUnitDiagnostics(
    self: *Handler,
    arena: std.mem.Allocator,
    record_uri: []const u8,
    unit: *const Unit,
    outcome: AnalysisOutcome,
    primary: []const mm0.CompilerDiagnostic,
    warnings: []const mm0.CompilerDiagnostic,
    extra: ?mm0.CompilerDiagnostic,
    proof_omitted: ?mm0.CompilerDiagnostic,
    mm0_omitted: ?mm0.CompilerDiagnostic,
    extra_located: []const LocatedDiagnostic,
) !void {
    var converter = protocol.RangeConverter{
        .arena = arena,
        .encoding = self.offset_encoding,
    };
    var all = std.ArrayListUnmanaged(LocatedDiagnostic).empty;
    try all.appendSlice(arena, try protocol.locateCompilerDiagnostics(
        &converter,
        unit.diagnosticContext(),
        primary,
        warnings,
        extra,
        proof_omitted,
        mm0_omitted,
    ));
    for (unit.failures) |failure| try all.append(arena, .{
        .uri = failure.file.uri,
        .version = failure.file.version,
        .diagnostic = try failureDiagnostic(&converter, failure),
    });
    try all.appendSlice(arena, extra_located);

    var published = std.ArrayListUnmanaged([]const u8).empty;
    for (try unit.allFiles(arena)) |target| {
        const is_root = unit.isRootUri(target.uri);
        var diagnostics = std.ArrayListUnmanaged(types.Diagnostic).empty;
        for (all.items) |located| {
            if (!std.mem.eql(u8, located.uri, target.uri)) continue;
            try diagnostics.append(arena, located.diagnostic);
        }
        if (is_root) {
            try publishDiagnostics(
                self,
                arena,
                target.uri,
                target.version,
                diagnostics.items,
            );
            continue;
        }
        // A closed file is left alone when it has nothing to report, or
        // when its proofs are not yet checked: what it shows stays until
        // they are. An open library file always receives the root's
        // view, which also clears the note its own analysis left ("no
        // sibling theory").
        if (!self.docs.contains(target.uri) and
            (diagnostics.items.len == 0 or outcome == .own_checked))
        {
            continue;
        }
        if (self.ownsDiagnostics(arena, target.uri)) continue;
        try publishDiagnostics(
            self,
            arena,
            target.uri,
            target.version,
            diagnostics.items,
        );
        try published.append(arena, target.uri);
    }

    // The closed files published for before stay so until the check of
    // the rest says otherwise.
    if (outcome == .own_checked) if (self.reports.get(record_uri)) |record| {
        for (record.published) |uri| {
            if (uriListContains(published.items, uri)) continue;
            try published.append(arena, uri);
        }
    };
    try storeReport(
        self,
        arena,
        record_uri,
        try unit.deps(arena),
        published.items,
    );
}

fn failureDiagnostic(converter: *protocol.RangeConverter, failure: UnitFailure) !types.Diagnostic {
    return .{
        .range = try converter.range(failure.file.text, .{
            .start = failure.span.start,
            .end = failure.span.end,
        }),
        .severity = .Error,
        .source = LSP_SERVER_NAME,
        .message = .{ .string = failure.message },
    };
}

/// Publish what is wrong with the script `uri` of `unit`, and nothing else
/// of the unit.
pub fn publishScriptDiagnostics(
    self: *Handler,
    arena: std.mem.Allocator,
    uri: []const u8,
    unit: *const Unit,
) !void {
    var converter = protocol.RangeConverter{
        .arena = arena,
        .encoding = self.offset_encoding,
    };
    var diagnostics = std.ArrayListUnmanaged(types.Diagnostic).empty;
    for (unit.failures) |failure| {
        if (!std.mem.eql(u8, failure.file.uri, uri)) continue;
        try diagnostics.append(arena, try failureDiagnostic(&converter, failure));
    }
    try publishDiagnostics(self, arena, uri, self.docs.get(uri).?.version, diagnostics.items);
}

/// Record the files the analysis of `root_uri` is about to check, so
/// that a request about one finds the unit meanwhile.
pub fn recordUnitFiles(
    self: *Handler,
    arena: std.mem.Allocator,
    root_uri: []const u8,
    unit: *const Unit,
) !void {
    const published: []const []const u8 =
        if (self.reports.get(root_uri)) |record| record.published else &.{};
    try storeReport(self, arena, root_uri, try unit.deps(arena), published);
}

/// Clear what the analysis of `root_uri` published for `uri`, which it no
/// longer does. Says whether it did: what `uri` shows by now is its own or
/// another root's when either reports on it.
fn withdraw(
    self: *Handler,
    arena: std.mem.Allocator,
    root_uri: []const u8,
    uri: []const u8,
) !bool {
    if (self.ownsDiagnostics(arena, uri)) return false;
    var it = self.reports.iterator();
    while (it.next()) |entry| {
        if (std.mem.eql(u8, entry.key_ptr.*, root_uri)) continue;
        if (uriListContains(entry.value_ptr.published, uri)) return false;
    }
    try self.clearDiagnostics(arena, uri, null);
    return true;
}

/// Replace the record for `root_uri`, clearing diagnostics on files the
/// previous analysis published for but this one did not. Open files it no
/// longer reads are left to `reportOnLetGo`.
pub fn storeReport(
    self: *Handler,
    arena: std.mem.Allocator,
    root_uri: []const u8,
    deps: []const []const u8,
    published: []const []const u8,
) !void {
    const owned_deps = try dupeUriList(self.allocator, deps);
    errdefer freeUriList(self.allocator, owned_deps);
    const owned_published = try dupeUriList(self.allocator, published);
    errdefer freeUriList(self.allocator, owned_published);

    const gop = try self.reports.getOrPut(self.allocator, root_uri);
    if (gop.found_existing) {
        for (gop.value_ptr.published) |old| {
            if (uriListContains(published, old)) continue;
            _ = try withdraw(self, arena, root_uri, old);
        }
        for (gop.value_ptr.deps) |old| {
            if (uriListContains(deps, old) or !self.docs.contains(old)) continue;
            const owned = try self.allocator.dupe(u8, old);
            errdefer self.allocator.free(owned);
            try self.let_go.append(self.allocator, owned);
        }
        gop.value_ptr.deinit(self.allocator);
    } else {
        errdefer _ = self.reports.remove(root_uri);
        gop.key_ptr.* = try self.allocator.dupe(u8, root_uri);
    }
    gop.value_ptr.* = .{ .deps = owned_deps, .published = owned_published };
}

/// Drop the record for `root_uri`, clearing what it published. An open
/// script it was the last to report on now reports on itself.
pub fn forgetUnit(
    self: *Handler,
    arena: std.mem.Allocator,
    root_uri: []const u8,
) !void {
    const removed = self.reports.fetchRemove(root_uri) orelse return;
    var record = removed.value;
    defer {
        record.deinit(self.allocator);
        self.allocator.free(removed.key);
    }
    for (record.published) |uri| {
        if (try withdraw(self, arena, root_uri, uri) and self.docs.contains(uri)) {
            try self.analyzeSoon(arena, uri);
        }
    }
}

/// Has some root's analysis published for `uri`, a file besides its roots?
pub fn isPublished(self: *Handler, uri: []const u8) bool {
    var it = self.reports.valueIterator();
    while (it.next()) |report| {
        if (uriListContains(report.published, uri)) return true;
    }
    return false;
}

/// Is `uri` read by some root's analysis?
pub fn isDependency(self: *Handler, uri: []const u8) bool {
    var it = self.reports.iterator();
    while (it.next()) |entry| {
        if (uriListContains(entry.value_ptr.deps, uri)) return true;
    }
    return false;
}

/// The roots whose analyses read `uri`, copied into `arena` (analysing
/// them rewrites the records).
pub fn dependentRoots(
    self: *Handler,
    arena: std.mem.Allocator,
    uri: []const u8,
) ![]const []const u8 {
    var roots = std.ArrayListUnmanaged([]const u8).empty;
    var it = self.reports.iterator();
    while (it.next()) |entry| {
        if (!uriListContains(entry.value_ptr.deps, uri)) continue;
        try roots.append(arena, try arena.dupe(u8, entry.key_ptr.*));
    }
    return roots.items;
}

pub fn publishMessageDiagnostic(
    self: *Handler,
    arena: std.mem.Allocator,
    uri: []const u8,
    version: ?i32,
    text: []const u8,
    message: []const u8,
) !void {
    const diagnostics = try arena.alloc(types.Diagnostic, 1);
    diagnostics[0] = .{
        .range = zeroRange(text, self.offset_encoding),
        .severity = .Error,
        .source = LSP_SERVER_NAME,
        .message = .{ .string = message },
    };
    try publishDiagnostics(self, arena, uri, version, diagnostics);
}

pub fn clearDiagnostics(
    self: *Handler,
    arena: std.mem.Allocator,
    uri: []const u8,
    version: ?i32,
) !void {
    try publishDiagnostics(self, arena, uri, version, &.{});
}

fn publishDiagnostics(
    self: *Handler,
    arena: std.mem.Allocator,
    uri: []const u8,
    version: ?i32,
    diagnostics: []const types.Diagnostic,
) !void {
    const shown = try arena.dupe(types.Diagnostic, diagnostics);
    for (shown) |*diagnostic| {
        const related = try arena.dupe(
            types.DiagnosticRelatedInformation,
            diagnostic.relatedInformation orelse continue,
        );
        for (related) |*info| info.location.uri = self.clientUri(info.location.uri);
        diagnostic.relatedInformation = related;
    }
    try self.transport.writeNotification(
        self.io,
        arena,
        "textDocument/publishDiagnostics",
        types.PublishDiagnosticsParams,
        .{
            .uri = self.clientUri(uri),
            .version = version,
            .diagnostics = shown,
        },
        .{ .emit_null_optional_fields = false },
    );
}
