//! Multi-file `.mm0` sources: `import "file";` scanning and joining.
//!
//! `import` is not part of MM0 (mm0-c never sees it); mm0-rs resolves it by
//! textual inclusion (`mm0-rs join`). This module reproduces those
//! semantics in the frontend so the parsers keep seeing a single
//! source string:
//!
//! - imports are resolved relative to the importing file, depth first, in
//!   post-order: an imported file's text replaces the `import` statement;
//! - a file already joined is not joined again (a diamond A -> {B, C} -> D
//!   includes D once, where it is first reached);
//! - an import cycle is an error.
//!
//! The joined text comes with a [`SourceMap`] that maps joined offsets back
//! to (file, offset) so diagnostics can name the file they belong to. How a
//! file is found is the caller's business: the [`Resolver`] is injected
//! (filesystem for the CLI, a host callback for the editor).
//!
//! Proof files (`.auf`) get the same treatment with `include "file";`, a
//! line-level item that splices a file of proof-local items (lemmas, local
//! defs, notation) at that position. Includes are not deduplicated: an item
//! is anchored where its `include` sits, so including a file twice is
//! including its items twice. Cycles are still an error.
//!
//! The tactics a theory writes for itself are in `<stem>.lua` beside its
//! `<stem>.mm0`. Those files are found with a unit (`loadUnit`), not joined:
//! each is a program of its own (`tactics.zig`).
const std = @import("std");
const ArenaAllocator = @import("./arena_allocator.zig").ArenaAllocator;
const builtin = @import("builtin");
const Diag = @import("./diag.zig");

pub const Span = struct {
    start: usize,
    end: usize,
};

/// One `import "spec";` (`.mm0`) or `include "spec";` (`.auf`) statement
/// in a source text.
pub const ImportStmt = struct {
    /// The whole statement, keyword through `;`.
    span: Span,
    /// The string contents (no quotes).
    spec: []const u8,
    /// The quoted string, quotes included.
    spec_span: Span,
};

pub const ScanError = error{
    /// The keyword not followed by a `"..."` string and a `;`.
    MalformedImport,
    /// The `"..."` string of a statement never closes.
    UnterminatedString,
} || std.mem.Allocator.Error;

/// Which file kind a scanner or joiner works on. The two differ in the
/// statement it looks for and in how the rest of the text is skipped:
/// `.mm0` statements end at `;` (so `import` may sit anywhere a statement
/// may), `.auf` items are line based (so `include` must start a line).
pub const Syntax = enum {
    mm0,
    auf,

    pub fn keyword(self: Syntax) []const u8 {
        return switch (self) {
            .mm0 => "import",
            .auf => "include",
        };
    }
};

pub const Scanner = struct {
    src: []const u8,
    syntax: Syntax,
    pos: usize = 0,
    /// The span of the token a scan error refers to.
    error_span: ?Span = null,

    pub fn init(src: []const u8, syntax: Syntax) Scanner {
        return .{ .src = src, .syntax = syntax };
    }

    /// Advance to the next `import`/`include` statement and return it,
    /// skipping everything else. Returns null at end of input. An
    /// unterminated `$...$` math string ends the scan (the rest of the text
    /// is left for the real parser to diagnose).
    pub fn next(self: *Scanner) ScanError!?ImportStmt {
        switch (self.syntax) {
            .mm0 => while (true) {
                self.skipWhitespaceAndComments();
                if (self.pos >= self.src.len) return null;
                if (std.mem.eql(u8, self.peekWord(), "import")) {
                    return try self.parseImport();
                }
                self.skipStatement();
            },
            .auf => {
                if (!self.spellsInclude()) return null;
                while (true) {
                    if (self.pos != 0 and self.src[self.pos - 1] != '\n') {
                        self.skipLine();
                    }
                    if (self.pos >= self.src.len) return null;
                    self.skipHorizontalSpace();
                    if (self.startsInclude()) return try self.parseImport();
                    self.skipLine();
                }
            },
        }
    }

    /// Whether the text ahead spells `include "` anywhere. Without it there
    /// is no include left to look for, which is the usual case: proof files
    /// are large and seldom include anything. Every include has a `"`, so
    /// one byte scan for it finds every candidate.
    fn spellsInclude(self: *const Scanner) bool {
        var from = self.pos;
        while (std.mem.indexOfScalarPos(u8, self.src, from, '"')) |quote| {
            const before = std.mem.trimEnd(u8, self.src[self.pos..quote], " \t");
            if (std.mem.endsWith(u8, before, "include")) return true;
            from = quote + 1;
        }
        return false;
    }

    /// `include` followed by a `"`: a line whose first word is `include`
    /// but which is not followed by a string is an ordinary item (a
    /// theorem block may be named `include`).
    fn startsInclude(self: *const Scanner) bool {
        if (!std.mem.eql(u8, self.peekWord(), "include")) return false;
        var i = self.pos + "include".len;
        while (i < self.src.len and (self.src[i] == ' ' or self.src[i] == '\t')) {
            i += 1;
        }
        return i < self.src.len and self.src[i] == '"';
    }

    fn parseImport(self: *Scanner) ScanError!ImportStmt {
        const start = self.pos;
        self.pos += self.syntax.keyword().len;
        self.skipWhitespaceAndComments();
        if (self.pos >= self.src.len or self.src[self.pos] != '"') {
            self.error_span = .{ .start = start, .end = self.pos };
            return error.MalformedImport;
        }
        const quote_start = self.pos;
        self.pos += 1;
        while (self.pos < self.src.len and self.src[self.pos] != '"') {
            self.pos += 1;
        }
        if (self.pos >= self.src.len) {
            self.error_span = .{ .start = quote_start, .end = self.src.len };
            return error.UnterminatedString;
        }
        const spec = self.src[quote_start + 1 .. self.pos];
        self.pos += 1;
        const quote_end = self.pos;
        // No file path holds a NUL byte, and the OS calls assert on one.
        if (std.mem.indexOfScalar(u8, spec, 0) != null) {
            self.error_span = .{ .start = quote_start, .end = quote_end };
            return error.MalformedImport;
        }
        self.skipWhitespaceAndComments();
        if (self.pos >= self.src.len or self.src[self.pos] != ';') {
            self.error_span = .{ .start = start, .end = quote_end };
            return error.MalformedImport;
        }
        self.pos += 1;
        return .{
            .span = .{ .start = start, .end = self.pos },
            .spec = spec,
            .spec_span = .{ .start = quote_start, .end = quote_end },
        };
    }

    /// Skip to just past the next statement-terminating `;`, stepping over
    /// `$...$` math strings (which may contain `;`) and comments.
    fn skipStatement(self: *Scanner) void {
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            if (ch == '$') {
                self.skipMathString();
            } else if (ch == '-' and
                self.pos + 1 < self.src.len and
                self.src[self.pos + 1] == '-')
            {
                self.skipWhitespaceAndComments();
            } else {
                self.pos += 1;
                if (ch == ';') return;
            }
        }
    }

    /// Skip to the start of the next line, stepping over `$...$` math
    /// strings (which may span lines) and comments.
    fn skipLine(self: *Scanner) void {
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            if (ch == '$') {
                self.skipMathString();
            } else if (ch == '-' and
                self.pos + 1 < self.src.len and
                self.src[self.pos + 1] == '-')
            {
                while (self.pos < self.src.len and self.src[self.pos] != '\n') {
                    self.pos += 1;
                }
            } else {
                self.pos += 1;
                if (ch == '\n') return;
            }
        }
    }

    /// At a `$`: skip past the closing `$`. An unterminated string consumes
    /// the rest of the input, which ends the scan.
    fn skipMathString(self: *Scanner) void {
        self.pos += 1;
        while (self.pos < self.src.len and self.src[self.pos] != '$') {
            self.pos += 1;
        }
        if (self.pos < self.src.len) self.pos += 1;
    }

    fn skipHorizontalSpace(self: *Scanner) void {
        while (self.pos < self.src.len and
            (self.src[self.pos] == ' ' or self.src[self.pos] == '\t'))
        {
            self.pos += 1;
        }
    }

    fn skipWhitespaceAndComments(self: *Scanner) void {
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            if (ch == ' ' or ch == '\t' or ch == '\n' or ch == '\r') {
                self.pos += 1;
            } else if (ch == '-' and
                self.pos + 1 < self.src.len and
                self.src[self.pos + 1] == '-')
            {
                while (self.pos < self.src.len and self.src[self.pos] != '\n') {
                    self.pos += 1;
                }
            } else break;
        }
    }

    fn peekWord(self: *const Scanner) []const u8 {
        var end = self.pos;
        while (end < self.src.len and isWordChar(self.src[end])) : (end += 1) {}
        return self.src[self.pos..end];
    }

    fn isWordChar(ch: u8) bool {
        return std.ascii.isAlphanumeric(ch) or ch == '_';
    }
};

/// Does `src` contain any `import` (`.mm0`) or `include` (`.auf`)
/// statement?
pub fn hasImports(src: []const u8, syntax: Syntax) bool {
    var scanner = Scanner.init(src, syntax);
    const first = scanner.next() catch return true;
    return first != null;
}

/// A file the resolver handed back.
pub const Resolved = struct {
    /// Identity of the file: two imports naming the same file must produce
    /// equal keys (the CLI uses the canonical path). Also the display name
    /// used in diagnostics.
    key: []const u8,
    text: []const u8,
};

/// How an import spec is turned into a file. `from_key` is the key of the
/// importing file (`Resolved.key`, or the root key), so relative specs can
/// be resolved against it.
pub const Resolver = struct {
    ctx: *anyopaque,
    resolveFn: *const fn (
        ctx: *anyopaque,
        allocator: std.mem.Allocator,
        from_key: []const u8,
        spec: []const u8,
    ) anyerror!Resolved,

    pub fn resolve(
        self: Resolver,
        allocator: std.mem.Allocator,
        from_key: []const u8,
        spec: []const u8,
    ) anyerror!Resolved {
        return self.resolveFn(self.ctx, allocator, from_key, spec);
    }
};

/// One file of a join, in post-order (imports before importers, a root
/// after everything it pulls in).
pub const File = struct {
    key: []const u8,
    text: []const u8,
};

pub const Location = struct {
    file_index: usize,
    offset: usize,
};

/// A contiguous run of the joined text copied verbatim from one file.
pub const Segment = struct {
    joined_start: usize,
    len: usize,
    /// Index into `Joined.files`, or null for separator bytes the joiner
    /// inserted itself.
    file_index: ?usize,
    file_offset: usize,
};

pub const SourceMap = struct {
    segments: []const Segment,

    /// The file position a joined offset came from. Separator bytes and
    /// offsets past the end map to the nearest preceding file byte.
    pub fn locate(self: SourceMap, joined_offset: usize) ?Location {
        var best: ?Location = null;
        for (self.segments) |seg| {
            if (seg.joined_start > joined_offset) break;
            if (seg.file_index) |file_index| {
                const rel = @min(joined_offset - seg.joined_start, seg.len);
                best = .{ .file_index = file_index, .offset = seg.file_offset + rel };
            }
        }
        return best;
    }

    /// Translate a joined span into its file; a span that straddles files
    /// is clipped to the file its start lies in.
    pub fn locateSpan(self: SourceMap, span: Span) ?struct {
        file_index: usize,
        span: Span,
    } {
        const start = self.locate(span.start) orelse return null;
        const len = span.end -| span.start;
        var end = start.offset + len;
        for (self.segments) |seg| {
            if (seg.joined_start > span.start) break;
            if (seg.joined_start + seg.len > span.start) {
                end = @min(end, seg.file_offset + seg.len);
                break;
            }
        }
        return .{
            .file_index = start.file_index,
            .span = .{ .start = start.offset, .end = @max(end, start.offset) },
        };
    }

    /// The joined offset a file position was copied to, or null when the
    /// position lies inside an import/include statement (which the joined
    /// text does not contain). A position at the very end of a file maps
    /// to the end of its last run.
    pub fn joinedOffset(
        self: SourceMap,
        file_index: usize,
        file_offset: usize,
    ) ?usize {
        var last: ?Segment = null;
        for (self.segments) |seg| {
            if (seg.file_index != file_index) continue;
            if (file_offset >= seg.file_offset and
                file_offset < seg.file_offset + seg.len)
            {
                return seg.joined_start + (file_offset - seg.file_offset);
            }
            last = seg;
        }
        const seg = last orelse return null;
        if (file_offset == seg.file_offset + seg.len) {
            return seg.joined_start + seg.len;
        }
        return null;
    }
};

pub const JoinErrorKind = enum {
    cycle,
    /// A second `include` of a file the unit already includes.
    duplicate,
    unresolved,
    malformed,
};

/// Where a join failed: the import/include statement (in `file_key`'s own
/// text) that could not be followed.
pub const JoinFailure = struct {
    kind: JoinErrorKind,
    /// Whether the failing statement is an `import` or an `include`.
    syntax: Syntax = .mm0,
    file_key: []const u8,
    file_text: []const u8,
    span: Span,
    /// The spec of the failing import (for `cycle`/`duplicate`/`unresolved`).
    spec: []const u8,
    /// The resolver's error, for `unresolved`.
    err: ?anyerror = null,
    /// When the failing statement lies in a file a root pulls in, the
    /// root's statement that file was reached through.
    via: ?Via = null,

    pub const Via = struct {
        file_key: []const u8,
        span: Span,
        spec: []const u8,
        /// The failure lies in the proof file paired with an imported
        /// theory, named by `spec`; `span` is the root proof file's start,
        /// since no statement of the root leads there.
        paired: bool = false,
    };

    /// The failure as one line of prose, without a location, in the
    /// active diagnostic locale.
    pub fn message(
        self: JoinFailure,
        allocator: std.mem.Allocator,
    ) std.mem.Allocator.Error![]u8 {
        // Only `unresolved` carries the resolver's error.
        const reason = if (self.err) |err| @errorName(err) else "";
        return switch (self.syntax) {
            inline else => |syntax| {
                const keyword = comptime syntax.keyword();
                return switch (self.kind) {
                    .cycle => Diag.allocMessage(
                        allocator,
                        "join_" ++ keyword ++ "_cycle",
                        .{self.spec},
                    ),
                    .duplicate => Diag.allocMessage(
                        allocator,
                        "join_duplicate_" ++ keyword,
                        .{self.spec},
                    ),
                    .unresolved => Diag.allocMessage(
                        allocator,
                        "join_unresolved_" ++ keyword,
                        .{ self.spec, reason },
                    ),
                    .malformed => Diag.allocMessage(
                        allocator,
                        "join_malformed_" ++ keyword,
                        .{},
                    ),
                };
            },
        };
    }

    /// The failure as seen from `via`'s statement: that file could not be
    /// joined, for the reason `message` gives.
    pub fn viaMessage(
        self: JoinFailure,
        allocator: std.mem.Allocator,
        via: Via,
    ) std.mem.Allocator.Error![]u8 {
        const reason = try self.message(allocator);
        defer allocator.free(reason);
        if (via.paired) {
            return Diag.allocMessage(allocator, "join_paired_proof", .{ via.spec, reason });
        }
        return switch (self.syntax) {
            inline else => |syntax| Diag.allocMessage(
                allocator,
                "join_unresolved_" ++ comptime syntax.keyword(),
                .{ via.spec, reason },
            ),
        };
    }
};

pub const JoinError = error{
    ImportCycle,
    DuplicateInclude,
    ImportUnresolved,
    MalformedImport,
} || std.mem.Allocator.Error;

pub const Joined = struct {
    /// The joined text. When a single root has no imports this is the root
    /// text itself (not owned); otherwise a buffer owned by `arena`.
    text: []const u8,
    map: SourceMap,
    /// Post-order file list; `map` file indices point into it.
    files: []const File,
    /// Where the text of each root starts, with what it imports.
    root_starts: []const usize,

    /// Is the joined text exactly the root text (one root, no imports)?
    pub fn isPassthrough(self: Joined) bool {
        return self.files.len == 1 and self.map.segments.len == 1 and
            self.map.segments[0].len == self.text.len;
    }
};

/// `text` with every import/include statement replaced by spaces, so a
/// host that could not follow them can still parse the rest of the file
/// with positions unchanged. Scanning stops at a malformed statement, which
/// stays in place for the parser to report.
pub fn blankStatements(
    allocator: std.mem.Allocator,
    syntax: Syntax,
    text: []const u8,
) std.mem.Allocator.Error![]u8 {
    const out = try allocator.dupe(u8, text);
    var scanner = Scanner.init(text, syntax);
    while (true) {
        const stmt = scanner.next() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => break,
        } orelse break;
        @memset(out[stmt.span.start..stmt.span.end], ' ');
    }
    return out;
}

/// A one-file join: `text` with an identity map. Hosts fall back to this
/// when a join fails (typically with `blankStatements` applied), so the
/// root can still be analysed on its own.
pub fn single(
    allocator: std.mem.Allocator,
    key: []const u8,
    text: []const u8,
) std.mem.Allocator.Error!Joined {
    const files = try allocator.alloc(File, 1);
    files[0] = .{ .key = key, .text = text };
    const segments = try allocator.alloc(Segment, 1);
    segments[0] = .{
        .joined_start = 0,
        .len = text.len,
        .file_index = 0,
        .file_offset = 0,
    };
    return .{ .text = text, .map = .{ .segments = segments }, .files = files, .root_starts = &.{0} };
}

/// Join `root_text` (identified by `root_key`) with everything it imports.
/// All allocations come from `allocator`; the caller typically passes an
/// arena. On error, `failure` (when non-null) says which import failed.
pub fn join(
    allocator: std.mem.Allocator,
    resolver: Resolver,
    root_key: []const u8,
    root_text: []const u8,
    failure: ?*?JoinFailure,
) JoinError!Joined {
    return joinAll(
        allocator,
        resolver,
        .mm0,
        &.{.{ .key = root_key, .text = root_text }},
        failure,
    );
}

/// Join several roots in order, each with everything it pulls in, a
/// newline between roots. `.mm0` roots follow `import`, skipping a file
/// already joined; `.auf` roots follow `include`, where a second include
/// of a file is an error (the paired proof files of a join are the roots
/// on that side). A single root without statements is passed through
/// untouched.
pub fn joinAll(
    allocator: std.mem.Allocator,
    resolver: Resolver,
    syntax: Syntax,
    roots: []const File,
    failure: ?*?JoinFailure,
) JoinError!Joined {
    var joiner = Joiner{
        .allocator = allocator,
        .resolver = resolver,
        .syntax = syntax,
        .failure = failure,
        .last_root = roots[roots.len - 1].key,
        .passthrough = roots.len == 1,
    };
    defer joiner.deinit();
    const root_starts = try allocator.alloc(usize, roots.len);
    for (roots, root_starts, 0..) |root, *start, index| {
        if (index != 0 and !joiner.endsLine()) try joiner.emitSeparator();
        start.* = joiner.len;
        try joiner.write(root.key, root.text, true);
    }
    const files = try joiner.files.toOwnedSlice(allocator);
    const segments = try joiner.segments.toOwnedSlice(allocator);
    return .{
        .text = if (joiner.passthrough)
            roots[0].text
        else
            try std.mem.concat(allocator, u8, joiner.runs.items),
        .map = .{ .segments = segments },
        .files = files,
        .root_starts = root_starts,
    };
}

const Joiner = struct {
    allocator: std.mem.Allocator,
    resolver: Resolver,
    syntax: Syntax,
    failure: ?*?JoinFailure,
    /// The joined text so far, as slices of the files' texts, and its
    /// length. Copying them once at the end gives a buffer of the right size.
    runs: std.ArrayListUnmanaged([]const u8) = .empty,
    len: usize = 0,
    files: std.ArrayListUnmanaged(File) = .empty,
    segments: std.ArrayListUnmanaged(Segment) = .empty,
    /// Keys of files being joined or already joined (mm0-rs `working`).
    working: std.StringHashMapUnmanaged(void) = .{},
    /// Keys on the current import path (mm0-rs `stack`), for cycles.
    stack: std.ArrayListUnmanaged([]const u8) = .empty,
    /// The root statement the current import path starts with.
    entry: ?JoinFailure.Via = null,
    /// The last root's key. A unit's proof side joins the proof file paired
    /// with each imported theory before the root's own.
    last_root: []const u8,
    /// True while a single root has shown no statement: its text can be
    /// reused.
    passthrough: bool,

    fn deinit(self: *Joiner) void {
        self.runs.deinit(self.allocator);
        self.files.deinit(self.allocator);
        self.segments.deinit(self.allocator);
        self.working.deinit(self.allocator);
        self.stack.deinit(self.allocator);
    }

    fn write(
        self: *Joiner,
        key: []const u8,
        text: []const u8,
        is_root: bool,
    ) JoinError!void {
        try self.stack.append(self.allocator, key);
        defer _ = self.stack.pop();
        if (is_root) try self.working.put(self.allocator, key, {});

        // Files are numbered in post-order, so this file's index is only
        // known once its imports are done; segments record it via a
        // placeholder patched below.
        var pending: std.ArrayListUnmanaged(usize) = .empty;
        defer pending.deinit(self.allocator);

        var scanner = Scanner.init(text, self.syntax);
        var start: usize = 0;
        while (true) {
            const stmt = scanner.next() catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    self.fail(.{
                        .kind = .malformed,
                        .file_key = key,
                        .file_text = text,
                        .span = scanner.error_span orelse
                            .{ .start = scanner.pos, .end = scanner.pos },
                        .spec = "",
                    });
                    return error.MalformedImport;
                },
            } orelse break;
            self.passthrough = false;
            try self.emit(&pending, text, start, stmt.span.start);
            start = stmt.span.end;

            const resolved = self.resolver.resolve(
                self.allocator,
                key,
                stmt.spec,
            ) catch |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
                self.fail(.{
                    .kind = .unresolved,
                    .file_key = key,
                    .file_text = text,
                    .span = stmt.spec_span,
                    .spec = stmt.spec,
                    .err = err,
                });
                return error.ImportUnresolved;
            };
            for (self.stack.items) |on_path| {
                if (std.mem.eql(u8, on_path, resolved.key)) {
                    self.fail(.{
                        .kind = .cycle,
                        .file_key = key,
                        .file_text = text,
                        .span = stmt.spec_span,
                        .spec = stmt.spec,
                    });
                    return error.ImportCycle;
                }
            }
            // A second import of a file is skipped (mm0-rs does the same). A
            // second include would declare the file's items again, and a
            // chain of double includes would double the text per level.
            const gop = try self.working.getOrPut(self.allocator, resolved.key);
            if (gop.found_existing) switch (self.syntax) {
                .mm0 => continue,
                .auf => {
                    self.fail(.{
                        .kind = .duplicate,
                        .file_key = key,
                        .file_text = text,
                        .span = stmt.spec_span,
                        .spec = stmt.spec,
                    });
                    return error.DuplicateInclude;
                },
            };
            if (self.stack.items.len == 1) self.entry = .{
                .file_key = key,
                .span = stmt.spec_span,
                .spec = stmt.spec,
            };
            try self.write(resolved.key, resolved.text, false);
            // Keep the importer's text out of a trailing comment in the
            // imported file (mm0-rs does the same in comments mode).
            if (resolved.text.len == 0 or
                resolved.text[resolved.text.len - 1] != '\n')
            {
                try self.emitSeparator();
            }
        }
        try self.emit(&pending, text, start, text.len);

        const file_index = self.files.items.len;
        try self.files.append(self.allocator, .{ .key = key, .text = text });
        for (pending.items) |seg_index| {
            self.segments.items[seg_index].file_index = file_index;
        }
    }

    fn emit(
        self: *Joiner,
        pending: *std.ArrayListUnmanaged(usize),
        text: []const u8,
        from: usize,
        to: usize,
    ) JoinError!void {
        // Zero-length runs are dropped, except a whole empty file, so an
        // empty root still maps.
        if (to == from and !(from == 0 and to == text.len)) return;
        try pending.append(self.allocator, self.segments.items.len);
        try self.segments.append(self.allocator, .{
            .joined_start = self.len,
            .len = to - from,
            .file_index = null,
            .file_offset = from,
        });
        try self.appendRun(text[from..to]);
    }

    fn emitSeparator(self: *Joiner) JoinError!void {
        try self.segments.append(self.allocator, .{
            .joined_start = self.len,
            .len = 1,
            .file_index = null,
            .file_offset = 0,
        });
        try self.appendRun("\n");
    }

    fn appendRun(self: *Joiner, run: []const u8) JoinError!void {
        if (run.len == 0) return;
        try self.runs.append(self.allocator, run);
        self.len += run.len;
    }

    /// Does the joined text end with a newline?
    fn endsLine(self: *const Joiner) bool {
        const last = self.runs.getLastOrNull() orelse return false;
        return last[last.len - 1] == '\n';
    }

    fn fail(self: *Joiner, info: JoinFailure) void {
        if (self.failure) |slot| {
            if (slot.* == null) {
                slot.* = info;
                slot.*.?.syntax = self.syntax;
                const root = self.stack.items[0];
                if (!std.mem.eql(u8, root, self.last_root)) {
                    // A degraded unit keeps only the last root, so that is
                    // where a failure in an earlier one has to show.
                    slot.*.?.via = .{
                        .file_key = self.last_root,
                        .span = .{ .start = 0, .end = 0 },
                        .spec = std.fs.path.basenamePosix(root),
                        .paired = true,
                    };
                } else if (self.stack.items.len > 1) {
                    slot.*.?.via = self.entry;
                }
            }
        }
    }
};

/// Filesystem resolver for native hosts: a spec names the path
/// `resolveSpecPath` gives (the lexical rule every host shares); keys are
/// canonical paths so the same file reached by two routes is joined once
/// (`.mm0`) or recognised on a cycle.
pub const FsResolver = struct {
    io: std.Io,

    pub fn resolver(self: *FsResolver) Resolver {
        return .{ .ctx = @ptrCast(self), .resolveFn = resolveFn };
    }

    /// Canonical key for a root path (what `join` should be given as
    /// `root_key` so imports of the root itself are detected as cycles).
    pub fn rootKey(
        io: std.Io,
        allocator: std.mem.Allocator,
        path: []const u8,
    ) ![]const u8 {
        return std.Io.Dir.cwd().realPathFileAlloc(io, path, allocator);
    }

    fn resolveFn(
        ctx: *anyopaque,
        allocator: std.mem.Allocator,
        from_key: []const u8,
        spec: []const u8,
    ) anyerror!Resolved {
        const self: *FsResolver = @ptrCast(@alignCast(ctx));
        const path = try resolveSpecPath(allocator, from_key, spec);
        const key = try rootKey(self.io, allocator, path);
        const text = try std.Io.Dir.cwd().readFileAlloc(
            self.io,
            key,
            allocator,
            .unlimited,
        );
        return .{ .key = key, .text = text };
    }
};

/// The path an import/include spec names, relative to the importing file's
/// directory, with `.` and `..` segments collapsed. Purely lexical: hosts
/// without a filesystem (the language server's open documents, the browser)
/// key their files by such paths, and the same form keys both.
pub fn resolveSpecPath(
    allocator: std.mem.Allocator,
    from_path: []const u8,
    spec: []const u8,
) std.mem.Allocator.Error![]const u8 {
    const base = if (std.fs.path.isAbsolutePosix(spec))
        ""
    else
        std.fs.path.dirnamePosix(from_path) orelse "";
    const absolute = std.fs.path.isAbsolutePosix(spec) or
        std.fs.path.isAbsolutePosix(base);

    var parts = std.ArrayListUnmanaged([]const u8).empty;
    defer parts.deinit(allocator);
    const sources = [_][]const u8{ base, spec };
    for (sources) |source| {
        var it = std.mem.splitScalar(u8, source, '/');
        while (it.next()) |part| {
            if (part.len == 0 or std.mem.eql(u8, part, ".")) continue;
            if (std.mem.eql(u8, part, "..")) {
                if (parts.items.len != 0 and
                    !std.mem.eql(u8, parts.items[parts.items.len - 1], ".."))
                {
                    _ = parts.pop();
                    continue;
                }
                if (absolute) continue;
            }
            try parts.append(allocator, part);
        }
    }

    var out = std.ArrayListUnmanaged(u8).empty;
    if (absolute) try out.append(allocator, '/');
    for (parts.items, 0..) |part, index| {
        if (index != 0) try out.append(allocator, '/');
        try out.appendSlice(allocator, part);
    }
    if (out.items.len == 0) try out.append(allocator, '.');
    return try out.toOwnedSlice(allocator);
}

/// `path` with `.` and `..` segments collapsed (`resolveSpecPath` of a
/// spec naming it), the form hosts without a filesystem key files by.
pub fn normalizePath(
    allocator: std.mem.Allocator,
    path: []const u8,
) std.mem.Allocator.Error![]const u8 {
    return resolveSpecPath(allocator, "", path);
}

/// Resolver over an in-memory file table for hosts without a filesystem
/// (the browser compiler). Keys are lexical paths; a spec resolves against
/// the importing file's key with `resolveSpecPath`, so the host must key
/// its files in that normalised form (`/dir/file.mm0`, no `.` or `..`).
pub const TableResolver = struct {
    files: []const File,

    pub fn resolver(self: *TableResolver) Resolver {
        return .{ .ctx = @ptrCast(self), .resolveFn = resolveFn };
    }

    pub fn get(self: TableResolver, key: []const u8) ?File {
        for (self.files) |file| {
            if (std.mem.eql(u8, file.key, key)) return file;
        }
        return null;
    }

    fn resolveFn(
        ctx: *anyopaque,
        allocator: std.mem.Allocator,
        from_key: []const u8,
        spec: []const u8,
    ) anyerror!Resolved {
        const self: *TableResolver = @ptrCast(@alignCast(ctx));
        const path = try resolveSpecPath(allocator, from_key, spec);
        const file = self.get(path) orelse return error.FileNotFound;
        return .{ .key = file.key, .text = file.text };
    }
};

/// `loadPair` over an in-memory table (see `TableResolver` for the keys).
/// `root_key` names the root `.mm0`; its proof file is `proof_key` when
/// given, else its `<stem>.auf` sibling when the table holds one. Every
/// other joined file pairs with its sibling. Labels are the keys.
pub fn loadPairFromTable(
    allocator: std.mem.Allocator,
    files: []const File,
    root_key: []const u8,
    proof_key: ?[]const u8,
    failure: *?LoadFailure,
) LoadPairError!LoadedPair {
    var table = TableResolver{ .files = files };
    const root = table.get(root_key) orelse {
        failure.* = .{ .read = .{ .path = root_key, .err = error.FileNotFound } };
        return error.ReadFailed;
    };
    var proof: ProofRoot = .sibling;
    if (proof_key) |key| {
        proof = .{ .file = table.get(key) orelse {
            failure.* = .{ .read = .{ .path = key, .err = error.FileNotFound } };
            return error.ReadFailed;
        } };
    }
    const unit = try loadUnit(
        allocator,
        table.resolver(),
        root,
        proof,
        .fail,
        failure,
    );
    return labelPair(
        allocator,
        unit,
        keyLabel,
        @ptrCast(&label_ctx),
        @ptrCast(&label_ctx),
    );
}

var label_ctx: u8 = 0;

fn keyLabel(ctx: *anyopaque, key: []const u8) []const u8 {
    _ = ctx;
    return key;
}

/// A joined text plus the names its files go by in diagnostics.
pub const Mapping = struct {
    map: SourceMap,
    files: []const File,
    labels: []const []const u8,

    pub fn fromJoined(
        allocator: std.mem.Allocator,
        joined: Joined,
        labelFn: *const fn (ctx: *anyopaque, key: []const u8) []const u8,
        ctx: *anyopaque,
    ) std.mem.Allocator.Error!Mapping {
        const labels = try allocator.alloc([]const u8, joined.files.len);
        for (joined.files, 0..) |file, index| {
            labels[index] = labelFn(ctx, file.key);
        }
        return .{ .map = joined.map, .files = joined.files, .labels = labels };
    }

    pub const Located = struct {
        label: []const u8,
        text: []const u8,
        span: Span,
    };

    pub fn locateSpan(self: Mapping, span: Span) ?Located {
        const hit = self.map.locateSpan(span) orelse return null;
        return .{
            .label = self.labels[hit.file_index],
            .text = self.files[hit.file_index].text,
            .span = hit.span,
        };
    }
};

/// A `Unit` (see `loadUnit`) with the names its files go by in
/// diagnostics.
pub const LoadedPair = struct {
    mm0: Joined,
    mm0_mapping: Mapping,
    /// Null when no file of the join has a paired `.auf` (and none was
    /// given explicitly).
    proof: ?Joined,
    proof_mapping: ?Mapping,
    /// The scripts of the joined theories, in their order.
    scripts: []const Script,
};

/// A script file, with the name it goes by in diagnostics.
pub const Script = struct {
    label: []const u8,
    text: []const u8,
    /// `UnitScript.from`.
    from: usize = 0,
};

pub const LoadPairError = JoinError || error{ReadFailed};

/// What went wrong in `loadPair` beyond the join itself.
pub const LoadFailure = union(enum) {
    join: JoinFailure,
    /// A file could not be read: the path and the error.
    read: struct { path: []const u8, err: anyerror },

    /// The failure as one line of prose, without a location, in the
    /// active diagnostic locale.
    pub fn message(
        self: LoadFailure,
        allocator: std.mem.Allocator,
    ) std.mem.Allocator.Error![]u8 {
        return switch (self) {
            .join => |join_failure| join_failure.message(allocator),
            .read => |read| Diag.allocMessage(
                allocator,
                "load_unreadable",
                .{ read.path, @errorName(read.err) },
            ),
        };
    }
};

/// The `proof_path` that reads the root's proof file from standard input,
/// and the name that file goes by in diagnostics.
pub const stdin_path = "-";
pub const stdin_label = "<stdin>";

/// Load `mm0_path` with its imports and the paired proof files. The root's
/// proof file is `proof_path` when given (it need not sit next to the
/// root), or standard input when that is `stdin_path`, its `include`s then
/// resolving against the root's directory; every imported file pairs with
/// its `<stem>.auf` sibling when that exists. Display labels are
/// `mm0_path`/`proof_path` (`stdin_label` for standard input) for the roots
/// and paths relative to the current directory for imports. Allocations
/// come from `allocator` (use an arena).
pub fn loadPair(
    io: std.Io,
    allocator: std.mem.Allocator,
    mm0_path: []const u8,
    proof_path: ?[]const u8,
    failure: *?LoadFailure,
) LoadPairError!LoadedPair {
    const root_text = std.Io.Dir.cwd().readFileAlloc(
        io,
        mm0_path,
        allocator,
        .unlimited,
    ) catch |err| {
        failure.* = .{ .read = .{ .path = mm0_path, .err = err } };
        return error.ReadFailed;
    };
    const root_key = FsResolver.rootKey(io, allocator, mm0_path) catch |err| {
        failure.* = .{ .read = .{ .path = mm0_path, .err = err } };
        return error.ReadFailed;
    };

    const cwd = std.process.currentPathAlloc(io, allocator) catch "";
    var labeller = Labeller{
        .cwd = cwd,
        .root_key = root_key,
        .root_label = mm0_path,
    };
    var proof_labeller = Labeller{ .cwd = cwd, .root_key = "", .root_label = "" };
    var proof: ProofRoot = .sibling;
    if (proof_path) |path| {
        const file: File = if (std.mem.eql(u8, path, stdin_path)) .{
            // A key beside the root `.mm0`, so `include`s resolve there.
            .key = try std.fs.path.join(allocator, &.{
                std.fs.path.dirname(root_key) orelse ".",
                stdin_label,
            }),
            .text = readStdin(io, allocator) catch |err| {
                failure.* = .{ .read = .{ .path = stdin_label, .err = err } };
                return error.ReadFailed;
            },
        } else blk: {
            const key = FsResolver.rootKey(io, allocator, path) catch |err| {
                failure.* = .{ .read = .{ .path = path, .err = err } };
                return error.ReadFailed;
            };
            const text = std.Io.Dir.cwd().readFileAlloc(
                io,
                key,
                allocator,
                .unlimited,
            ) catch |err| {
                failure.* = .{ .read = .{ .path = path, .err = err } };
                return error.ReadFailed;
            };
            break :blk .{ .key = key, .text = text };
        };
        proof = .{ .file = file };
        proof_labeller.root_key = file.key;
        proof_labeller.root_label = if (std.mem.eql(u8, path, stdin_path))
            stdin_label
        else
            path;
    }

    var fs = FsResolver{ .io = io };
    const unit = try loadUnit(
        allocator,
        fs.resolver(),
        .{ .key = root_key, .text = root_text },
        proof,
        .fail,
        failure,
    );
    return labelPair(
        allocator,
        unit,
        Labeller.label,
        @ptrCast(&labeller),
        @ptrCast(&proof_labeller),
    );
}

fn readStdin(io: std.Io, allocator: std.mem.Allocator) ![]u8 {
    var buffer: [4096]u8 = undefined;
    var reader = std.Io.File.stdin().readerStreaming(io, &buffer);
    return reader.interface.allocRemaining(allocator, .unlimited) catch |err| switch (err) {
        error.ReadFailed => return reader.err.?,
        else => |e| return e,
    };
}

/// Where the root's proof file comes from in `loadUnit`.
pub const ProofRoot = union(enum) {
    /// No proof side: the theory is joined on its own.
    none,
    /// The root's `<stem>.auf` sibling, found like every other file's.
    sibling,
    /// This file, already read. Its key is where its `include`s resolve
    /// from; it need not sit next to the root.
    file: File,
};

/// What `loadUnit` does when a join fails.
pub const OnJoinFailure = enum {
    /// Return the join's error, with the failure in `failure`.
    fail,
    /// Fall back to that side's last root alone with its statements
    /// blanked (`blankStatements`), record the failure in `Unit.failures`
    /// and go on, so a host can still analyse the file being edited.
    degrade,
};

/// A root `.mm0` joined with its imports, and the joined proof side.
pub const Unit = struct {
    mm0: Joined,
    /// Null when no file of the join has a proof file.
    proof: ?Joined,
    /// The `<stem>.lua` siblings of the joined `.mm0` files, in their order.
    scripts: []const UnitScript,
    /// The joins that failed under `.degrade`, at most one per side.
    failures: []const JoinFailure,
};

pub const UnitScript = struct {
    file: File,
    /// The offset in the joined proof text from which proofs have it: where
    /// those of its own theory start, or would. A proof before that is of a
    /// theory that does not import the script's.
    from: usize,
};

/// The one way every host loads a unit: join `root` with its imports,
/// pair every joined `.mm0` with its `<stem>.auf` sibling in the same
/// order (the root with `proof` instead), and join those proof files with
/// their includes; the `<stem>.lua` siblings are found the same way.
/// `resolver` finds imports, includes and siblings alike:
/// a sibling it reports as `error.FileNotFound` does not exist, and any
/// other error fails the load as a read of the sibling.
pub fn loadUnit(
    allocator: std.mem.Allocator,
    resolver: Resolver,
    root: File,
    proof: ProofRoot,
    on_failure: OnJoinFailure,
    failure: *?LoadFailure,
) LoadPairError!Unit {
    var failures = std.ArrayListUnmanaged(JoinFailure).empty;
    const mm0 = try joinSide(
        allocator,
        resolver,
        .mm0,
        &.{root},
        on_failure,
        &failures,
        failure,
    );
    var scripts = std.ArrayListUnmanaged(UnitScript).empty;
    // By script, how many of the proof files belong to theories before it.
    var proofs_before = std.ArrayListUnmanaged(usize).empty;
    // The root comes last in the post-order file list.
    var roots = std.ArrayListUnmanaged(File).empty;
    for (mm0.files, 0..) |file, index| {
        if (try sibling(allocator, resolver, file.key, ".lua", failure)) |script| {
            try scripts.append(allocator, .{ .file = script, .from = 0 });
            try proofs_before.append(allocator, roots.items.len);
        }
        if (proof == .none) continue;
        if (index + 1 == mm0.files.len and proof == .file) {
            try roots.append(allocator, proof.file);
            continue;
        }
        const paired = try sibling(allocator, resolver, file.key, ".auf", failure);
        try roots.append(allocator, paired orelse continue);
    }
    const proof_joined: ?Joined = if (roots.items.len == 0) null else try joinSide(
        allocator,
        resolver,
        .auf,
        roots.items,
        on_failure,
        &failures,
        failure,
    );
    if (proof_joined) |joined| for (scripts.items, proofs_before.items) |*script, before| {
        // A join that failed has the last root alone.
        const missing = roots.items.len - joined.root_starts.len;
        script.from = if (before == roots.items.len)
            joined.text.len
        else
            joined.root_starts[before -| missing];
    };
    return .{
        .mm0 = mm0,
        .proof = proof_joined,
        .scripts = scripts.items,
        .failures = try failures.toOwnedSlice(allocator),
    };
}

fn joinSide(
    allocator: std.mem.Allocator,
    resolver: Resolver,
    syntax: Syntax,
    roots: []const File,
    on_failure: OnJoinFailure,
    failures: *std.ArrayListUnmanaged(JoinFailure),
    failure: *?LoadFailure,
) LoadPairError!Joined {
    var info: ?JoinFailure = null;
    return joinAll(allocator, resolver, syntax, roots, &info) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        switch (on_failure) {
            .fail => {
                if (info) |actual| failure.* = .{ .join = actual };
                return err;
            },
            .degrade => {
                if (info) |actual| try failures.append(allocator, actual);
                const last = roots[roots.len - 1];
                return single(
                    allocator,
                    last.key,
                    try blankStatements(allocator, syntax, last.text),
                );
            },
        }
    };
}

/// The file beside the joined `.mm0` at `mm0_key` with `extension` in its
/// place, or null when there is none.
fn sibling(
    allocator: std.mem.Allocator,
    resolver: Resolver,
    mm0_key: []const u8,
    extension: []const u8,
    failure: *?LoadFailure,
) LoadPairError!?File {
    const path = try swapExtension(allocator, mm0_key, ".mm0", extension) orelse return null;
    // A spec naming the sibling from its own directory.
    const spec = std.fs.path.basenamePosix(path);
    const resolved = resolver.resolve(allocator, mm0_key, spec) catch |err| {
        switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.FileNotFound => return null,
            else => {
                failure.* = .{ .read = .{ .path = path, .err = err } };
                return error.ReadFailed;
            },
        }
    };
    return .{ .key = resolved.key, .text = resolved.text };
}

/// `unit` with display labels for each side's files.
fn labelPair(
    allocator: std.mem.Allocator,
    unit: Unit,
    labelFn: *const fn (ctx: *anyopaque, key: []const u8) []const u8,
    mm0_ctx: *anyopaque,
    proof_ctx: *anyopaque,
) std.mem.Allocator.Error!LoadedPair {
    const scripts = try allocator.alloc(Script, unit.scripts.len);
    for (unit.scripts, scripts) |found, *script| script.* = .{
        .label = labelFn(mm0_ctx, found.file.key),
        .text = found.file.text,
        .from = found.from,
    };
    return .{
        .scripts = scripts,
        .mm0 = unit.mm0,
        .mm0_mapping = try Mapping.fromJoined(allocator, unit.mm0, labelFn, mm0_ctx),
        .proof = unit.proof,
        .proof_mapping = if (unit.proof) |proof|
            try Mapping.fromJoined(allocator, proof, labelFn, proof_ctx)
        else
            null,
    };
}

/// The proof file paired with a theory file: `<stem>.auf` for `<stem>.mm0`.
/// Null for a key without the `.mm0` extension, which pairs with nothing.
pub fn proofSiblingKey(
    allocator: std.mem.Allocator,
    mm0_key: []const u8,
) std.mem.Allocator.Error!?[]const u8 {
    return swapExtension(allocator, mm0_key, ".mm0", ".auf");
}

/// The theory file a script is for: `<stem>.mm0` for `<stem>.lua`. Null for
/// a key without the `.lua` extension.
pub fn scriptTheoryKey(
    allocator: std.mem.Allocator,
    script_key: []const u8,
) std.mem.Allocator.Error!?[]const u8 {
    return swapExtension(allocator, script_key, ".lua", ".mm0");
}

/// The theory file a proof file pairs with: `<stem>.mm0` for `<stem>.auf`.
/// Null for a key without the `.auf` extension.
pub fn theorySiblingKey(
    allocator: std.mem.Allocator,
    proof_key: []const u8,
) std.mem.Allocator.Error!?[]const u8 {
    return swapExtension(allocator, proof_key, ".auf", ".mm0");
}

fn swapExtension(
    allocator: std.mem.Allocator,
    key: []const u8,
    from: []const u8,
    to: []const u8,
) std.mem.Allocator.Error!?[]const u8 {
    if (!std.mem.endsWith(u8, key, from)) return null;
    return try std.mem.concat(allocator, u8, &.{ key[0 .. key.len - from.len], to });
}

const Labeller = struct {
    cwd: []const u8,
    root_key: []const u8,
    root_label: []const u8,

    fn label(ctx: *anyopaque, key: []const u8) []const u8 {
        const self: *Labeller = @ptrCast(@alignCast(ctx));
        if (self.root_key.len != 0 and std.mem.eql(u8, key, self.root_key)) {
            return self.root_label;
        }
        return displayPath(self.cwd, key);
    }
};

/// Display name for a file key: the path relative to the current directory
/// when it is underneath it, else the key as is.
pub fn displayPath(cwd: []const u8, key: []const u8) []const u8 {
    if (cwd.len > 0 and std.mem.startsWith(u8, key, cwd) and
        key.len > cwd.len and key[cwd.len] == std.fs.path.sep)
    {
        return key[cwd.len + 1 ..];
    }
    return key;
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

const MemResolver = struct {
    files: []const File,

    fn resolver(self: *MemResolver) Resolver {
        return .{ .ctx = @ptrCast(self), .resolveFn = resolveFn };
    }

    fn resolveFn(
        ctx: *anyopaque,
        allocator: std.mem.Allocator,
        from_key: []const u8,
        spec: []const u8,
    ) anyerror!Resolved {
        _ = allocator;
        _ = from_key;
        const self: *MemResolver = @ptrCast(@alignCast(ctx));
        for (self.files) |file| {
            if (std.mem.eql(u8, file.key, spec)) {
                return .{ .key = file.key, .text = file.text };
            }
        }
        return error.FileNotFound;
    }
};

fn joinMem(
    arena: std.mem.Allocator,
    files: []const File,
    root_key: []const u8,
    root_text: []const u8,
    failure: *?JoinFailure,
) JoinError!Joined {
    var mem = MemResolver{ .files = files };
    return join(arena, mem.resolver(), root_key, root_text, failure);
}

fn includeMem(
    arena: std.mem.Allocator,
    files: []const File,
    roots: []const File,
    failure: *?JoinFailure,
) JoinError!Joined {
    var mem = MemResolver{ .files = files };
    return joinAll(arena, mem.resolver(), .auf, roots, failure);
}

test "table loader chains cells the way the browser editor does" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const files = [_]File{
        .{ .key = "/d/prelude.mm0", .text = "sort s;\n" },
        .{ .key = "/d/c1.mm0", .text = "import \"prelude.mm0\";\n" },
        .{ .key = "/d/c1.auf", .text = "lemma a\n" },
        .{ .key = "/d/c2.mm0", .text = "import \"c1.mm0\";\nterm t: s;\n" },
        .{ .key = "/d/c2.auf", .text = "main\n" },
    };
    var failure: ?LoadFailure = null;

    // The root pairs with its sibling when no proof key is given; every
    // earlier cell pairs with its own; the prelude has none.
    const pair = try loadPairFromTable(arena.allocator(), &files, "/d/c2.mm0", null, &failure);
    try std.testing.expectEqualStrings("sort s;\n\n\nterm t: s;\n", pair.mm0.text);
    try std.testing.expectEqual(@as(usize, 3), pair.mm0.files.len);
    try std.testing.expectEqualStrings("lemma a\nmain\n", pair.proof.?.text);
    // Labels are the keys, and a span in the joined proof lands in its file.
    const hit = pair.proof_mapping.?.locateSpan(.{ .start = 8, .end = 12 }).?;
    try std.testing.expectEqualStrings("/d/c2.auf", hit.label);
    try std.testing.expectEqual(@as(usize, 0), hit.span.start);

    // An explicit proof key overrides the sibling.
    const explicit = try loadPairFromTable(arena.allocator(), &files, "/d/c2.mm0", "/d/c1.auf", &failure);
    try std.testing.expectEqualStrings("lemma a\nlemma a\n", explicit.proof.?.text);

    // A root without any proof file yields no proof side.
    const bare = try loadPairFromTable(arena.allocator(), &files, "/d/prelude.mm0", null, &failure);
    try std.testing.expect(bare.proof == null);
}

test "table loader reports missing files and unresolved imports" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const files = [_]File{
        .{ .key = "/d/a.mm0", .text = "import \"lib/x.mm0\";\n" },
    };
    var failure: ?LoadFailure = null;
    try std.testing.expectError(
        error.ReadFailed,
        loadPairFromTable(arena.allocator(), &files, "/d/nope.mm0", null, &failure),
    );
    try std.testing.expectEqualStrings("/d/nope.mm0", failure.?.read.path);

    failure = null;
    try std.testing.expectError(
        error.ImportUnresolved,
        loadPairFromTable(arena.allocator(), &files, "/d/a.mm0", null, &failure),
    );
    try std.testing.expectEqualStrings("lib/x.mm0", failure.?.join.spec);
    try std.testing.expectEqualStrings("/d/a.mm0", failure.?.join.file_key);
    const message = try failure.?.join.message(arena.allocator());
    try std.testing.expectEqualStrings(
        "unable to import 'lib/x.mm0': FileNotFound",
        message,
    );

    const plain = [_]File{.{ .key = "/d/b.mm0", .text = "sort s;\n" }};
    failure = null;
    try std.testing.expectError(
        error.ReadFailed,
        loadPairFromTable(arena.allocator(), &plain, "/d/b.mm0", "/d/b.auf", &failure),
    );
    try std.testing.expectEqualStrings("/d/b.auf", failure.?.read.path);
}

test "a script is for the proofs of its theory and later ones" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const files = [_]File{
        .{ .key = "/d/a.mm0", .text = "sort s;\n" },
        .{ .key = "/d/a.lua", .text = "" },
        .{ .key = "/d/a.auf", .text = "include \"more.auf\";\nof_a\n" },
        .{ .key = "/d/more.auf", .text = "of_more\n" },
        .{ .key = "/d/b.mm0", .text = "import \"a.mm0\";\n" },
        .{ .key = "/d/b.lua", .text = "" },
        .{ .key = "/d/c.mm0", .text = "import \"b.mm0\";\n" },
        .{ .key = "/d/c.lua", .text = "" },
        .{ .key = "/d/c.auf", .text = "of_c\n" },
        .{ .key = "/d/d.mm0", .text = "import \"c.mm0\";\n" },
        .{ .key = "/d/d.lua", .text = "" },
        .{ .key = "/d/d.auf", .text = "include \"gone.auf\";\nof_d\n" },
    };
    var table = TableResolver{ .files = &files };
    var failure: ?LoadFailure = null;
    const unit = try loadUnit(allocator, table.resolver(), files[9], .none, .fail, &failure);
    try std.testing.expectEqual(4, unit.scripts.len);

    // Without proofs of its own theory, `b`'s is there from `c`'s on.
    const joined = try loadUnit(allocator, table.resolver(), files[6], .sibling, .fail, &failure);
    const of_c = std.mem.indexOf(u8, joined.proof.?.text, "of_c").?;
    for ([_]usize{ 0, of_c, of_c }, joined.scripts) |from, script| {
        try std.testing.expectEqual(from, script.from);
    }
    // What is left of a join that failed is the root's proof file.
    const degraded = try loadUnit(allocator, table.resolver(), files[9], .sibling, .degrade, &failure);
    try std.testing.expectEqual(1, degraded.failures.len);
    for (degraded.scripts) |script| try std.testing.expectEqual(0, script.from);
}

test "loadUnit pairs only .mm0 files and degrades a failed join" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const files = [_]File{
        .{ .key = "/d/lib.mm1", .text = "sort s;\n" },
        .{ .key = "/d/lib.auf", .text = "lib_thm\n" },
        .{ .key = "/d/main.mm0", .text = "import \"lib.mm1\";\nimport \"base.mm0\";\nterm t: s;\n" },
        .{ .key = "/d/main.auf", .text = "main\n" },
        .{ .key = "/d/broken.mm0", .text = "import \"gone.mm0\";\nsort s;\n" },
        .{ .key = "/d/broken.auf", .text = "include \"gone.auf\";\nmain\n" },
        .{ .key = "/d/base.mm0", .text = "sort r;\n" },
        .{ .key = "/d/main.lua", .text = "-- main\n" },
        .{ .key = "/d/base.lua", .text = "-- base\n" },
        .{ .key = "/d/lib.lua", .text = "-- lib\n" },
    };
    var table = TableResolver{ .files = &files };
    var failure: ?LoadFailure = null;

    // `lib.mm1` has no proof sibling: only `<stem>.mm0` pairs with
    // `<stem>.auf`, in every host.
    const unit = try loadUnit(
        allocator,
        table.resolver(),
        files[2],
        .sibling,
        .fail,
        &failure,
    );
    try std.testing.expectEqual(@as(usize, 3), unit.mm0.files.len);
    try std.testing.expectEqualStrings("main\n", unit.proof.?.text);
    try std.testing.expectEqual(@as(usize, 2), unit.scripts.len);
    try std.testing.expectEqualStrings("/d/base.lua", unit.scripts[0].file.key);
    try std.testing.expectEqualStrings("-- main\n", unit.scripts[1].file.text);
    // `base` has no proofs: its script is there from the next theory's on.
    try std.testing.expectEqual(0, unit.scripts[0].from);
    try std.testing.expectEqual(0, unit.scripts[1].from);

    // Theory only.
    const theory = try loadUnit(
        allocator,
        table.resolver(),
        files[2],
        .none,
        .fail,
        &failure,
    );
    try std.testing.expect(theory.proof == null);

    // `.fail` stops at the first failed join; `.degrade` keeps each side's
    // root with its statements blanked and records both failures.
    try std.testing.expectError(error.ImportUnresolved, loadUnit(
        allocator,
        table.resolver(),
        files[4],
        .sibling,
        .fail,
        &failure,
    ));
    try std.testing.expectEqualStrings("gone.mm0", failure.?.join.spec);
    const degraded = try loadUnit(
        allocator,
        table.resolver(),
        files[4],
        .{ .file = files[5] },
        .degrade,
        &failure,
    );
    try std.testing.expectEqual(@as(usize, 2), degraded.failures.len);
    try std.testing.expectEqualStrings("gone.mm0", degraded.failures[0].spec);
    try std.testing.expectEqualStrings("gone.auf", degraded.failures[1].spec);
    try std.testing.expectEqualStrings("/d/broken.mm0", degraded.mm0.files[0].key);
    try std.testing.expectEqualStrings(
        "                  \nsort s;\n",
        degraded.mm0.text,
    );
    try std.testing.expectEqualStrings("/d/broken.auf", degraded.proof.?.files[0].key);
}

test "join failures are worded in the active locale" {
    const allocator = std.testing.allocator;
    defer Diag.setLang(.en);
    const failure = JoinFailure{
        .kind = .cycle,
        .syntax = .auf,
        .file_key = "/d/a.auf",
        .file_text = "",
        .span = .{ .start = 0, .end = 0 },
        .spec = "b.auf",
    };
    const english = try failure.message(allocator);
    defer allocator.free(english);
    try std.testing.expectEqualStrings(
        "include cycle: 'b.auf' is already being included",
        english,
    );
    Diag.setLang(.de);
    const german = try failure.message(allocator);
    defer allocator.free(german);
    try std.testing.expectEqualStrings(
        "Include-Zyklus: 'b.auf' wird bereits eingebunden",
        german,
    );
}

test "import specs resolve lexically against the importing file" {
    const allocator = std.testing.allocator;
    const cases = [_]struct { from: []const u8, spec: []const u8, want: []const u8 }{
        .{ .from = "/a/b/c.mm0", .spec = "d.mm0", .want = "/a/b/d.mm0" },
        .{ .from = "/a/b/c.mm0", .spec = "../x/./y.mm0", .want = "/a/x/y.mm0" },
        .{ .from = "/a/b/c.mm0", .spec = "/abs/z.mm0", .want = "/abs/z.mm0" },
        .{ .from = "/c.mm0", .spec = "../../q.mm0", .want = "/q.mm0" },
        .{ .from = "c.mm0", .spec = "../q.mm0", .want = "../q.mm0" },
        .{ .from = "/aufbau-editor/doc3.mm0", .spec = "prelude.mm0", .want = "/aufbau-editor/prelude.mm0" },
    };
    for (cases) |case| {
        const got = try resolveSpecPath(allocator, case.from, case.spec);
        defer allocator.free(got);
        try std.testing.expectEqualStrings(case.want, got);
    }
}

test "filesystem imports take absolute specs as they are" {
    if (builtin.os.tag == .freestanding) return error.SkipZigTest;
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const allocator = arena.allocator();
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDir(io, "sub", .default_dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.mm0", .data = "sort s;\n" });
    const lib = try tmp.dir.realPathFileAlloc(io, "lib.mm0", allocator);
    try tmp.dir.writeFile(io, .{
        .sub_path = "sub/main.mm0",
        .data = try std.fmt.allocPrint(
            allocator,
            "import \"{s}\";\nterm c: s;\n",
            .{lib},
        ),
    });
    const main = try tmp.dir.realPathFileAlloc(io, "sub/main.mm0", allocator);

    var failure: ?LoadFailure = null;
    const pair = try loadPair(io, allocator, main, null, &failure);
    try std.testing.expectEqual(@as(usize, 2), pair.mm0.files.len);
    try std.testing.expectEqualStrings(lib, pair.mm0.files[0].key);
}

test "scanner finds imports and skips other statements" {
    const src =
        \\-- import "not.mm0"; in a comment
        \\sort wff;
        \\import "a.mm0";
        \\term x: wff; -- trailing
        \\axiom ax: $ x $; -- ; in math
        \\theorem t: $ x $;
        \\  import  "b.mm0" ;
    ;
    var scanner = Scanner.init(src, .mm0);
    const a = (try scanner.next()).?;
    try std.testing.expectEqualStrings("a.mm0", a.spec);
    try std.testing.expectEqualStrings("import \"a.mm0\";", src[a.span.start..a.span.end]);
    const b = (try scanner.next()).?;
    try std.testing.expectEqualStrings("b.mm0", b.spec);
    try std.testing.expectEqualStrings("import  \"b.mm0\" ;", src[b.span.start..b.span.end]);
    try std.testing.expect((try scanner.next()) == null);
    try std.testing.expect(hasImports(src, .mm0));
    try std.testing.expect(!hasImports("sort wff; axiom a: $ x ; $;", .mm0));
}

test "scanner reports malformed imports" {
    var scanner = Scanner.init("import a.mm0;", .mm0);
    try std.testing.expectError(error.MalformedImport, scanner.next());
    scanner = Scanner.init("import \"a.mm0\"", .mm0);
    try std.testing.expectError(error.MalformedImport, scanner.next());
    scanner = Scanner.init("import \"a.mm0", .mm0);
    try std.testing.expectError(error.UnterminatedString, scanner.next());
    scanner = Scanner.init("import \"lib/a\x00b.mm0\";", .mm0);
    try std.testing.expectError(error.MalformedImport, scanner.next());
    // An unterminated math string is the parser's to report; it just ends
    // the scan.
    scanner = Scanner.init("axiom a: $ x;\nimport \"a.mm0\";", .mm0);
    try std.testing.expect((try scanner.next()) == null);
}

test "auf scanner finds includes at line starts only" {
    const src =
        \\-- include "not.auf"; in a comment
        \\include "a.auf";
        \\include
        \\-------
        \\l1: $ x $ by ax [] -- include "no.auf";
        \\l2: $ multi
        \\include "still math.auf";
        \\line $ by ax []
        \\  include  "b.auf" ; -- trailing
        \\lemma include "c.auf"; is not an item
    ;
    var scanner = Scanner.init(src, .auf);
    const a = (try scanner.next()).?;
    try std.testing.expectEqualStrings("a.auf", a.spec);
    try std.testing.expectEqualStrings("include \"a.auf\";", src[a.span.start..a.span.end]);
    const b = (try scanner.next()).?;
    try std.testing.expectEqualStrings("b.auf", b.spec);
    try std.testing.expectEqualStrings("include  \"b.auf\" ;", src[b.span.start..b.span.end]);
    try std.testing.expect((try scanner.next()) == null);

    scanner = Scanner.init("include \"a.auf\"\nfoo\n---\n", .auf);
    try std.testing.expectError(error.MalformedImport, scanner.next());
    try std.testing.expect(hasImports(src, .auf));
    try std.testing.expect(hasImports("-- a \"quoted\" word\ninclude\t\"a.auf\";\n", .auf));
    try std.testing.expect(!hasImports("-- a \"quoted\" word\n", .auf));
    try std.testing.expect(!hasImports("thm\n---\nl1: $ p $ by include []\n", .auf));
}

test "join without imports passes the root through" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const root = "sort wff;\n";
    var failure: ?JoinFailure = null;
    const joined = try joinMem(arena.allocator(), &.{}, "root", root, &failure);
    try std.testing.expect(joined.isPassthrough());
    try std.testing.expect(joined.text.ptr == root.ptr);
    try std.testing.expectEqual(@as(usize, 1), joined.files.len);
    try std.testing.expectEqualStrings("root", joined.files[0].key);
    const loc = joined.map.locate(4).?;
    try std.testing.expectEqual(@as(usize, 0), loc.file_index);
    try std.testing.expectEqual(@as(usize, 4), loc.offset);
}

test "join splices imports in post-order and dedups a diamond" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const files = [_]File{
        .{ .key = "d", .text = "sort d;" },
        .{ .key = "b", .text = "import \"d\";\nsort b;\n" },
        .{ .key = "c", .text = "import \"d\";\nsort c;\n" },
    };
    const root = "import \"b\";\nimport \"c\";\nsort a;\n";
    var failure: ?JoinFailure = null;
    const joined = try joinMem(arena.allocator(), &files, "a", root, &failure);
    try std.testing.expectEqualStrings(
        "sort d;\n\nsort b;\n\n\nsort c;\n\nsort a;\n",
        joined.text,
    );
    try std.testing.expectEqual(@as(usize, 4), joined.files.len);
    try std.testing.expectEqualStrings("d", joined.files[0].key);
    try std.testing.expectEqualStrings("b", joined.files[1].key);
    try std.testing.expectEqualStrings("c", joined.files[2].key);
    try std.testing.expectEqualStrings("a", joined.files[3].key);
    try std.testing.expect(!joined.isPassthrough());

    // "sort c;" starts at joined offset 17 and is c's offset 12.
    const c_start = std.mem.indexOf(u8, joined.text, "sort c;").?;
    const loc = joined.map.locate(c_start).?;
    try std.testing.expectEqualStrings("c", joined.files[loc.file_index].key);
    try std.testing.expectEqualStrings(
        "sort c;",
        joined.files[loc.file_index].text[loc.offset .. loc.offset + 7],
    );
    const span = joined.map.locateSpan(.{ .start = c_start, .end = c_start + 7 }).?;
    try std.testing.expectEqual(loc.file_index, span.file_index);
    try std.testing.expectEqual(loc.offset, span.span.start);
    try std.testing.expectEqual(loc.offset + 7, span.span.end);
    // The separator after "sort d;" belongs to no file: it maps to the end
    // of d.
    const sep = joined.map.locate(7).?;
    try std.testing.expectEqualStrings("d", joined.files[sep.file_index].key);
    try std.testing.expectEqual(@as(usize, 7), sep.offset);

    // The inverse map: file positions back to the joined text. Positions
    // inside an import statement have no joined counterpart.
    try std.testing.expectEqual(c_start, joined.map.joinedOffset(2, 12).?);
    const a_start = std.mem.indexOf(u8, joined.text, "sort a;").?;
    try std.testing.expectEqual(a_start, joined.map.joinedOffset(3, 24).?);
    try std.testing.expectEqual(joined.text.len, joined.map.joinedOffset(3, root.len).?);
    try std.testing.expect(joined.map.joinedOffset(3, 0) == null);
    try std.testing.expect(joined.map.joinedOffset(3, 14) == null);
    try std.testing.expect(joined.map.joinedOffset(3, root.len + 1) == null);
}

test "blankStatements spaces out imports and includes in place" {
    const mm0 = try blankStatements(std.testing.allocator, .mm0, "sort s;\nimport \"a\";\nsort t;");
    defer std.testing.allocator.free(mm0);
    try std.testing.expectEqualStrings("sort s;\n           \nsort t;", mm0);
    const auf = try blankStatements(std.testing.allocator, .auf, "include \"a.auf\";\nfoo\n---\n");
    defer std.testing.allocator.free(auf);
    try std.testing.expectEqualStrings("                \nfoo\n---\n", auf);
    // A malformed statement ends the scan and stays for the parser.
    const bad = try blankStatements(std.testing.allocator, .mm0, "import \"a\";\nimport b;");
    defer std.testing.allocator.free(bad);
    try std.testing.expectEqualStrings("           \nimport b;", bad);
}

test "single join maps identically" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const text = "sort wff;\n";
    const joined = try single(arena.allocator(), "root", text);
    try std.testing.expect(joined.isPassthrough());
    try std.testing.expect(joined.text.ptr == text.ptr);
    try std.testing.expectEqual(@as(usize, 4), joined.map.joinedOffset(0, 4).?);
    try std.testing.expectEqual(text.len, joined.map.joinedOffset(0, text.len).?);
    try std.testing.expectEqual(@as(usize, 4), joined.map.locate(4).?.offset);
}

test "join reports cycles and unresolved imports" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const files = [_]File{
        .{ .key = "a", .text = "import \"b\";\n" },
        .{ .key = "b", .text = "import \"a\";\n" },
    };
    var failure: ?JoinFailure = null;
    try std.testing.expectError(
        error.ImportCycle,
        joinMem(arena.allocator(), &files, "a", files[0].text, &failure),
    );
    try std.testing.expectEqual(JoinErrorKind.cycle, failure.?.kind);
    try std.testing.expectEqualStrings("b", failure.?.file_key);
    try std.testing.expectEqualStrings("a", failure.?.spec);
    // The cycle lies in `b`, reached through the root's `import "b";`.
    const via = failure.?.via.?;
    try std.testing.expectEqualStrings("a", via.file_key);
    try std.testing.expectEqualStrings("b", via.spec);
    try std.testing.expectEqualStrings(
        "unable to import 'b': import cycle: 'a' is already being imported",
        try failure.?.viaMessage(arena.allocator(), via),
    );

    failure = null;
    try std.testing.expectError(
        error.ImportUnresolved,
        joinMem(arena.allocator(), &files, "a", "import \"zz\";\n", &failure),
    );
    try std.testing.expectEqual(JoinErrorKind.unresolved, failure.?.kind);
    try std.testing.expectEqualStrings("zz", failure.?.spec);
    try std.testing.expectEqual(@as(anyerror, error.FileNotFound), failure.?.err.?);
    try std.testing.expect(failure.?.via == null);

    failure = null;
    try std.testing.expectError(
        error.ImportCycle,
        joinMem(arena.allocator(), &.{.{ .key = "a", .text = "" }}, "a", "import \"a\";\n", &failure),
    );

    failure = null;
    try std.testing.expectError(
        error.MalformedImport,
        joinMem(arena.allocator(), &files, "a", "sort x;\nimport b;\n", &failure),
    );
    try std.testing.expectEqual(JoinErrorKind.malformed, failure.?.kind);
    try std.testing.expectEqual(@as(usize, 8), failure.?.span.start);
}

test "include join splices in place and joins roots" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const files = [_]File{
        .{ .key = "d", .text = "lemma d\n---\n" },
        .{ .key = "b", .text = "include \"d\";\nlemma b\n---\n" },
    };
    const roots = [_]File{
        .{ .key = "p", .text = "lemma p\n---" },
        .{ .key = "r", .text = "include \"b\";\nt\n---\n" },
    };
    var failure: ?JoinFailure = null;
    const joined = try includeMem(arena.allocator(), &files, &roots, &failure);
    try std.testing.expectEqualStrings(
        "lemma p\n---\nlemma d\n---\n\nlemma b\n---\n\nt\n---\n",
        joined.text,
    );
    // Post-order per root: p, d, b, r.
    try std.testing.expectEqual(@as(usize, 4), joined.files.len);
    try std.testing.expectEqualStrings("p", joined.files[0].key);
    try std.testing.expectEqualStrings("d", joined.files[1].key);
    try std.testing.expectEqualStrings("b", joined.files[2].key);
    try std.testing.expectEqualStrings("r", joined.files[3].key);
    try std.testing.expect(!joined.isPassthrough());
    const t_start = std.mem.indexOf(u8, joined.text, "t\n---").?;
    const loc = joined.map.locate(t_start).?;
    try std.testing.expectEqualStrings("r", joined.files[loc.file_index].key);
    try std.testing.expectEqual(@as(usize, "include \"b\";\n".len), loc.offset);
    const d_start = std.mem.indexOf(u8, joined.text, "lemma d").?;
    try std.testing.expectEqual(@as(usize, 1), joined.map.locate(d_start).?.file_index);

    // A single root without includes is passed through.
    const one = try includeMem(arena.allocator(), &files, roots[0..1], &failure);
    try std.testing.expect(one.isPassthrough());
    try std.testing.expect(one.text.ptr == roots[0].text.ptr);

    // An empty root ends no line, so the next root still starts on a new one.
    const empty_first = [_]File{ .{ .key = "e", .text = "" }, roots[1] };
    const after_empty = try includeMem(arena.allocator(), &files, &empty_first, &failure);
    try std.testing.expectEqualStrings(
        "\nlemma d\n---\n\nlemma b\n---\n\nt\n---\n",
        after_empty.text,
    );
}

test "include join rejects a second include of the same file" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // Each file includes the next twice; joining this without the check
    // doubles the text per level.
    const files = [_]File{
        .{ .key = "f1", .text = "include \"f2\";\ninclude \"f2\";\n" },
        .{ .key = "f2", .text = "lemma l\n---\n" },
        .{ .key = "s", .text = "include \"f2\";\n" },
    };
    const roots = [_]File{.{ .key = "r", .text = "include \"f1\";\n" }};
    var failure: ?JoinFailure = null;
    try std.testing.expectError(
        error.DuplicateInclude,
        includeMem(arena.allocator(), &files, &roots, &failure),
    );
    try std.testing.expectEqual(JoinErrorKind.duplicate, failure.?.kind);
    try std.testing.expectEqualStrings("f1", failure.?.file_key);
    try std.testing.expectEqualStrings("f2", failure.?.spec);
    try std.testing.expectEqual(@as(usize, "include \"f2\";\ninclude ".len), failure.?.span.start);
    const message = try failure.?.message(arena.allocator());
    try std.testing.expectEqualStrings("duplicate include: 'f2' is already included", message);

    // Reached by two routes, and a root included again, count too.
    failure = null;
    const two_routes = [_]File{.{ .key = "r", .text = "include \"s\";\ninclude \"f2\";\n" }};
    try std.testing.expectError(
        error.DuplicateInclude,
        includeMem(arena.allocator(), &files, &two_routes, &failure),
    );
    try std.testing.expectEqualStrings("r", failure.?.file_key);
    failure = null;
    const root_again = [_]File{
        .{ .key = "f2", .text = "lemma l\n---\n" },
        .{ .key = "r", .text = "include \"f2\";\n" },
    };
    try std.testing.expectError(
        error.DuplicateInclude,
        includeMem(arena.allocator(), &files, &root_again, &failure),
    );
}

test "include join reports cycles, misses, and malformed includes" {
    var arena = ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const files = [_]File{
        .{ .key = "a", .text = "include \"b\";\n" },
        .{ .key = "b", .text = "include \"a\";\n" },
    };
    var failure: ?JoinFailure = null;
    try std.testing.expectError(
        error.ImportCycle,
        includeMem(arena.allocator(), &files, files[0..1], &failure),
    );
    try std.testing.expectEqual(JoinErrorKind.cycle, failure.?.kind);
    try std.testing.expectEqual(Syntax.auf, failure.?.syntax);
    try std.testing.expectEqualStrings("b", failure.?.file_key);

    failure = null;
    const missing = [_]File{.{ .key = "r", .text = "foo\n---\ninclude \"zz\";\n" }};
    try std.testing.expectError(
        error.ImportUnresolved,
        includeMem(arena.allocator(), &files, &missing, &failure),
    );
    try std.testing.expectEqualStrings("zz", failure.?.spec);
    try std.testing.expectEqual(@as(usize, 16), failure.?.span.start);

    failure = null;
    const malformed = [_]File{.{ .key = "r", .text = "include \"a\"\n" }};
    try std.testing.expectError(
        error.MalformedImport,
        includeMem(arena.allocator(), &files, &malformed, &failure),
    );
    try std.testing.expectEqual(JoinErrorKind.malformed, failure.?.kind);
}
