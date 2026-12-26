//! Finding search placeholders in a proof source: every tactic marker
//! `name?` (for the LSP status diagnostics and the search CLI), and the one
//! at a source offset, with the path to it inside a nested application.

const std = @import("std");
const ArenaAllocator = @import("../../arena_allocator.zig").ArenaAllocator;
const tunables = @import("../tunables.zig");
const tactic_mod = @import("../api.zig");
const ProofScript = @import("../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Span = ProofScript.Span;
const KnownBodies = ProofScript.KnownBodies;
const CompilerDiag = @import("../../diag.zig");
const ProofParser = ProofScript.Parser;
const isIdentChar = @import("../../idents.zig").isIdentChar;
const fixture_mod = @import("../fixture.zig");
const SourceTarget = fixture_mod.SourceTarget;

/// One search placeholder occurrence in a proof source, as enumerated by
/// `searchPlaceholders`. Spans index into the proof source; nothing borrows
/// the parse.
pub const SearchPlaceholder = struct {
    /// The marker as written, `auto?` (a slice of the proof source). It
    /// need not name a tactic the host has.
    marker: []const u8,
    /// The placeholder application's span (keyword through refs) — the
    /// natural diagnostic underline. Falls inside the catchment `target_span`
    /// a search at this placeholder reports (the whole line for a top-level
    /// placeholder, this same span for a nested one).
    span: Span,
    /// The placeholder's `name: INTEGER` parameters, verbatim from the parse
    /// (name strings are slices of the proof source, not the parse arena).
    /// The LSP validates these per placeholder (`tunables.validateSearchParams`)
    /// to diagnose typos without running a search.
    params: []const ProofScript.SearchParam = &.{},
    /// The proof block and the line the placeholder sits in (slices of the
    /// proof source).
    theorem: []const u8 = "",
    label: []const u8 = "",
};

/// Enumerate every search placeholder (`name?`, whatever the name) in
/// `proof_src`, top-level and nested, in source order. Used by the LSP to
/// publish a status diagnostic per placeholder. The parse is lenient, so a
/// broken proof line costs only itself, and a broken header only its own
/// item (the compiler's own diagnostics cover malformed source). The parser
/// passes over the bodies `known_bodies` knows that spell no placeholder
/// name. The result is allocated on `allocator` (including each
/// placeholder's non-empty `params` array); parser transients are torn down
/// before returning.
pub fn searchPlaceholders(
    allocator: std.mem.Allocator,
    proof_src: []const u8,
    known_bodies: ?KnownBodies,
) ![]SearchPlaceholder {
    // A placeholder is a name with a `?` straight after it, so a source
    // that spells none has none, and is not parsed.
    if (!spellsPlaceholder(proof_src)) return &.{};

    var parse_arena = ArenaAllocator.init(allocator);
    defer parse_arena.deinit();
    var out = std.ArrayListUnmanaged(SearchPlaceholder).empty;
    errdefer out.deinit(allocator);
    var parser = ProofParser.initLenient(parse_arena.allocator(), proof_src);
    var markerless: MarkerlessBodies = undefined;
    if (known_bodies) |known| {
        markerless = .{ .known = known };
        parser.known_bodies = markerless.knownBodies();
    }
    while (try parser.nextBlockRecovering()) |block| {
        try appendBlockPlaceholders(allocator, &out, block);
    }
    return try out.toOwnedSlice(allocator);
}

/// The search placeholders of `block` alone, as `searchPlaceholders`
/// finds them.
pub fn blockPlaceholders(
    allocator: std.mem.Allocator,
    block: ProofScript.ProofBlock,
) ![]SearchPlaceholder {
    var out = std.ArrayListUnmanaged(SearchPlaceholder).empty;
    errdefer out.deinit(allocator);
    try appendBlockPlaceholders(allocator, &out, block);
    return try out.toOwnedSlice(allocator);
}

fn appendBlockPlaceholders(
    allocator: std.mem.Allocator,
    out: *std.ArrayListUnmanaged(SearchPlaceholder),
    block: ProofScript.ProofBlock,
) !void {
    for (block.lines) |line| {
        try collectSearchPlaceholders(
            allocator,
            out,
            block.name,
            line.label,
            line.application,
        );
    }
}

/// The bodies of `known` that spell no placeholder name: a body passed over
/// has no lines to find placeholders in.
const MarkerlessBodies = struct {
    known: KnownBodies,

    fn knownBodies(self: *MarkerlessBodies) KnownBodies {
        return .{ .ctx = self, .findFn = find };
    }

    fn find(ctx: *anyopaque, src: []const u8, header: Span) ?KnownBodies.Body {
        const self: *MarkerlessBodies = @ptrCast(@alignCast(ctx));
        const body = self.known.findFn(self.known.ctx, src, header) orelse
            return null;
        if (spellsPlaceholder(src[header.end..][0..body.len])) return null;
        return body;
    }
};

/// Whether `src` may spell a placeholder: a `?` straight after an
/// identifier character. An open goal's `?` follows none.
fn spellsPlaceholder(src: []const u8) bool {
    var pos: usize = 1;
    while (std.mem.indexOfScalarPos(u8, src, pos, '?')) |mark| : (pos = mark + 1) {
        if (isIdentChar(src[mark - 1])) return true;
    }
    return false;
}

/// What every host reports for a search placeholder before a search has
/// run at it: a warning on the placeholder, then an error on each of its
/// parameters `tunables.validateSearchParams` rejects (an invalid entry is
/// skipped, never fatal, so the valid ones still apply). A marker that
/// names no tactic of the host gets one error and nothing else.
pub const PlaceholderNotice = struct {
    kind: enum { placeholder, unknown_tactic, parameter },
    /// The placeholder the notice is about.
    placeholder: SearchPlaceholder,
    /// The placeholder's span, or the rejected parameter's.
    span: Span,
    /// In the active diagnostic locale.
    message: []const u8,

    /// How a host reports the notice before any search has run: a
    /// placeholder still to be searched is a warning, a parameter it
    /// rejects an error (the search runs without it).
    pub fn severity(self: PlaceholderNotice) CompilerDiag.DiagnosticSeverity {
        return switch (self.kind) {
            .placeholder => .warning,
            .unknown_tactic, .parameter => .@"error",
        };
    }
};

/// The notices for every placeholder in `proof_src`, in source order (see
/// `searchPlaceholders`, which `known_bodies` is passed to). `tactics` is
/// the host's registry; null stands for the tactics compiled in. Everything
/// is allocated on `allocator`; use an arena.
pub fn placeholderNotices(
    allocator: std.mem.Allocator,
    tactics: ?*const tactic_mod.Registry,
    proof_src: []const u8,
    known_bodies: ?KnownBodies,
) ![]PlaceholderNotice {
    var out = std.ArrayListUnmanaged(PlaceholderNotice).empty;
    const placeholders = try searchPlaceholders(allocator, proof_src, known_bodies);
    if (placeholders.len == 0) return &.{};
    var builtin: tactic_mod.Registry = undefined;
    const registry = tactics orelse blk: {
        builtin = try tactic_mod.Registry.initBuiltin(allocator);
        break :blk &builtin;
    };
    for (placeholders) |placeholder| {
        const tactic = registry.findAt(placeholder.marker, placeholder.span.start) orelse {
            try out.append(allocator, .{
                .kind = .unknown_tactic,
                .placeholder = placeholder,
                .span = placeholder.span,
                .message = try CompilerDiag.allocMessage(
                    allocator,
                    "search_tactic_unknown",
                    .{placeholder.marker},
                ),
            });
            continue;
        };
        try out.append(allocator, .{
            .kind = .placeholder,
            .placeholder = placeholder,
            .span = placeholder.span,
            .message = try CompilerDiag.allocMessage(
                allocator,
                "search_placeholder",
                .{placeholder.marker},
            ),
        });
        const issues = try tunables.validateSearchParams(
            allocator,
            tactic,
            placeholder.params,
        );
        for (issues) |issue| {
            try out.append(allocator, .{
                .kind = .parameter,
                .placeholder = placeholder,
                .span = issue.span,
                .message = issue.message,
            });
        }
    }
    return try out.toOwnedSlice(allocator);
}

fn collectSearchPlaceholders(
    allocator: std.mem.Allocator,
    out: *std.ArrayListUnmanaged(SearchPlaceholder),
    theorem: []const u8,
    label: []const u8,
    application: RuleApplication,
) !void {
    if (ProofScript.isSearchPlaceholderRuleName(application.rule_name)) {
        // The param structs hold only source slices and values, but the
        // ARRAY lives on the parse arena — copy it onto the caller's
        // allocator alongside the placeholder itself (empty stays a literal
        // so param-free placeholders allocate nothing extra).
        const params: []const ProofScript.SearchParam =
            if (application.search_params.len == 0)
                &.{}
            else
                try allocator.dupe(
                    ProofScript.SearchParam,
                    application.search_params,
                );
        try out.append(allocator, .{
            .marker = application.rule_name,
            .span = application.span,
            .params = params,
            .theorem = theorem,
            .label = label,
        });
    }
    for (application.refs) |ref| switch (ref) {
        .application => |child| try collectSearchPlaceholders(
            allocator,
            out,
            theorem,
            label,
            child,
        ),
        .hyp, .line => {},
    };
}

/// The marker the editor offers actions on, or with `apply_at_offset` the
/// rule application, at `offset`. `block` is the block touching it
/// (`ProofScript.blockTouching`), parsed leniently like every editor-facing
/// parse: a broken sibling line must not cost a block its targets. Incomplete
/// lines themselves have no rule application to target.
pub fn findSearchLine(
    allocator: std.mem.Allocator,
    block: ProofScript.ProofBlock,
    offset: usize,
    apply_at_offset: bool,
) !?SourceTarget {
    for (block.lines, 0..) |line, line_index| {
        if (line.incomplete) continue;
        if ((apply_at_offset and spanContains(line.application.rule_span, offset)) or
            (isActionMarker(line.application.rule_name) and spanContains(line.span, offset)))
        {
            return .{
                .block = block,
                .line_index = line_index,
                .path = &.{},
            };
        }
        if (try findNestedSearchPath(
            allocator,
            line.application,
            offset,
            apply_at_offset,
        )) |path| {
            return .{
                .block = block,
                .line_index = line_index,
                .path = path,
            };
        }
    }
    return null;
}

fn findNestedSearchPath(
    allocator: std.mem.Allocator,
    application: RuleApplication,
    offset: usize,
    apply_at_offset: bool,
) !?[]const usize {
    for (application.refs, 0..) |ref, idx| {
        const child = switch (ref) {
            .application => |app| app,
            .hyp, .line => continue,
        };
        if (!spanContains(child.span, offset)) continue;
        if ((apply_at_offset and spanContains(child.rule_span, offset)) or
            (!apply_at_offset and isActionMarker(child.rule_name)))
        {
            const path = try allocator.alloc(usize, 1);
            path[0] = idx;
            return path;
        }
        if (try findNestedSearchPath(
            allocator,
            child,
            offset,
            apply_at_offset,
        )) |suffix| {
            const path = try allocator.alloc(usize, suffix.len + 1);
            path[0] = idx;
            @memcpy(path[1..], suffix);
            return path;
        }
    }
    return null;
}

/// A marker the editor offers actions on: a search placeholder, whose
/// actions are the proofs its search finds, or an open goal, whose actions
/// apply a rule to it.
fn isActionMarker(rule_name: []const u8) bool {
    return ProofScript.isSearchPlaceholderRuleName(rule_name) or
        ProofScript.isOpenGoalRuleName(rule_name);
}

fn spanContains(span: Span, offset: usize) bool {
    return offset >= span.start and offset <= span.end;
}

pub fn applicationAtPath(
    root: RuleApplication,
    path: []const usize,
) ?RuleApplication {
    var current = root;
    for (path) |idx| {
        if (idx >= current.refs.len) return null;
        current = switch (current.refs[idx]) {
            .application => |app| app,
            .hyp, .line => return null,
        };
    }
    return current;
}
