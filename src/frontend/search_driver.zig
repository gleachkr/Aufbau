//! `abc search`: run every search marker of a proof unit in checking order.
//!
//! Each marker is searched like an editor code action
//! (`suggestionsAtSourceOffset`) on a working copy of the proof text, in
//! the theory one analysis walk of the unit reached its block in
//! (`Analyze.visitBlocks`). A found proof replaces its marker in the
//! working text, so later markers and lines of the block see it proven; a
//! missed marker stays as written, and the analysis admits it like
//! `sorry!` when its assertion is concrete. A proof may replace more than
//! its marker: its line's whole application, with the line's other
//! `auto?` markers, which are then not searched, or the whole line. A
//! marker after a line of its block that does not check is not searched:
//! there is no context to search in.
//!
//! With `Options.retries`, a missed `auto?` whose report advises larger
//! limits is rewritten with them and searched again. The rewrite stays in
//! the working text only when that finds a proof, which then replaces it.

const std = @import("std");
const ArenaAllocator = @import("./arena_allocator.zig").ArenaAllocator;
const Search = @import("./tactic.zig");
const SearchEnd = Search.SearchEnd;
const ProofScript = @import("./proof_script.zig");
const CompilerModule = @import("./compiler.zig");
const Analyze = @import("./compiler/pipeline/analyze.zig");

const Span = ProofScript.Span;

pub const HoleValue = struct {
    name: []const u8,
    value: []const u8,
};

/// A replacement in the proof text the run was given.
pub const Edit = struct {
    span: Span,
    text: []const u8,
};

/// What a marker's search cost.
pub const Cost = struct {
    /// The weighted work ticks of the search, which a work budget charges.
    /// Unlike wall time they repeat from run to run.
    ticks: u64 = 0,
    /// Rule applications validated.
    candidates: usize = 0,
    wall_ns: u64 = 0,
    /// Whether a search with a depth ran, and the depth it found the proof
    /// at, or the last one it started on a miss.
    searched: bool = false,
    depth: usize = 0,
    /// Suggestions the binding oracle failed to trim
    /// (`SearchCounters.untrimmed`); any is an oracle gap.
    untrimmed: u32 = 0,
};

pub const Outcome = enum {
    /// A proof was found and put in place.
    found,
    /// The search ran to the end without a proof.
    missed,
    /// A limit cut the search short; a proof may still exist.
    cut_short,
    /// Not searched, because an earlier line of the block does not check
    /// (`blocked_by`), or because the marker is one of an open goal's refs
    /// (`? [auto?]`), whose actions are the `?`'s.
    not_searched,
    /// The search itself failed (`failure`).
    failed,
};

/// A search of a marker that missed and was searched again with larger
/// limits.
pub const Round = struct {
    /// `missed` or `cut_short`.
    outcome: Outcome,
    cost: Cost,
    /// The marker with the larger limits, which the next round searched.
    retry: []const u8,
};

pub const Marker = struct {
    /// The marker as written: `auto?`.
    tactic: []const u8,
    /// The marker's span in the proof text the run was given.
    span: Span,
    theorem: []const u8,
    label: []const u8,
    outcome: Outcome,
    /// The proof put in place. Empty otherwise.
    suggestions: []const []const u8 = &.{},
    /// After a miss that larger limits might fix: the marker rewritten
    /// with those limits.
    retry: ?[]const u8 = null,
    /// The holes on a found marker's line, with the values its proof gives
    /// them.
    holes: []const HoleValue = &.{},
    /// When missed or cut short: whether more room could have found a
    /// proof, and the limit the search reached.
    end: SearchEnd = .{},
    /// When not searched: the label of the earlier line that does not
    /// check.
    blocked_by: ?[]const u8 = null,
    /// When the search failed: its error.
    failure: ?anyerror = null,
    /// When found: the proof put in place, as an edit. Null when the proof
    /// of a later marker took this one in: that proof replaced the line's
    /// whole application, and its edit has this proof in it.
    edit: ?Edit = null,
    /// When found: the line's assertion with its holes filled, as an edit.
    /// Null when the line has no holes, or the filled assertion does not
    /// print with source names, or an earlier marker on the line has it.
    filled_assertion: ?Edit = null,
    /// After a miss: why, and which limits cut it short.
    detail: ?[]const u8 = null,
    cost: Cost = .{},
    /// The rounds before the last, when the marker was searched again
    /// (`Options.retries`). The other fields describe the last round.
    rounds: []const Round = &.{},
};

/// Names the markers a run searches: those of one theorem, or of one of
/// its lines.
pub const Only = struct {
    theorem: []const u8,
    /// Every line of the theorem when null.
    label: ?[]const u8 = null,

    fn selects(self: Only, placeholder: Search.SearchPlaceholder) bool {
        if (!std.mem.eql(u8, self.theorem, placeholder.theorem)) return false;
        const label = self.label orelse return true;
        return std.mem.eql(u8, label, placeholder.label);
    }
};

pub const Options = struct {
    /// Search only these markers. The others stay as written, and the
    /// analysis admits them like a miss.
    only: ?Only = null,
    /// How many times a missed `auto?` is searched again with the larger
    /// limits its retry advice gives.
    retries: usize = 0,
    /// Parameters for every marker of a tactic that does not set them
    /// itself.
    params: []const Search.ParamDefault = &.{},
    /// The theory's tactics; null stands for those compiled in.
    tactics: ?*const Search.tactic.Registry = null,
};

pub const Result = struct {
    arena: ArenaAllocator,
    markers: []const Marker,
    /// The proof text with every found proof in place.
    text: []const u8,

    pub fn deinit(self: *Result) void {
        self.arena.deinit();
        self.* = undefined;
    }
};

const search_options: Search.SourceSuggestionOptions = .{
    // The editor's settings: one proof per marker, and the miss detail
    // behind the retry advice.
    .tactic_result_limit = 1,
    .status_detail = true,
};

pub fn run(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    options: Options,
) !Result {
    var result_arena = ArenaAllocator.init(allocator);
    errdefer result_arena.deinit();
    const out = result_arena.allocator();

    // The theory the walk builds, and what the run keeps per block, live
    // until the run ends.
    var walk_arena = ArenaAllocator.init(allocator);
    defer walk_arena.deinit();
    const keep = walk_arena.allocator();

    var state: RunState = .{
        .allocator = allocator,
        .keep = keep,
        .out = out,
        .mm0_src = mm0_src,
        .proof_src = proof_src,
        .options = options,
        .marker_options = search_options,
        .fills_holes = std.mem.indexOf(u8, mm0_src, "@hole") != null,
        .working = try allocator.dupe(u8, proof_src),
    };
    defer allocator.free(state.working);
    // A marker's own parameters are applied over these by the search.
    state.marker_options.param_defaults = options.params;

    try state.findBlocks();
    state.markers = try keep.alloc(std.ArrayListUnmanaged(Marker), state.blocks.len);
    @memset(state.markers, .empty);
    if (state.blocks.len != 0) {
        const blocks = try keep.alloc(ProofScript.TheoremBlock, state.blocks.len);
        for (state.blocks, blocks) |target, *block| block.* = target.block;
        // One walk serves every block: the theory a block is checked in
        // does not depend on any proof, so the text it walks is the one
        // the run was given.
        try Analyze.visitBlocks(keep, mm0_src, proof_src, blocks, null, options.tactics, .{
            .ctx = &state,
            .visitFn = RunState.visit,
        });
    }

    var markers = std.ArrayListUnmanaged(Marker).empty;
    for (state.markers) |block_markers| try markers.appendSlice(out, block_markers.items);
    var text: std.Io.Writer.Allocating = .init(out);
    writeEdits(&text.writer, proof_src, state.edits.items) catch |err| switch (err) {
        error.WriteFailed => return error.OutOfMemory,
        error.OverlappingEdits => |overlap| return overlap,
    };
    // Copy the arena last: these allocations can add buffers to it.
    var result: Result = .{
        .arena = undefined,
        .markers = try markers.toOwnedSlice(out),
        .text = try text.toOwnedSlice(),
    };
    result.arena = result_arena;
    return result;
}

/// A block with markers to search, as the run was given it.
const TargetBlock = struct {
    block: ProofScript.ProofBlock,
    /// Where a parse that finds the block starts: the end of the item
    /// before it.
    boundary: usize,
};

const RunState = struct {
    allocator: std.mem.Allocator,
    /// Lives as long as the run.
    keep: std.mem.Allocator,
    /// The result's.
    out: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    options: Options,
    marker_options: Search.SourceSuggestionOptions,
    /// Whether the theory has holes, whose values a found proof's line is
    /// reported with.
    fills_holes: bool,
    /// The proof text with the proofs found so far in the block being
    /// searched in place. No other block matters to a search, and with
    /// those as given, the block starts where it does in `proof_src`,
    /// which says which of the theory's scripts it has.
    working: []u8,
    blocks: []const TargetBlock = &.{},
    /// Each block's markers, in text order.
    markers: []std.ArrayListUnmanaged(Marker) = &.{},
    /// The proofs put in place, as edits of the text the run was given.
    edits: std.ArrayListUnmanaged(Edit) = .empty,

    /// The blocks of `proof_src` with a marker the run searches.
    fn findBlocks(self: *RunState) !void {
        var blocks = std.ArrayListUnmanaged(TargetBlock).empty;
        var parse_arena = ArenaAllocator.init(self.allocator);
        defer parse_arena.deinit();
        var parser = ProofScript.Parser.initLenient(self.keep, self.proof_src);
        while (true) {
            const boundary = parser.pos;
            const block = (try parser.nextBlockRecovering()) orelse break;
            _ = parse_arena.reset(.retain_capacity);
            const placeholders = try Search.blockPlaceholders(parse_arena.allocator(), block);
            const searched = for (placeholders) |placeholder| {
                if (self.selects(placeholder)) break true;
            } else false;
            if (searched) try blocks.append(self.keep, .{ .block = block, .boundary = boundary });
        }
        self.blocks = blocks.items;
    }

    fn selects(self: *const RunState, placeholder: Search.SearchPlaceholder) bool {
        const only = self.options.only orelse return true;
        return only.selects(placeholder);
    }

    fn visit(ctx: *anyopaque, index: usize, reached: anyerror!Analyze.BlockPoint) anyerror!void {
        const self: *RunState = @ptrCast(@alignCast(ctx));
        const point = reached catch |err| {
            if (err == error.OutOfMemory) return err;
            return self.failBlock(index, err);
        };
        try self.searchBlock(index, point);
    }

    /// Record each marker of a block the walk could not search in as
    /// failed with `err`.
    fn failBlock(self: *RunState, index: usize, err: anyerror) !void {
        var parse_arena = ArenaAllocator.init(self.allocator);
        defer parse_arena.deinit();
        const placeholders = try Search.blockPlaceholders(
            parse_arena.allocator(),
            self.blocks[index].block,
        );
        for (placeholders) |placeholder| {
            if (!self.selects(placeholder)) continue;
            var marker = try self.unsearched(placeholder, 0);
            marker.outcome = .failed;
            marker.failure = err;
            try self.markers[index].append(self.keep, marker);
        }
    }

    /// `placeholder`, at its place in the working text, as a marker not
    /// yet searched; `growth` is how much longer the working text is
    /// before it.
    fn unsearched(self: *RunState, placeholder: Search.SearchPlaceholder, growth: isize) !Marker {
        return .{
            .tactic = try self.out.dupe(u8, placeholder.marker),
            .span = .{
                .start = shift(placeholder.span.start, growth),
                .end = shift(placeholder.span.end, growth),
            },
            .theorem = try self.out.dupe(u8, placeholder.theorem),
            .label = try self.out.dupe(u8, placeholder.label),
            .outcome = .missed,
        };
    }

    /// Search the markers of block `index` in turn, at `point`. A found
    /// proof replaces its marker in the working text, so later markers and
    /// lines see it proven.
    fn searchBlock(self: *RunState, index: usize, point: Analyze.BlockPoint) !void {
        const allocator = self.allocator;
        const markers = &self.markers[index];
        const boundary = self.blocks[index].boundary;
        const given = try allocator.dupe(u8, self.proof_src);
        allocator.free(self.working);
        self.working = given;
        // How much longer the working text is than the given one. Every
        // edit the block makes lies before `cursor` and the next marker
        // after it, so the marker's offset in the given text is its
        // working offset less the growth so far.
        var growth: isize = 0;
        var cursor = boundary;
        // The found markers whose lines may have holes: where each proof
        // went in the working text, and the growth before it.
        var found_at = std.ArrayListUnmanaged(FoundAt).empty;
        defer found_at.deinit(allocator);
        // The last marker whose search was of its line whole and left the
        // line as it stands: a later marker written the same on that line
        // would search the same, so it takes that result instead.
        var line_miss: ?LineMiss = null;

        while (true) {
            var scan_arena = ArenaAllocator.init(allocator);
            defer scan_arena.deinit();
            const scan = scan_arena.allocator();
            const block = (try blockAt(scan, self.working, boundary)) orelse break;
            const next = for (try Search.blockPlaceholders(scan, block)) |placeholder| {
                if (placeholder.span.start >= cursor) break placeholder;
            } else break;
            cursor = next.span.start + 1;
            if (!self.selects(next)) continue;

            const unsearched_marker = try self.unsearched(next, growth);
            if (line_miss) |earlier| if (earlier.covers(next, self.working)) {
                try markers.append(self.keep, try earlier.sharedWith(self.out, unsearched_marker));
                continue;
            };
            // After a retry, the working text with the marker rewritten,
            // and how much longer that made it.
            var retried: ?[]u8 = null;
            defer if (retried) |text| allocator.free(text);
            var retry_growth: isize = 0;
            var rounds = std.ArrayListUnmanaged(Round).empty;
            var offset = next.span.start;
            var marker = unsearched_marker;
            var line_searched = false;
            const proof_span = while (true) {
                marker = unsearched_marker;
                const text = retried orelse self.working;
                var options = self.marker_options;
                options.point = point;
                options.block = if (retried == null)
                    block
                else
                    (try blockAt(scan, text, boundary)) orelse break null;
                const spans = try searchMarker(
                    allocator,
                    self.out,
                    self.mm0_src,
                    text,
                    offset,
                    options,
                    &marker,
                );
                line_searched = spans.line_searched;
                const retry_span = spans.retry orelse break spans.proof;
                if (rounds.items.len == self.options.retries) break spans.proof;
                try rounds.append(self.out, .{
                    .outcome = marker.outcome,
                    .cost = marker.cost,
                    .retry = marker.retry.?,
                });
                const rewritten = try splice(allocator, text, retry_span, marker.retry.?);
                if (retried) |old| allocator.free(old);
                retried = rewritten;
                retry_growth += growthOf(retry_span, marker.retry.?);
                offset = retry_span.start;
            };
            marker.rounds = try rounds.toOwnedSlice(self.out);

            if (proof_span) |span| {
                const proof = marker.suggestions[0];
                // A proof for the line's whole application starts before
                // its marker, and has in it the proofs put in the
                // application's slots before: their edits go, and what
                // they grew the text by lies inside the span.
                var before: isize = 0;
                for (markers.items, 0..) |*earlier, at| {
                    const edit = earlier.edit orelse continue;
                    if (shift(edit.span.start, -before) < span.start) {
                        before += growthOf(edit.span, edit.text);
                        continue;
                    }
                    earlier.edit = null;
                    for (self.edits.items, 0..) |kept, idx| {
                        if (kept.span.start != edit.span.start) continue;
                        _ = self.edits.orderedRemove(idx);
                        break;
                    }
                    for (found_at.items, 0..) |found, idx| {
                        if (found.marker != at) continue;
                        _ = found_at.orderedRemove(idx);
                        break;
                    }
                }
                // A retry rewrote the marker inside `span`, so the growth
                // it made lies before the span's end but not its start.
                marker.edit = .{
                    .span = .{
                        .start = shift(span.start, before),
                        .end = shift(span.end, growth + retry_growth),
                    },
                    .text = proof,
                };
                try self.edits.append(self.keep, marker.edit.?);
                // A proof that replaces its whole line (`conversion?` puts
                // a chain of lines in its place) would have `at` name the
                // chain's first line; such a line's goal is concrete,
                // though, so it has no holes to report.
                const whole_line = for (block.lines) |line| {
                    if (line.span.start == span.start) break true;
                } else false;
                if (!whole_line) {
                    try found_at.append(allocator, .{
                        .marker = markers.items.len,
                        .at = span.start,
                        .growth = before,
                    });
                }
                const text = try splice(allocator, retried orelse self.working, span, proof);
                allocator.free(self.working);
                self.working = text;
                growth += retry_growth + growthOf(span, proof);
                cursor = span.start + proof.len;
                line_miss = null;
            } else if (line_searched) {
                line_miss = .{
                    .label = try self.keep.dupe(u8, next.label),
                    .text = try self.keep.dupe(u8, self.working[next.span.start..next.span.end]),
                    .marker = marker,
                };
            }
            try markers.append(self.keep, marker);
        }

        if (found_at.items.len != 0 and self.fills_holes) {
            try self.fillHoleValues(point, boundary, markers.items, found_at.items);
        }
    }

    /// Give each found marker of the block at `boundary` of the working
    /// text the holes on its line and its filled assertion, read off one
    /// check of the block as it now stands.
    fn fillHoleValues(
        self: *RunState,
        point: Analyze.BlockPoint,
        boundary: usize,
        markers: []Marker,
        found_at: []const FoundAt,
    ) !void {
        const out = self.out;
        const text = self.working;
        var check_arena = ArenaAllocator.init(self.allocator);
        defer check_arena.deinit();
        const arena = check_arena.allocator();
        const block = (try blockAt(arena, text, boundary)) orelse return;

        var sink = CompilerModule.HoleInferenceSink{ .allocator = self.allocator, .fills = true };
        defer sink.deinit();
        // The theory outlives the check; the proof's math is the check's.
        const parser_allocator = point.theory.parser.swapAllocator(arena);
        defer _ = point.theory.parser.swapAllocator(parser_allocator);
        point.checkAlone(arena, self.mm0_src, text, block, .{
            .holes = &sink,
            .placeholders = true,
            .past_failures = .all,
        }) catch |err| {
            if (err == error.OutOfMemory) return err;
        };
        if (sink.items.items.len == 0) return;

        // The line the last entry was on: entries come in text order, so
        // the first on each line attaches its filled assertion, mapped
        // back by the growth before it, which all lies before the line.
        var filled_line: ?usize = null;
        for (found_at) |entry| {
            const line = for (block.lines) |line| {
                if (entry.at >= line.span.start and entry.at < line.span.end) break line.span;
            } else continue;
            var holes = std.ArrayListUnmanaged(HoleValue).empty;
            for (sink.items.items) |hole| {
                if (hole.span.start < line.start or hole.span.end > line.end) {
                    continue;
                }
                const name = text[hole.span.start..hole.span.end];
                const seen = for (holes.items) |listed| {
                    if (std.mem.eql(u8, listed.name, name)) break true;
                } else false;
                if (seen) continue;
                try holes.append(out, .{
                    .name = try out.dupe(u8, name),
                    .value = try out.dupe(u8, hole.expression),
                });
            }
            const marker = &markers[entry.marker];
            marker.holes = try holes.toOwnedSlice(out);
            if (filled_line == line.start) continue;
            filled_line = line.start;
            for (sink.assertions.items) |filled| {
                if (filled.line.start != line.start) continue;
                marker.filled_assertion = .{
                    .span = .{
                        .start = shift(filled.assertion.start, entry.growth),
                        .end = shift(filled.assertion.end, entry.growth),
                    },
                    .text = try filled.replacement(out),
                };
                break;
            }
        }
    }
};

/// The block whose parse starts at `boundary` of `text`.
fn blockAt(
    allocator: std.mem.Allocator,
    text: []const u8,
    boundary: usize,
) !?ProofScript.ProofBlock {
    var parser = ProofScript.Parser.initLenient(allocator, text);
    parser.pos = boundary;
    return parser.nextBlockRecovering();
}

/// A marker searched with its line whole that left the line as it stands
/// (`RunState.searchBlock`).
const LineMiss = struct {
    label: []const u8,
    /// The marker as written, parameters and all.
    text: []const u8,
    marker: Marker,

    /// Whether `placeholder`, in `text`, would search the same: a marker
    /// written the same on the same line.
    fn covers(self: LineMiss, placeholder: Search.SearchPlaceholder, text: []const u8) bool {
        return std.mem.eql(u8, self.label, placeholder.label) and
            std.mem.eql(u8, self.text, text[placeholder.span.start..placeholder.span.end]);
    }

    /// `marker` with this search's result and rounds, none of which cost
    /// it anything.
    fn sharedWith(self: LineMiss, out: std.mem.Allocator, marker: Marker) !Marker {
        var shared = marker;
        shared.outcome = self.marker.outcome;
        shared.end = self.marker.end;
        shared.detail = self.marker.detail;
        shared.retry = self.marker.retry;
        const rounds = try out.dupe(Round, self.marker.rounds);
        for (rounds) |*round| round.cost = .{};
        shared.rounds = rounds;
        return shared;
    }
};

/// Where a search's results go in the text it searched.
const Spans = struct {
    /// The span the proof replaces, when one was found to put in place.
    proof: ?Span = null,
    /// The span a retry replaces, when the marker missed and larger
    /// limits might find a proof.
    retry: ?Span = null,
    /// The search was of the marker's line whole
    /// (`SourceSuggestions.line_searched`).
    line_searched: bool = false,
};

/// Search the marker at `offset` in `text` and record the result in
/// `marker`.
fn searchMarker(
    allocator: std.mem.Allocator,
    out: std.mem.Allocator,
    mm0_src: []const u8,
    text: []const u8,
    offset: usize,
    base_options: Search.SourceSuggestionOptions,
    marker: *Marker,
) !Spans {
    var search = Search.suggestionsAtSourceOffset(
        allocator,
        mm0_src,
        text,
        offset,
        base_options,
    ) catch |err| {
        if (err == error.OutOfMemory) return err;
        marker.outcome = .failed;
        marker.failure = err;
        return .{};
    };
    defer search.deinit();

    if (search.target_span == null or search.target_kind == .open_goal or
        search.blocked_by != null)
    {
        marker.outcome = .not_searched;
        if (search.blocked_by) |span| {
            marker.blocked_by = try out.dupe(u8, text[span.start..span.end]);
        }
        return .{};
    }
    marker.outcome = switch (search.status) {
        .found => .found,
        .miss => .missed,
        .budget_exhausted => .cut_short,
    };
    marker.end = search.end;
    marker.cost = costOf(search.cost);
    if (search.status_detail) |detail| {
        if (detail.len != 0) marker.detail = try out.dupe(u8, detail);
    }
    var spans: Spans = .{ .line_searched = search.line_searched };
    if (search.retry) |retry| {
        marker.retry = try out.dupe(u8, retry.replacement);
        spans.retry = retry.replace_span;
    }
    if (search.items.len != 0) {
        const suggestions = try out.alloc([]const u8, search.items.len);
        for (search.items, suggestions) |item, *suggestion| {
            suggestion.* = try out.dupe(u8, item.replacement);
        }
        marker.suggestions = suggestions;
        spans.proof = search.items[0].replace_span;
    }
    return spans;
}

/// Write `text` with `edits` made, sorting them in place. Edits of one
/// run never overlap: a proof replaces its marker, or a span that takes in
/// the markers before it, whose edits are then dropped
/// (`Marker.edit`), and a line's filled assertion goes with only one of
/// its markers.
pub fn writeEdits(
    writer: *std.Io.Writer,
    text: []const u8,
    edits: []Edit,
) (std.Io.Writer.Error || error{OverlappingEdits})!void {
    std.mem.sort(Edit, edits, {}, struct {
        fn before(_: void, a: Edit, b: Edit) bool {
            return a.span.start < b.span.start;
        }
    }.before);
    var at: usize = 0;
    for (edits) |edit| {
        if (edit.span.start < at) return error.OverlappingEdits;
        try writer.writeAll(text[at..edit.span.start]);
        try writer.writeAll(edit.text);
        at = edit.span.end;
    }
    try writer.writeAll(text[at..]);
}

/// `text` with `span` replaced by `replacement`.
fn splice(
    allocator: std.mem.Allocator,
    text: []const u8,
    span: Span,
    replacement: []const u8,
) ![]u8 {
    return std.mem.concat(allocator, u8, &.{
        text[0..span.start],
        replacement,
        text[span.end..],
    });
}

fn growthOf(span: Span, replacement: []const u8) isize {
    return @as(isize, @intCast(replacement.len)) -
        @as(isize, @intCast(span.end - span.start));
}

fn shift(offset: usize, growth: isize) usize {
    return @intCast(@as(isize, @intCast(offset)) - growth);
}

const FoundAt = struct {
    marker: usize,
    /// Where the proof went in the working text.
    at: usize,
    /// The growth of the working text before it, which also maps the
    /// rest of its line before `at` back to the text the run was given.
    growth: isize,
};

fn costOf(cost: Search.Cost) Cost {
    return .{
        .ticks = cost.ticks,
        .candidates = cost.candidates,
        .wall_ns = cost.setup_ns + cost.search_ns,
        .searched = cost.searched,
        .depth = cost.depth,
        .untrimmed = cost.untrimmed,
    };
}
