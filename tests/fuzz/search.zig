//! Fuzz target: proof search on markers put in place of real proofs.
//!
//! A proof case that compiles and verifies cleanly has the justifications
//! of up to three of its proof steps (whole lines or inline sub-proofs)
//! replaced by `auto?`, `exact?` or `conversion?`, and the
//! search driver behind `abc search` runs on it with a small work budget.
//! The search must not panic, leak, hang or run away with memory, and
//! must not fail; it must trim every suggestion it returns; and putting
//! each found proof in its marker's place (and the original proofs back
//! on a line where a marker found none, or in a whole proof that names an
//! unknown) must give a file that compiles and verifies.
//! Steps on lines with holes are left alone: a search there may fill the
//! holes differently, which breaks the lines that rely on them. So are
//! proofs that name an unknown and call a tactic (`auto!`): a found proof
//! must suit the lines that share the name, but their calls are not run to
//! see, and one may fail with the value it gives.
const std = @import("std");
const mm0 = @import("mm0");
const harness = @import("harness.zig");

const ProofScript = mm0.ProofScript;
const SearchDriver = mm0.CompilerSupport.SearchDriver;
const Tactics = mm0.CompilerSupport.Tactics;

const max_markers = 3;
const markers = [_][]const u8{ "auto?", "exact?", "conversion?" };

/// A proof step to replace, in the original proof text.
const Step = struct {
    span: ProofScript.Span,
    /// Where the steps whose originals go back together start: the proof
    /// line, or the whole proof when it names an unknown.
    group: usize,
};

fn search(seeds: []const harness.Seed, input: harness.Input) !void {
    const gpa = input.gpa;
    const smith = input.smith;
    const index = smith.index(seeds.len);
    if (try harness.compiledSeed(seeds, index) == null) return;
    const seed = seeds[index];

    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    const steps = try proofSteps(arena.allocator(), seed.mm0, seed.auf);
    if (steps.len == 0) return;

    // Up to `max_markers` steps that do not overlap, in source order.
    var chosen: std.ArrayList(Step) = .empty;
    const wanted = smith.valueRangeAtMost(u8, 1, max_markers);
    for (0..wanted) |_| {
        const step = steps[smith.index(steps.len)];
        for (chosen.items) |other| {
            if (step.span.start < other.span.end and other.span.start < step.span.end) break;
        } else try chosen.append(arena.allocator(), step);
    }
    std.mem.sort(Step, chosen.items, {}, struct {
        fn before(_: void, a: Step, b: Step) bool {
            return a.span.start < b.span.start;
        }
    }.before);

    // The proof text with the markers, and where each marker went.
    var text: std.ArrayList(u8) = .empty;
    const placed = try arena.allocator().alloc(Placed, chosen.items.len);
    const put = try arena.allocator().alloc(SearchDriver.Edit, chosen.items.len);
    var copied: usize = 0;
    for (chosen.items, placed, put) |step, *place, *edit| {
        try text.appendSlice(arena.allocator(), seed.auf[copied..step.span.start]);
        const marker = markers[smith.index(markers.len)];
        place.* = .{
            .at = text.items.len,
            .original = seed.auf[step.span.start..step.span.end],
            .group = step.group,
        };
        edit.* = .{ .span = step.span, .text = marker };
        try text.appendSlice(arena.allocator(), marker);
        copied = step.span.end;
    }
    try text.appendSlice(arena.allocator(), seed.auf[copied..]);
    input.dump("case.mm0", seed.mm0);
    input.dump("case.auf", text.items);

    const zero: ProofScript.Span = .{ .start = 0, .end = 0 };
    const params = [_]mm0.CompilerSupport.Search.ParamDefault{
        .{ .tactic = "auto?", .param = .{ .name = "depth", .name_span = zero, .value = smith.valueRangeAtMost(u8, 1, 4), .value_span = zero, .span = zero } },
        .{ .tactic = "auto?", .param = .{ .name = "budget", .name_span = zero, .value = 1, .value_span = zero, .span = zero } },
    };
    const marked_scripts = try movedScripts(arena.allocator(), seed.scripts, put);
    var result = try SearchDriver.run(gpa, seed.mm0, text.items, .{
        .params = &params,
        .tactics = &(try Tactics.ofTheory(arena.allocator(), marked_scripts)).registry,
    });
    defer result.deinit();

    for (result.markers) |marker| {
        if (marker.outcome == .failed)
            fail(seed, "{s}:{s}: the search failed: {?t}", .{ marker.theorem, marker.label, marker.failure });
        if (marker.cost.untrimmed != 0)
            fail(seed, "{s}:{s}: {d} suggestions came back untrimmed", .{ marker.theorem, marker.label, marker.cost.untrimmed });
    }

    // Each found proof in its marker's place, the original elsewhere. The
    // driver puts a found proof in place before it searches the next
    // marker, so a sibling marker on the line was searched against the
    // rule variables the found proof fixed, and the original may not fit
    // them: a line with any marker not found gets all its originals back.
    // A named unknown ties every line of its proof together, so there the
    // proof is the unit: a found proof may fix a name differently from
    // what an original elsewhere relies on, even one that only cites it.
    const marker_places = try arena.allocator().alloc(*const Placed, result.markers.len);
    for (result.markers, marker_places) |marker, *marker_place| {
        marker_place.* = for (placed) |*place| {
            if (place.at == marker.span.start) break place;
        } else return; // Not a marker this target placed; nothing to check.
        if (marker.outcome == .found and marker.edit == null) return;
    }
    const fills = try arena.allocator().alloc(SearchDriver.Edit, result.markers.len);
    var filled: std.ArrayList(u8) = .empty;
    try filled.appendSlice(arena.allocator(), text.items);
    var i = result.markers.len;
    while (i > 0) {
        i -= 1;
        const marker = result.markers[i];
        const place = marker_places[i];
        const group_found = for (result.markers, marker_places) |other, other_place| {
            if (other_place.group == place.group and other.outcome != .found) break false;
        } else true;
        const edit: SearchDriver.Edit = if (group_found)
            marker.edit.?
        else
            .{ .span = marker.span, .text = place.original };
        fills[i] = edit;
        try filled.replaceRange(arena.allocator(), edit.span.start, edit.span.end - edit.span.start, edit.text);
    }
    input.dump("filled.auf", filled.items);

    var compiler = mm0.Compiler.initWithProof(gpa, seed.mm0, filled.items);
    const filled_scripts = try movedScripts(arena.allocator(), marked_scripts, fills);
    compiler.tactics = &(try Tactics.ofTheory(arena.allocator(), filled_scripts)).registry;
    const mmb = compiler.compileMmb(gpa) catch |err| {
        if (err == error.OutOfMemory) return err;
        fail(seed, "the found proofs do not compile: {t}", .{err});
    };
    defer gpa.free(mmb);
    mm0.verifyPair(gpa, seed.mm0, mmb) catch |err| {
        if (err == error.OutOfMemory) return err;
        fail(seed, "the found proofs do not verify: {t}", .{err});
    };
}

/// `scripts` for the proof text with `edits` made: each is for the proofs
/// from an offset in it on (`Script.from`), which the edits before it move.
fn movedScripts(
    arena: std.mem.Allocator,
    scripts: []const Tactics.Script,
    edits: []const SearchDriver.Edit,
) ![]const Tactics.Script {
    const moved = try arena.dupe(Tactics.Script, scripts);
    for (scripts, moved) |script, *each| {
        for (edits) |edit| {
            if (edit.span.end <= script.from) each.from = each.from + edit.text.len - (edit.span.end - edit.span.start);
        }
    }
    return moved;
}

const Placed = struct {
    /// Where the marker starts in the proof text with markers.
    at: usize,
    /// The proof step it replaced.
    original: []const u8,
    /// The step's `Step.group`.
    group: usize,
};

/// The span of every proof step in `auf` on a line without holes: the
/// line's rule application and each inline sub-proof, nested ones
/// included.
fn proofSteps(arena: std.mem.Allocator, mm0_src: []const u8, auf: []const u8) ![]const Step {
    const holes = try annotationTokens(arena, mm0_src, "@hole");
    const unknowns = try annotationTokens(arena, mm0_src, "@unknown");
    var steps: std.ArrayList(Step) = .empty;
    var parser = ProofScript.Parser.init(arena, auf);
    while (parser.nextItem() catch return steps.items) |item| switch (item) {
        .block => |block| {
            const named = for (block.lines) |line| {
                if (mentionsAny(line.assertion.text, unknowns) or bindsAny(line.application, unknowns)) break true;
            } else false;
            const calls = for (block.lines) |line| {
                if (callsTactic(line.application)) break true;
            } else false;
            if (named and calls) continue;
            for (block.lines) |line| {
                if (mentionsAny(line.assertion.text, holes)) continue;
                try collect(arena, &steps, if (named) block.span.start else line.span.start, line.application);
            }
        },
        .def, .notation => {},
    };
    return steps.items;
}

/// Whether an explicit binding in `application` or its inline sub-proofs
/// mentions one of `tokens`.
fn bindsAny(application: ProofScript.RuleApplication, tokens: []const []const u8) bool {
    for (application.arg_bindings) |binding| {
        if (mentionsAny(binding.formula.text, tokens)) return true;
    }
    for (application.refs) |ref| switch (ref) {
        .application => |child| if (bindsAny(child, tokens)) return true,
        .hyp, .line => {},
    };
    return false;
}

/// Whether `application` or one of its inline sub-proofs is a tactic call.
fn callsTactic(application: ProofScript.RuleApplication) bool {
    if (ProofScript.isTacticCallName(application.rule_name)) return true;
    for (application.refs) |ref| switch (ref) {
        .application => |child| if (callsTactic(child)) return true,
        .hyp, .line => {},
    };
    return false;
}

/// The tokens the `annotation` (`@hole` or `@unknown`) lines declare in
/// `mm0_src`.
fn annotationTokens(arena: std.mem.Allocator, mm0_src: []const u8, annotation: []const u8) ![]const []const u8 {
    var tokens: std.ArrayList([]const u8) = .empty;
    var rest = mm0_src;
    while (std.mem.indexOf(u8, rest, annotation)) |at| {
        rest = std.mem.trimStart(u8, rest[at + annotation.len ..], " \t");
        const end = std.mem.indexOfAny(u8, rest, " \t\r\n") orelse rest.len;
        if (end != 0) try tokens.append(arena, rest[0..end]);
        rest = rest[end..];
    }
    return tokens.items;
}

fn mentionsAny(text: []const u8, tokens: []const []const u8) bool {
    for (tokens) |token| {
        if (std.mem.indexOf(u8, text, token) != null) return true;
    }
    return false;
}

fn collect(arena: std.mem.Allocator, steps: *std.ArrayList(Step), group: usize, application: ProofScript.RuleApplication) !void {
    try steps.append(arena, .{ .span = application.span, .group = group });
    for (application.refs) |ref| switch (ref) {
        .application => |child| try collect(arena, steps, group, child),
        .hyp, .line => {},
    };
}

fn fail(seed: harness.Seed, comptime format: []const u8, args: anytype) noreturn {
    std.debug.print("seed {s}: " ++ format ++ "\n", .{seed.stem} ++ args);
    @panic("search oracle failed");
}

// Up to three markers each spend a budget of 1 (about a second of
// ReleaseFast search, more on bag-heavy theories), and a Debug fuzz build
// runs ten times slower or more; the limit covers that, so it stops only
// a search the budget fails to bound.
test "fuzz proof search" {
    try harness.run("search", .{ .time_limit_s = 120 }, try harness.seeds(), search);
}
