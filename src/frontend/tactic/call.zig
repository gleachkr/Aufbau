//! A tactic call, `auto!`: the tactic whose marker is `auto?`, run by the
//! check of its line, which goes on with the proof the tactic finds.
//!
//! A line's calls are proved left to right, each as a search at the marker
//! would be with the line's other calls still markers, so `auto!` and
//! `auto?` find the same proof. What is unknown in one call's goal can thus
//! come from any premise that is written out, on either side of it.
//!
//! The run works on a walk of its own, over a fork of the line's theorem,
//! and hands back source (`Found`), which the line's check reads as if it
//! had been written. Nothing else of a run reaches the proof: not its
//! terms, its variables or its diagnostics.

const std = @import("std");
const ReclaimingAllocator = @import("../reclaiming_allocator.zig").ReclaimingAllocator;
const api = @import("./api.zig");
const fixture_mod = @import("./fixture.zig");
const land = @import("./source/land.zig");
const tunables = @import("./tunables.zig");
const applicationAtPath = @import("./source/placeholders.zig").applicationAtPath;
const expectedGoalForInlineTarget = @import("./source/inline_target.zig").expectedGoalForInlineTarget;
const Goal = @import("./types.zig").Goal;
const ProofScript = @import("../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Ref = ProofScript.Ref;
const Span = ProofScript.Span;
const CompilerDiag = @import("../diag.zig");
const Check = @import("../compiler/check.zig");
const CheckedIr = @import("../checked_ir.zig");
const Holes = @import("../compiler/holes.zig");
const OpenGoals = @import("../compiler/check/open_goals.zig");
const CompilerContext = @import("../compiler/context.zig").CompilerContext;
const DiagnosticSink = @import("../compiler/diagnostic_sink.zig").DiagnosticSink;

/// The proof of a line, with every call's proof in its place. Every span
/// in what a call found is the call's.
pub const Found = struct {
    /// Lines that go in front of the line.
    lines: []const ProofScript.ProofLine,
    application: RuleApplication,
};

/// Prove the calls of `line`, which states `assertion` and is the next line
/// of `walk`. The result is allocated on the walk's allocator. A call that
/// is malformed or finds nothing fails with its diagnostic set.
pub fn run(
    walk: *const Check.LineWalk,
    line: ProofScript.ProofLine,
    assertion: Holes.ParsedAssertion,
) !Found {
    const allocator = walk.allocator;
    var application = try asMarkers(walk, line, line.application);
    var lines: std.ArrayListUnmanaged(ProofScript.ProofLine) = .empty;
    var path: std.ArrayListUnmanaged(usize) = .empty;
    while (try markerPath(allocator, application, &path)) {
        var marked = line;
        marked.application = application;
        const marker = applicationAtPath(application, path.items).?;
        const proof = try prove(walk, marked, assertion, path.items, marker);
        try lines.appendSlice(allocator, proof.lines);
        application = if (proof.whole_line or path.items.len == 0)
            proof.by.application
        else
            try land.applicationWithReplacedRef(allocator, application, path.items, proof.by);
        path.clearRetainingCapacity();
    }
    return .{ .lines = lines.items, .application = application };
}

/// `application` with each call `name!` written as the marker `name?`.
fn asMarkers(
    walk: *const Check.LineWalk,
    line: ProofScript.ProofLine,
    application: RuleApplication,
) !RuleApplication {
    const allocator = walk.allocator;
    var out = application;
    if (ProofScript.isTacticCallName(application.rule_name)) {
        const name = application.rule_name;
        const marker = try std.mem.concat(allocator, u8, &.{ name[0 .. name.len - 1], "?" });
        const registry = walk.theory.provider_states.registry;
        var tactic = (registry.find(marker) orelse
            return fail(walk, line, application, error.UnknownTactic, .none, application.rule_span)).*;
        if (application.refs_span orelse blk: {
            break :blk if (application.arg_bindings.len == 0) null else application.arg_bindings[0].span;
        }) |span| return fail(walk, line, application, error.TacticArguments, .none, span);
        // The messages name the tactic as it is written here.
        tactic.marker = name;
        const issues = try tunables.validateSearchParams(allocator, &tactic, application.search_params);
        if (issues.len != 0) return fail(walk, line, application, error.TacticParameter, .{
            .tactic_parameter = .{ .problem = issues[0].message },
        }, issues[0].span);
        out.rule_name = marker;
        return out;
    }
    if (!ProofScript.applicationHasTacticCall(application)) return out;
    const refs = try allocator.dupe(Ref, application.refs);
    for (refs) |*ref| switch (ref.*) {
        .application => |child| ref.* = .{ .application = try asMarkers(walk, line, child) },
        .hyp, .line => {},
    };
    out.refs = refs;
    return out;
}

/// Append the path to the first marker of `application` to `path`; false
/// when it has none.
fn markerPath(
    allocator: std.mem.Allocator,
    application: RuleApplication,
    path: *std.ArrayListUnmanaged(usize),
) !bool {
    if (ProofScript.isSearchPlaceholderRuleName(application.rule_name)) return true;
    for (application.refs, 0..) |ref, idx| switch (ref) {
        .application => |child| {
            try path.append(allocator, idx);
            if (try markerPath(allocator, child, path)) return true;
            _ = path.pop();
        },
        .hyp, .line => {},
    };
    return false;
}

/// The proof of the marker at `path` in `line`.
fn prove(
    walk: *const Check.LineWalk,
    line: ProofScript.ProofLine,
    assertion: Holes.ParsedAssertion,
    path: []const usize,
    marker: RuleApplication,
) !land.Proof {
    const outer = walk.compiler;
    const theory = walk.theory;
    // The run's memory is freed with it, so it is not the theorem's arena
    // that holds it.
    var work_state = ReclaimingAllocator.init(
        if (outer.theorem_scratch) |arena| arena.child_allocator else walk.allocator,
    );
    defer work_state.deinit();
    const work = work_state.allocator();
    const parser_allocator = theory.parser.swapAllocator(work);
    defer _ = theory.parser.swapAllocator(parser_allocator);

    const proof_src = outer.proof_source.?;
    var sink = DiagnosticSink.init(outer.source, proof_src);
    var compiler = CompilerContext.init(outer.source, proof_src, .none, &sink);
    // The line's other calls stand as markers, admitted as their goals.
    compiler.allow_search_placeholders = true;
    compiler.run_tactics = false;

    var theorem = try walk.theorem.fork(work);
    var own = try Check.LineWalk.init(&compiler, work, theory, walk.assertion, walk.block, &theorem);
    try own.checked.appendSlice(work, walk.checked.items);
    own.last = walk.last;
    // Read only: a tactic's lines have no holes.
    own.unknowns = walk.unknowns;
    var labels = walk.labels.iterator();
    while (labels.next()) |entry| try own.labels.put(entry.key_ptr.*, entry.value_ptr.*);
    var vars = walk.theorem_vars.iterator();
    while (vars.next()) |entry| try own.theorem_vars.put(entry.key_ptr.*, entry.value_ptr.*);

    var fixture = fixture_mod.fixtureAt(.{ .theory = theory, .assertion = walk.assertion });
    const context = fixture_mod.searchContext(
        work,
        &fixture,
        &own.labels,
        &own.checked,
        &own.diag_scratch,
        &own.rule_unify_cache,
    );
    const line_goal: Goal = switch (assertion) {
        .concrete => |expr| .{ .concrete = expr },
        .holey => |surface| .{ .holey = surface },
    };
    const expectation = if (path.len == 0) null else try expectedGoalForInlineTarget(
        &compiler,
        &context,
        line,
        line_goal,
        path,
        &theorem,
        &own.theorem_vars,
    );
    var site: api.Site = .{
        .work = work,
        .mm0_src = outer.source,
        .proof_src = proof_src,
        .options = .{ .max_results = 1 },
        .point = .{ .theory = theory, .assertion = walk.assertion },
        .params = marker.search_params,
        .compiler = &compiler,
        .context = &context,
        .theorem = &theorem,
        .theorem_vars = &own.theorem_vars,
        .walk = &own,
        .block = walk.block,
        .line = line,
        .path = path,
        .marker = marker,
        .line_goal = line_goal,
        .goal = if (path.len == 0)
            line_goal
        else
            .{ .implicit_whole_conclusion = if (expectation) |expected| expected.query else null },
        .inline_expectation = expectation,
        .match_span = marker.span,
    };
    const tactic = theory.provider_states.registry.find(marker.rule_name).?;
    const outcome = try tactic.run(tactic.ctx, &site);
    if (try land.first(&site, outcome)) |proof| return try placed(walk.allocator, proof, marker.span);

    const goal: ?[]const u8 = if (expectation) |expected| try OpenGoals.formatGoal(
        work,
        &theorem,
        &theory.env,
        &theory.parser,
        &own.theorem_vars,
        expected.query,
    ) else null;
    return fail(walk, line, marker, error.TacticFailed, .{ .tactic_failure = .{
        .goal = if (goal) |text| try walk.allocator.dupe(u8, text) else null,
        .stop = if (outcome.end.stop) |stop| @tagName(stop) else null,
        .exhaustive = outcome.end.exhaustive,
    } }, marker.rule_span);
}

fn fail(
    walk: *const Check.LineWalk,
    line: ProofScript.ProofLine,
    call: RuleApplication,
    err: CompilerDiag.DiagnosticError,
    detail: CompilerDiag.DiagnosticDetail,
    span: Span,
) anyerror {
    walk.compiler.setProof(CompilerDiag.withPhase(.{
        .kind = .tactic_call,
        .err = err,
        .theorem_name = walk.assertion.name,
        .line_label = line.label,
        // As written: a marker's name differs from its call's in the mark.
        .rule_name = proofText(walk, call.rule_span),
        .span = span,
        .detail = detail,
    }, .theorem_application));
    return err;
}

fn proofText(walk: *const Check.LineWalk, span: Span) []const u8 {
    return walk.compiler.proof_source.?[span.start..span.end];
}

/// `proof` copied to `allocator`, every span in it `span`.
fn placed(allocator: std.mem.Allocator, proof: land.Proof, span: Span) !land.Proof {
    const lines = try allocator.alloc(ProofScript.ProofLine, proof.lines.len);
    for (proof.lines, lines) |line, *out| out.* = .{
        .label = try allocator.dupe(u8, line.label),
        .label_span = span,
        .assertion = .{ .text = try allocator.dupe(u8, line.assertion.text), .span = span },
        .application = try placedApplication(allocator, line.application, span),
        .span = span,
    };
    return .{
        .lines = lines,
        .by = try placedRef(allocator, proof.by, span),
        .whole_line = proof.whole_line,
    };
}

fn placedRef(allocator: std.mem.Allocator, ref: Ref, span: Span) std.mem.Allocator.Error!Ref {
    return switch (ref) {
        .hyp => |hyp| .{ .hyp = .{
            .index = hyp.index,
            .name = if (hyp.name) |name| try allocator.dupe(u8, name) else null,
            .span = span,
        } },
        .line => |line| .{ .line = .{ .label = try allocator.dupe(u8, line.label), .span = span } },
        .application => |app| .{ .application = try placedApplication(allocator, app, span) },
    };
}

fn placedApplication(
    allocator: std.mem.Allocator,
    app: RuleApplication,
    span: Span,
) std.mem.Allocator.Error!RuleApplication {
    const bindings = try allocator.alloc(ProofScript.ArgBinding, app.arg_bindings.len);
    for (app.arg_bindings, bindings) |binding, *out| out.* = .{
        .name = try allocator.dupe(u8, binding.name),
        .name_span = span,
        .formula = .{ .text = try allocator.dupe(u8, binding.formula.text), .span = span },
        .span = span,
    };
    const refs = try allocator.alloc(Ref, app.refs.len);
    for (app.refs, refs) |ref, *out| out.* = try placedRef(allocator, ref, span);
    return .{
        // A marker the proof leaves standing keeps its parameters.
        .search_params = try allocator.dupe(ProofScript.SearchParam, app.search_params),
        .rule_name = try allocator.dupe(u8, app.rule_name),
        .rule_span = span,
        .arg_bindings = bindings,
        .refs = refs,
        .span = span,
    };
}
