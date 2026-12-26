//! A tactic call, `auto!`: the tactic whose marker is `auto?`, run by the
//! check of its line, which goes on with the proof the tactic finds.
//!
//! A line's calls are proved left to right, each as a search at the marker
//! would be with the calls before it proved and those after it still
//! markers. What is unknown in one call's goal can thus come from any
//! premise that is written out, on either side of it, and from the proofs
//! before it.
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
const check_stack_guard_bytes = @import("../compiler/check/apply.zig").check_stack_guard_bytes;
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
const KeptCalls = @import("../compiler/kept_calls.zig").KeptCalls;
const KeyHasher = @import("../compiler/kept_calls.zig").KeyHasher;
const ExprId = @import("../expr.zig").ExprId;
const DiagnosticSink = @import("../compiler/diagnostic_sink.zig").DiagnosticSink;

/// How deep calls may nest in the proofs of calls. A tactic whose proof
/// calls the tactic again on a goal no smaller would go on for ever. Checking
/// each level takes stack, which this also bounds.
const max_found_depth = 64;

/// The proof of a line, with every call's proof in its place. Every span
/// in what a call found is the call's.
pub const Found = struct {
    /// Lines that go in front of the line.
    lines: []const ProofScript.ProofLine,
    application: RuleApplication,
};

/// Where the proofs of a line's calls come from.
pub const Calls = struct {
    /// Take the proof kept from an earlier check for a call that has one.
    use_kept: bool = false,
    /// How many were taken.
    kept: usize = 0,
    /// The proofs tactics found, to be kept once the line has checked.
    found: std.ArrayListUnmanaged(struct { key: u64, proof: land.Proof }) = .empty,
};

/// Prove the calls of `line`, which states `assertion` and is the next line
/// of `walk`. The result is allocated on the walk's allocator. A call that
/// is malformed or finds nothing fails with its diagnostic set.
pub fn run(
    walk: *Check.LineWalk,
    line: ProofScript.ProofLine,
    assertion: Holes.ParsedAssertion,
    calls: *Calls,
) !Found {
    const allocator = walk.allocator;
    if (walk.compiler.found_depth == max_found_depth) {
        // The line is part of a call's proof, so its every span is that call.
        return fail(walk, line, line.application, error.TacticNesting, .none, line.application.rule_span);
    }
    var application = try asMarkers(walk, line, line.application);
    var lines: std.ArrayListUnmanaged(ProofScript.ProofLine) = .empty;
    var path: std.ArrayListUnmanaged(usize) = .empty;
    while (try markerPath(allocator, application, &path)) {
        var marked = line;
        marked.application = application;
        const marker = applicationAtPath(application, path.items).?;
        const proof = try prove(walk, marked, assertion, path.items, marker, lines.items, calls) orelse break;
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
        var tactic = (registry.findAt(marker, walk.block.span.start) orelse return fail(
            walk,
            line,
            application,
            error.UnknownTactic,
            if (registry.broken_scripts) |reason| .{ .tactic_failure = .{ .reason = reason } } else .none,
            application.rule_span,
        )).*;
        if (tactic.takes_arguments) {
            for (application.refs) |ref| try checkCitation(walk, line, application, ref);
        } else if (application.refs_span orelse blk: {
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

/// Report `ref`, an argument of the call `application`, when it cites
/// nothing.
fn checkCitation(
    walk: *const Check.LineWalk,
    line: ProofScript.ProofLine,
    application: RuleApplication,
    ref: Ref,
) !void {
    const err: CompilerDiag.DiagnosticError, const span = switch (ref) {
        .application => return,
        .line => |cited| if (walk.labels.get(cited.label) == null)
            .{ error.UnknownLabel, cited.span }
        else
            return,
        .hyp => |cited| switch (ProofScript.resolveHypRef(
            walk.theorem.theorem_hyp_names,
            walk.theorem.theorem_hyps.items.len,
            cited,
        )) {
            .index => return,
            .unknown => .{ error.UnknownHypothesisRef, cited.span },
            .ambiguous => .{ error.AmbiguousHypothesisRef, cited.span },
        },
    };
    return fail(walk, line, application, err, .none, span);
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

/// The proof of the marker at `path` in `line`, which the lines `before`
/// come before: what the calls left of it needed. Null when one of those is
/// wrong, which the check of the line is to report.
fn prove(
    walk: *Check.LineWalk,
    line: ProofScript.ProofLine,
    assertion: Holes.ParsedAssertion,
    path: []const usize,
    marker: RuleApplication,
    before: []const ProofScript.ProofLine,
    calls: *Calls,
) !?land.Proof {
    const outer = walk.compiler;
    const theory = walk.theory;
    var place: Placement = .{ .allocator = walk.allocator, .span = marker.span, .walk = walk };
    const nth = walk.calls;
    walk.calls += 1;
    if (outer.found_calls) |found| {
        if (found.get(walk.assertion.name, nth, marker.span)) |came_to| switch (came_to) {
            .proof => |proof| return try place.proof(proof),
            .failure => |failure| {
                outer.setProof(failure.diagnostic);
                return failure.err;
            },
        };
    }
    try checkStack(walk, line, marker);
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
    const sink: *DiagnosticSink = try .create(work, outer.source, proof_src);
    var compiler = CompilerContext.init(outer.source, proof_src, .none, sink);
    // The line's other calls stand as markers, admitted as their goals.
    compiler.allow_search_placeholders = true;
    compiler.run_tactics = false;
    compiler.debug.tactics = outer.debug.tactics;
    // What it has checked is part of this check, if that is one a tactic
    // asked for: so is its cost, its nesting and its stack.
    compiler.work_budget = outer.work_budget;
    compiler.found_depth = outer.found_depth + 1;
    compiler.stack_base = outer.stack_base;

    var theorem = try walk.theorem.fork(work);
    var own = try Check.LineWalk.init(&compiler, work, theory, walk.assertion, walk.block, &theorem);
    own.checked = try walk.checked.fork(work, walk.checked.len());
    own.labels.base = &walk.labels;
    own.fact_indexes.base = &walk.fact_indexes;
    own.fact_indexes.first = walk.factCount();
    own.unknowns = try walk.unknowns.fork(work);
    own.theorem_vars = try walk.theorem_vars.cloneWithAllocator(work);
    own.fork_of = walk;
    own.found_lines = walk.found_lines;
    for (before) |found| _ = own.step(found) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return null,
    };

    var fixture = fixture_mod.fixtureAt(.{ .theory = theory, .assertion = walk.assertion });
    const context = fixture_mod.searchContext(
        work,
        &fixture,
        &own.labels,
        &own.checked,
        &own.diag_scratch,
        &own.rule_unify_cache,
        &own.unknowns,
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
    const tactic = theory.provider_states.registry.find(marker.rule_name).?;
    const key: ?u64 = if (outer.editor.kept_calls) |theorem_calls| key: {
        const goal: ?ExprId = if (expectation) |expected| expected.query else switch (assertion) {
            .concrete => |expr| if (path.len == 0) expr else null,
            .holey => null,
        };
        var hasher: KeyHasher = .{};
        hasher.application(marker);
        if (tactic.scripted) hasher.number(theory.provider_states.registry.scriptsAt(walk.block.span.start));
        hasher.number(@intFromBool(path.len == 0));
        // A goal not known whole is known by its line.
        hasher.text(if (goal) |expr| try OpenGoals.formatGoal(
            work,
            &theorem,
            &theory.env,
            &theory.parser,
            &own.theorem_vars,
            expr,
        ) orelse line.assertion.text else line.assertion.text);
        const key = hasher.final();
        if (calls.use_kept) if (KeptCalls.proof(theorem_calls, key)) |kept| {
            calls.kept += 1;
            return try place.proof(kept);
        };
        // The proof this call is in is no good: the call it is of runs.
        if (outer.only_kept) return error.TacticFailed;
        outer.editor.memo.?.calls.runs += 1;
        break :key key;
    } else null;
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
    const outcome = try tactic.run(tactic.ctx, &site);
    if (try land.first(&site, outcome)) |proof| {
        if (key) |known| try calls.found.append(walk.allocator, .{
            .key = known,
            .proof = try copyProof(walk.allocator, proof),
        });
        if (outer.found_calls) |found| {
            try found.add(walk.assertion.name, marker.span, .{ .proof = proof });
        }
        return try place.proof(proof);
    }

    const goal: ?[]const u8 = if (expectation) |expected| try OpenGoals.formatGoal(
        work,
        &theorem,
        &theory.env,
        &theory.parser,
        &own.theorem_vars,
        expected.query,
    ) else null;
    const reason = outcome.broken orelse outcome.detail;
    var called = marker;
    called.rule_name = try std.mem.concat(walk.allocator, u8, &.{
        marker.rule_name[0 .. marker.rule_name.len - 1],
        "!",
    });
    const err = fail(walk, line, called, if (outcome.broken == null) error.TacticFailed else error.TacticBroken, .{ .tactic_failure = .{
        .goal = if (goal) |text| try walk.allocator.dupe(u8, text) else null,
        .reason = if (reason) |text| try walk.allocator.dupe(u8, text) else null,
        .stop = if (outcome.end.stop) |stop| @tagName(stop) else null,
        .exhaustive = outcome.end.exhaustive,
    } }, marker.rule_span);
    if (outer.found_calls) |found| try found.add(walk.assertion.name, marker.span, .{
        .failure = &.{ .err = err, .diagnostic = outer.getDiagnostic().? },
    });
    return err;
}

/// The stack the checks and tactics around a run may have used when it
/// starts. The rest of what the checker allows is for the run.
const run_stack_bytes = check_stack_guard_bytes / 4 * 3;

/// Fail the call `marker` when too little of the stack is left to run it.
fn checkStack(walk: *const Check.LineWalk, line: ProofScript.ProofLine, marker: RuleApplication) !void {
    if (walk.compiler.stack_base.? -| @frameAddress() <= run_stack_bytes) return;
    return fail(walk, line, marker, error.CheckStackExhausted, .none, marker.rule_span);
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
        .rule_name = call.rule_name,
        .span = span,
        .detail = detail,
    }, .theorem_application));
    return err;
}

/// A copy of `proof`, whose spans mean nothing, on `allocator`.
pub fn copyProof(allocator: std.mem.Allocator, proof: land.Proof) !land.Proof {
    var place: Placement = .{ .allocator = allocator, .span = .{ .start = 0, .end = 0 } };
    return try place.proof(proof);
}

/// Copies a proof out of a tactic's run into the walk.
const Placement = struct {
    allocator: std.mem.Allocator,
    /// The call's, which every span in the copy is.
    span: Span,
    /// The walk the copy is for. Null leaves its labels as they are.
    walk: ?*Check.LineWalk = null,
    /// The labels of the proof's own lines, by those the tactic gave them.
    /// No label in a source has a `!`, and each is new in the walk: a line
    /// may hold several calls, and a call's proof further ones.
    labels: std.StringHashMapUnmanaged([]const u8) = .empty,

    fn proof(self: *Placement, from: land.Proof) !land.Proof {
        const lines = try self.allocator.alloc(ProofScript.ProofLine, from.lines.len);
        for (from.lines, lines) |line, *out| {
            const by = try self.application(line.application);
            const label = if (self.walk) |walk| label: {
                walk.found_lines += 1;
                break :label try std.fmt.allocPrint(self.allocator, "{s}!{d}", .{ line.label, walk.found_lines });
            } else try self.allocator.dupe(u8, line.label);
            try self.labels.put(self.allocator, line.label, label);
            out.* = .{
                .label = label,
                .label_span = self.span,
                .assertion = .{
                    .text = try self.allocator.dupe(u8, line.assertion.text),
                    .span = self.span,
                },
                .application = by,
                .span = self.span,
            };
        }
        return .{ .lines = lines, .by = try self.ref(from.by), .whole_line = from.whole_line };
    }

    fn ref(self: *Placement, from: Ref) std.mem.Allocator.Error!Ref {
        return switch (from) {
            .hyp => |hyp| .{ .hyp = .{
                .index = hyp.index,
                .name = if (hyp.name) |name| try self.allocator.dupe(u8, name) else null,
                .span = self.span,
            } },
            .line => |line| .{ .line = .{
                .label = self.labels.get(line.label) orelse try self.allocator.dupe(u8, line.label),
                .span = self.span,
            } },
            .application => |app| .{ .application = try self.application(app) },
        };
    }

    fn application(self: *Placement, from: RuleApplication) std.mem.Allocator.Error!RuleApplication {
        const bindings = try self.allocator.alloc(ProofScript.ArgBinding, from.arg_bindings.len);
        for (from.arg_bindings, bindings) |binding, *out| out.* = .{
            .name = try self.allocator.dupe(u8, binding.name),
            .name_span = self.span,
            .formula = .{
                .text = try self.allocator.dupe(u8, binding.formula.text),
                .span = self.span,
            },
            .span = self.span,
        };
        const refs = try self.allocator.alloc(Ref, from.refs.len);
        for (from.refs, refs) |each, *out| out.* = try self.ref(each);
        const params = try self.allocator.dupe(ProofScript.SearchParam, from.search_params);
        for (params) |*param| param.* = .{
            .name = try self.allocator.dupe(u8, param.name),
            .name_span = self.span,
            .value = param.value,
            .value_span = self.span,
            .span = self.span,
        };
        return .{
            .rule_name = try self.allocator.dupe(u8, from.rule_name),
            .rule_span = self.span,
            .arg_bindings = bindings,
            .search_params = params,
            .refs = refs,
            // A call the proof leaves standing is refused arguments by this.
            .refs_span = if (from.refs.len == 0) null else self.span,
            .span = self.span,
        };
    }
};
