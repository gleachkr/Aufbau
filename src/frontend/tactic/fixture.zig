//! Search fixture: the theory and target assertion a search runs against.
//! The editor's search builds one with `fixtureForSourceTarget`, which runs
//! the analysis walk up to the target (`Analyze.blockPoint`); the
//! unit tests build theirs with the `.mm0`-only walks in `tests/helpers.zig`.
//! Also the helpers both share (`parseGoal`, `searchContext`) and
//! `readProofCase`.

const std = @import("std");
const types = @import("./types.zig");
const TheoremContext = @import("../expr.zig").TheoremContext;
const ParseRecovery = @import("../parse_recovery.zig");
const AssertionStmt = ParseRecovery.AssertionStmt;
const ProofScript = @import("../proof_script.zig");
const CompilerDiag = @import("../diag.zig");
const CompilerContext = @import("../compiler/context.zig").CompilerContext;
const CheckedIr = @import("../checked_ir.zig");
const CheckedLines = CheckedIr.CheckedLines;
const Inference = @import("../compiler/inference.zig");
const Unknowns = @import("../compiler/check.zig").Unknowns;
const Holes = @import("../compiler/holes.zig");
const DiagnosticSink = @import("../compiler/diagnostic_sink.zig").DiagnosticSink;
const Analyze = @import("../compiler/pipeline/analyze.zig");
const TheoryState = @import("../compiler/theory_state.zig").TheoryState;
const tactic = @import("./api.zig");
const Goal = types.Goal;
const Context = types.Context;
const NameExprMap = types.NameExprMap;
const LabelIndexMap = types.LabelIndexMap;

/// A search target resolved from a proof source: the enclosing block plus the
/// path to the specific line/inline application to search at. Consumed by
/// `fixtureForSourceTarget`; produced by `findSearchLine`.
pub const SourceTarget = struct {
    block: ProofScript.ProofBlock,
    line_index: usize,
    path: []const usize,
};

pub const Fixture = struct {
    theory: *TheoryState,
    assertion: AssertionStmt,
    available_rule_count: usize,
};

pub fn fixtureForSourceTarget(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    target: SourceTarget,
    known_bodies: ?ProofScript.KnownBodies,
    tactics: ?*const tactic.Registry,
) !Fixture {
    // The analysis walk, which recovers from a broken statement or local
    // item by dropping it, so a broken statement earlier in the file
    // silences neither the analysis nor the search of a later theorem. It
    // checks no proof, so an unfinished one before the target is no trouble.
    // Its proof stream is lenient like the target's parse, so the target
    // lemma's span matches.
    return fixtureAt(try Analyze.blockPoint(allocator, mm0_src, proof_src, target.block, known_bodies, tactics));
}

/// The fixture of a search at the block the walk reached at `point`.
pub fn fixtureAt(point: Analyze.BlockPoint) Fixture {
    return .{
        .theory = point.theory,
        .assertion = point.assertion,
        .available_rule_count = point.theory.env.rules.items.len,
    };
}

pub fn readProofCase(
    allocator: std.mem.Allocator,
    stem: []const u8,
    ext: []const u8,
) ![]u8 {
    const path = try std.fmt.allocPrint(
        allocator,
        "tests/proof_cases/{s}.{s}",
        .{ stem, ext },
    );
    defer allocator.free(path);
    return try std.Io.Dir.cwd().readFileAlloc(std.testing.io, path, allocator, .unlimited);
}

pub fn parseGoal(
    fixture: *Fixture,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    text: []const u8,
) !Goal {
    const parsed = try Holes.parseAssertion(
        &fixture.theory.parser,
        theorem,
        theorem_vars,
        &fixture.theory.sort_vars,
        text,
    );
    return switch (parsed) {
        .concrete => |expr| .{ .concrete = expr },
        .holey => |expr| .{ .holey = expr },
    };
}

/// The search context over the fixture's theory and target, with the
/// caller's per-search state.
pub fn searchContext(
    allocator: std.mem.Allocator,
    fixture: *Fixture,
    labels: *LabelIndexMap,
    checked: *CheckedLines,
    diag_scratch: *CompilerDiag.Scratch,
    rule_unify_cache: *Inference.RuleUnifyCache,
    unknowns: ?*Unknowns,
) Context {
    return .{
        .allocator = allocator,
        .parser = &fixture.theory.parser,
        .env = &fixture.theory.env,
        .registry = &fixture.theory.registry,
        .provider_states = &fixture.theory.provider_states,
        .rule_catalog = &fixture.theory.rule_catalog,
        .fresh_bindings = &fixture.theory.fresh_bindings,
        .freshen_bindings = &fixture.theory.freshen_bindings,
        .views = &fixture.theory.views,
        .sort_vars = &fixture.theory.sort_vars,
        .assertion = fixture.assertion,
        .labels = labels,
        .checked = checked,
        .diag_scratch = diag_scratch,
        .rule_unify_cache = rule_unify_cache,
        .unknowns = unknowns,
        .available_rule_count = fixture.available_rule_count,
    };
}
