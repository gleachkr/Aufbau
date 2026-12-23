const builtin = @import("builtin");
const std = @import("std");
const ExprId = @import("../expr.zig").ExprId;
const ViewTrace = @import("../view_trace.zig");
const text_util = @import("../text_util.zig");
const DebugTrace = @import("../debug.zig");
const SemanticCompare = @import("./semantic_compare.zig");
const StructuralItems = @import("./items.zig");
const types = @import("./types.zig");
const BranchState = types.BranchState;

pub const SolutionPreference = enum {
    first,
    minimal_structural,
};

pub const AmbiguityReport = struct {
    distinct_solution_count: usize = 0,
    chosen_bindings: ?[]const u8 = null,
    alternative_bindings: ?[]const u8 = null,
};

pub fn pickUniqueSolution(
    self: anytype,
    states: []const BranchState,
    preference: SolutionPreference,
) anyerror![]const ExprId {
    if (states.len == 0) return error.UnifyMismatch;

    var distinct_idxs = std.ArrayListUnmanaged(usize).empty;
    defer distinct_idxs.deinit(self.allocator);
    // Every solution the structural enumeration would have produced: a
    // distinct state stands for `multiplicity` covers (see
    // `BranchState.multiplicity`), so the count is their sum.
    var solution_count: usize = 0;

    var saw_incomplete = false;
    for (states, 0..) |state, idx| {
        for (state.rule_bindings) |binding| {
            if (binding == null) {
                saw_incomplete = true;
                break;
            }
        }
        if (saw_incomplete) {
            saw_incomplete = false;
            continue;
        }

        var already_seen = false;
        for (distinct_idxs.items) |seen_idx| {
            if (try SemanticCompare.sameRuleBindingsCompatible(
                self,
                states[seen_idx].rule_bindings,
                state.rule_bindings,
            )) {
                already_seen = true;
                break;
            }
        }
        if (!already_seen) {
            try distinct_idxs.append(self.allocator, idx);
            solution_count +|= state.multiplicity;
        }
    }

    if (distinct_idxs.items.len == 0) {
        try recordUndetermined(self, states, preference);
        return error.MissingBinderAssignment;
    }

    const chosen_distinct_idx = try chooseDistinctSolution(
        self,
        states,
        distinct_idxs.items,
        preference,
    );
    if (solution_count > 1) {
        self.ambiguity_warning = true;
        try captureAmbiguityReport(
            self,
            states,
            distinct_idxs.items,
            chosen_distinct_idx,
            solution_count,
        );
        if (self.debug.inference) {
            try debugPrintAmbiguousSolutions(
                self,
                states,
                distinct_idxs.items,
                chosen_distinct_idx,
                preference,
            );
        }
    }

    const chosen = states[distinct_idxs.items[chosen_distinct_idx]]
        .rule_bindings;
    const result = try self.allocator.alloc(ExprId, chosen.len);
    for (chosen, 0..) |binding, idx| {
        result[idx] = binding.?;
    }
    return result;
}

/// Every reading left a rule binder unsolved: keep what they agree on, the
/// binder none of them solved, and the reading `preference` picks
/// (`Solver.undetermined`).
fn recordUndetermined(
    self: anytype,
    states: []const BranchState,
    preference: SolutionPreference,
) !void {
    const all = try self.allocator.alloc(usize, states.len);
    defer self.allocator.free(all);
    for (all, 0..) |*idx, state_idx| idx.* = state_idx;
    const chosen = all[try chooseDistinctSolution(self, states, all, preference)];
    const reading = try self.real_allocator.dupe(?ExprId, states[chosen].rule_bindings);
    errdefer self.real_allocator.free(reading);
    const bindings = try self.real_allocator.dupe(?ExprId, states[0].rule_bindings);
    errdefer self.real_allocator.free(bindings);
    var missing: ?usize = null;
    var first_null: ?usize = null;
    for (bindings, 0..) |*binding, idx| {
        var solved = binding.* != null;
        for (states[1..]) |state| {
            const other = state.rule_bindings[idx] orelse {
                binding.* = null;
                continue;
            };
            solved = true;
            if (binding.*) |value| {
                if (value != other) binding.* = null;
            }
        }
        if (missing == null and !solved) missing = idx;
        if (first_null == null and binding.* == null) first_null = idx;
    }
    self.clearUndetermined();
    self.undetermined = .{
        .bindings = bindings,
        .reading = reading,
        .missing = missing orelse first_null.?,
    };
}

/// The index in `distinct_idxs` of the candidate `preference` picks:
/// `minimal_structural` is the first whose structural bindings have the
/// fewest members in all.
fn chooseDistinctSolution(
    self: anytype,
    states: []const BranchState,
    distinct_idxs: []const usize,
    preference: SolutionPreference,
) !usize {
    if (distinct_idxs.len == 0) return error.UnifyMismatch;
    switch (preference) {
        .first => return 0,
        .minimal_structural => {},
    }

    const ranks = try self.allocator.alloc(usize, distinct_idxs.len);
    defer self.allocator.free(ranks);
    @memset(ranks, 0);
    const first = states[distinct_idxs[0]].rule_bindings;
    for (first, 0..) |shared, idx| {
        // A value every candidate shares adds the same to each rank.
        for (distinct_idxs[1..]) |state_idx| {
            if (states[state_idx].rule_bindings[idx] != shared) break;
        } else continue;
        const sort_name = StructuralItems.getBinderSort(
            self,
            .rule,
            idx,
        ) orelse continue;
        const combiner = try self.registry.resolveStructuralCombinerForSort(
            self.env,
            sort_name,
        ) orelse continue;
        const profile = types.StructuralProfile.init(combiner);
        for (distinct_idxs, ranks) |state_idx, *rank| {
            const binding = states[state_idx].rule_bindings[idx] orelse continue;
            var items = std.ArrayListUnmanaged(ExprId).empty;
            defer items.deinit(self.allocator);
            try StructuralItems.collectCanonicalStructuralItems(
                self,
                binding,
                profile,
                &items,
            );
            rank.* += items.items.len;
        }
    }
    return std.mem.findMin(usize, ranks);
}

fn captureAmbiguityReport(
    self: anytype,
    states: []const BranchState,
    distinct_idxs: []const usize,
    chosen_distinct_idx: usize,
    solution_count: usize,
) !void {
    // A Solver can solve more than once (the holey->plain fallback, and the
    // symbolic-rule retry), and the summaries live on `real_allocator` with a
    // single free in `deinit`. Drop any previous pair before overwriting.
    if (self.ambiguity_report.chosen_bindings) |summary| {
        self.real_allocator.free(summary);
        self.ambiguity_report.chosen_bindings = null;
    }
    if (self.ambiguity_report.alternative_bindings) |summary| {
        self.real_allocator.free(summary);
        self.ambiguity_report.alternative_bindings = null;
    }
    self.ambiguity_report.distinct_solution_count = solution_count;
    if (distinct_idxs.len == 0) return;

    self.ambiguity_report.chosen_bindings = try formatBindingSummary(
        self,
        states[distinct_idxs[chosen_distinct_idx]].rule_bindings,
    );
    if (distinct_idxs.len > 1) {
        const alt_idx: usize = if (chosen_distinct_idx == 0) 1 else 0;
        self.ambiguity_report.alternative_bindings = try formatBindingSummary(
            self,
            states[distinct_idxs[alt_idx]].rule_bindings,
        );
    }
}

fn formatBindingSummary(
    self: anytype,
    bindings: []const ?ExprId,
) ![]const u8 {
    var out = std.ArrayListUnmanaged(u8).empty;
    errdefer out.deinit(self.allocator);

    var emitted: usize = 0;
    for (bindings, 0..) |binding, idx| {
        if (emitted == 3) break;
        if (emitted != 0) {
            try out.appendSlice(self.allocator, "; ");
        }

        const name = self.rule.arg_names[idx] orelse "_";
        try out.print(self.allocator, "{s} = ", .{name});
        if (binding) |expr_id| {
            const text = try ViewTrace.formatExpr(
                self.allocator,
                self.theorem,
                self.env,
                expr_id,
            );
            defer self.allocator.free(text);
            try appendTruncatedText(&out, self.allocator, text, 48);
        } else {
            try out.appendSlice(self.allocator, "<unsolved>");
        }
        emitted += 1;
    }

    if (bindings.len > emitted) {
        try out.print(
            self.allocator,
            "; +{d} more",
            .{bindings.len - emitted},
        );
    }
    return try out.toOwnedSlice(self.allocator);
}

fn debugPrintAmbiguousSolutions(
    self: anytype,
    states: []const BranchState,
    distinct_idxs: []const usize,
    chosen_distinct_idx: usize,
    preference: SolutionPreference,
) !void {
    if (comptime builtin.target.os.tag == .freestanding) return;

    DebugTrace.traceInference(
        self.debug,
        "omitted binders left {d} distinct final solutions; " ++
            "choosing by {s}",
        .{ distinct_idxs.len, solutionPreferenceName(preference) },
    );
    for (distinct_idxs, 0..) |state_idx, choice_idx| {
        DebugTrace.traceInference(
            self.debug,
            "  solution {d}{s}",
            .{
                choice_idx + 1,
                if (choice_idx == chosen_distinct_idx) " (chosen)" else "",
            },
        );
        try debugPrintRuleBindings(self, states[state_idx].rule_bindings);
    }
}

fn debugPrintRuleBindings(
    self: anytype,
    bindings: []const ?ExprId,
) !void {
    for (bindings, 0..) |binding, idx| {
        const name = self.rule.arg_names[idx] orelse "_";
        const text = if (binding) |expr_id| blk: {
            break :blk try ViewTrace.formatExpr(
                self.allocator,
                self.theorem,
                self.env,
                expr_id,
            );
        } else null;
        defer if (text) |value| self.allocator.free(value);

        DebugTrace.traceInference(
            self.debug,
            "    {s}#{d} = {s}",
            .{ name, idx, text orelse "<null>" },
        );
    }
}

fn solutionPreferenceName(preference: SolutionPreference) []const u8 {
    return switch (preference) {
        .first => "first solution",
        .minimal_structural => "minimal structural residual",
    };
}

fn appendTruncatedText(
    out: *std.ArrayListUnmanaged(u8),
    allocator: std.mem.Allocator,
    text: []const u8,
    limit: usize,
) !void {
    if (text.len <= limit) {
        try out.appendSlice(allocator, text);
        return;
    }
    if (limit <= 1) {
        try out.appendSlice(allocator, text[0..limit]);
        return;
    }
    try out.appendSlice(allocator, text_util.truncateUtf8(text, limit - 1));
    try out.appendSlice(allocator, "...");
}
