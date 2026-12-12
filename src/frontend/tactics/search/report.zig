//! What a missed `ref?`, `exact?` or `auto?` reports: its status, the hover
//! detail and the retry advice.

const std = @import("std");
const types = @import("../../tactic/types.zig");
const options = @import("./options.zig");
const params = @import("./params.zig");
const miss = @import("./miss.zig");
const text_util = @import("../../text_util.zig");

/// Derive the user-facing outcome of a completed search: found beats
/// everything; an empty result is a definitive miss unless a limit cut the
/// search short first (`miss.MissReport.truncated`).
pub fn searchStatus(
    items_len: usize,
    counters: *const types.SearchCounters,
) types.SearchStatus {
    if (items_len > 0) return .found;
    if (miss.MissReport.of(counters).truncated()) return .budget_exhausted;
    return .miss;
}

/// Elaborate a failed search into the user-facing detail string: which
/// limits cut it short, how far the search core got, how many
/// candidates were validated vs. accepted, and the per-call parameters to
/// raise together (`miss.retryFor`). Built on the caller's allocator (the
/// per-call work allocator; `copyOutSuggestions` deep-copies it out). Purely
/// observational: reads the same counters the search already fills, never
/// influences it.
pub fn buildStatusDetail(
    allocator: std.mem.Allocator,
    keyword: []const u8,
    mode: options.Mode,
    status: types.SearchStatus,
    counters: *const types.SearchCounters,
    gen: options.GenerateOptions,
) !?[]const u8 {
    if (status == .found) return null;
    return try text_util.allocRender(
        allocator,
        writeStatusDetail,
        .{ keyword, mode, status, counters, gen },
    );
}

fn writeStatusDetail(
    w: *std.Io.Writer,
    keyword: []const u8,
    mode: options.Mode,
    status: types.SearchStatus,
    counters: *const types.SearchCounters,
    gen: options.GenerateOptions,
) !void {
    const is_auto = mode == .auto;
    const validated = counters.full_try_candidate_calls;
    const accepted = counters.accepted_candidates;
    const report = miss.MissReport.of(counters);
    // Only `auto?` runs the search core past one step (an `exact?`, or a
    // goal the core abstains on, leaves it unrun).
    const core_ran = is_auto and report.core_ran;
    const retry: ?miss.Retry = if (is_auto) miss.retryFor(report, gen) else null;

    switch (status) {
        .found => unreachable,
        .miss => {
            if (core_ran) {
                if (report.exhausted) {
                    try w.print(
                        "no proof found. The search core ran out of " ++
                            "alternatives at every depth ({d} goals " ++
                            "expanded), so a proof, if one exists, needs a " ++
                            "rule the search cannot use backward here.",
                        .{counters.core_nodes},
                    );
                } else {
                    try w.print(
                        "no proof found within depth {d} ({d} goals " ++
                            "expanded), so a proof, if one exists, is deeper " ++
                            "or needs a rule the search cannot use backward " ++
                            "here.",
                        .{ gen.defaultDepth(), counters.core_nodes },
                    );
                }
                if (retry) |r| try writeRetryAdvice(w, keyword, r, false);
            } else if (counters.core_declined) |why| {
                try w.writeAll(switch (why) {
                    .hidden_variable => "nothing was searched: the goal " ++
                        "holds a bound variable that a definition hides, " ++
                        "which has a name only where this line unfolds the " ++
                        "definition. State the goal on a line of its own, " ++
                        "with a name for the variable, and search for it " ++
                        "there.",
                    .unread => "nothing was searched: the goal is outside " ++
                        "what the search reads.",
                    .no_goal => "nothing was searched: this slot's line " ++
                        "fixes no goal for it.",
                    .line => "nothing was searched: a reference fills a " ++
                        "premise of a rule, and a line's own proof applies " ++
                        "a rule.",
                });
            } else if (mode == .ref) {
                try w.print(
                    "none of the {d} references in reach states this goal.",
                    .{counters.ref_pool_size},
                );
            } else {
                // A search of one step: an `exact?`, or an `auto?` that
                // could do no more.
                if (counters.open_slot_alone) {
                    try w.writeAll(
                        "the rest of this slot's line leaves its goal " ++
                            "open, and the line could not be searched as a " ++
                            "whole, so only proofs of one step were tried: ",
                    );
                }
                try w.print(
                    "no rule application closes this goal in one step, " ++
                        "its premises proved by the {d} references in reach " ++
                        "or by rules with no premises.",
                    .{counters.ref_pool_size},
                );
                if (counters.open_slot_alone) {
                    try w.writeAll(
                        " State the goal on a line of its own to search " ++
                            "for it in full.",
                    );
                } else if (!is_auto) {
                    try w.writeAll(
                        " auto? can additionally synthesize sub-proofs.",
                    );
                }
            }
        },
        .budget_exhausted => {
            if (report.stop == .nesting or report.stop == .memory) {
                // No user-tunable parameter raises these bounds (safety
                // bounds, `GenerateOptions.guards`), so the actionable
                // advice is to shrink the search, not to grow a budget.
                try w.print(
                    "stopped by the {s} guard at depth {d}",
                    .{ @tagName(report.stop), counters.gen_last_depth },
                );
                if (gen.coreDepth()) |limit| try w.print(" of {d}", .{limit});
                if (report.stop == .nesting) try w.print(
                    ": one branch of the search nested too deep (more " ++
                        "than {d} goals, or more than the checker can " ++
                        "check)",
                    .{gen.guards.nesting},
                ) else try w.print(
                    ": the search held more than {d} MiB of open goals " ++
                        "and remembered proofs",
                    .{gen.guards.memory / (1024 * 1024)},
                );
                try w.writeAll(
                    " and the search was abandoned. A proof may still " ++
                        "exist — try a smaller goal or prove an " ++
                        "intermediate lemma first.",
                );
                if (retry) |r| try writeRetryAdvice(w, keyword, r, false);
            } else {
                // Every limit that was hit, not just the first: they bind
                // together, and naming one sends the author from limit to
                // limit.
                try w.writeAll("the search was cut short: ");
                var first = true;
                if (report.stop == .budget) {
                    first = false;
                    const seconds = std.math.divCeil(
                        u64,
                        gen.global_budget orelse 0,
                        params.ticks_per_budget_unit,
                    ) catch unreachable;
                    // The call ends where the budget runs out, so the depth
                    // the core was searching is the one that tripped it.
                    if (core_ran) {
                        try w.print(
                            "the per-call work budget (~{d}s of work) ran out " ++
                                "at depth {d}",
                            .{ seconds, counters.gen_last_depth },
                        );
                        if (gen.coreDepth()) |limit| try w.print(" of {d}", .{limit});
                    } else {
                        try w.print(
                            "the per-call work budget (~{d}s of work) ran out " ++
                                "before every candidate was tried",
                            .{seconds},
                        );
                    }
                }
                if (report.forward) {
                    if (!first) try w.writeAll("; ");
                    first = false;
                    try w.writeAll(
                        "forward saturation stopped before reaching a " ++
                            "fixpoint, so the derived-fact pool is incomplete",
                    );
                }
                if (core_ran) {
                    try w.print(". {d} goals expanded.", .{counters.core_nodes});
                } else {
                    try w.print(
                        ". {d} applications validated ({d} accepted).",
                        .{ validated, accepted },
                    );
                }
                if (core_ran and gen.max_depth != null and
                    report.searchedBelowDepthLimit(gen.defaultDepth()))
                {
                    try w.print(
                        " Every depth below {d} was searched, so the " ++
                            "proof may also be deeper.",
                        .{gen.defaultDepth()},
                    );
                }
                if (retry) |r| {
                    try writeRetryAdvice(w, keyword, r, true);
                } else {
                    try w.writeAll(" A proof may still exist.");
                }
            }
        },
    }

    // No limit reaches a branch that needed a variable and found every pool
    // name in use, so name the pool. Some branch of a deep search can use up
    // any pool, so this says what happened, not that it caused the miss.
    if (counters.vars_pool_exhausted) |*pool| {
        try w.print(
            " Some branches ran out of `{s}` variables: all {d} names of its " ++
                "`@vars` pool were in use there. If the proof needs more " ++
                "distinct variables, declare more names.",
            .{ pool.sort_name.slice(), pool.pool_size },
        );
    }
}

/// " Try 'auto? (depth: 8, budget: 6)'." — on a cut-short miss, with
/// the reason to raise the limits together and what to try if that fails.
/// A retry that lifts the limit on unchosen cuts says what it lifts.
fn writeRetryAdvice(
    w: anytype,
    keyword: []const u8,
    retry: miss.Retry,
    cut_short: bool,
) !void {
    if (retry.cuts == 1) {
        try w.print(
            " The search kept its limit on goals that hold an unchosen " ++
                "cut, which it lifts only once it runs out of proofs to " ++
                "try under it: try '{s} ({f})', which searches without " ++
                "it.",
            .{ keyword, retry },
        );
        return;
    }
    if (retry.cuts == 0) {
        try w.print(
            " The search ran without its limit on goals that hold an " ++
                "unchosen cut: try '{s} ({f})', which searches under it " ++
                "again with the larger limits. If that fails too, try " ++
                "proving an intermediate lemma first.",
            .{ keyword, retry },
        );
        return;
    }
    if (cut_short) {
        try w.writeAll(
            " These limits share one work budget, so raise them together:",
        );
    }
    try w.print(" {s} '{s} (", .{ if (cut_short) "try" else "Try", keyword });
    try w.print("{f})'.", .{retry});
    if (cut_short) {
        try w.writeAll(
            " A larger search finds only some of the proofs a smaller " ++
                "one misses; if it fails too, try proving an intermediate " ++
                "lemma first.",
        );
    }
}
