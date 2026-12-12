//! How a failed search ended, read once from its counters. The status, the
//! failure report and the retry code action (`source.zig`) and the bench's
//! miss causes all read this one classification, so they cannot disagree.
//!
//! The retry rule is measured, not guessed. Over the depth corpus, a miss
//! that a limit cut short almost always hit several limits at once, and
//! raising one of them alone either exposed the next or spent the shared work
//! budget before the search reached the proof. Re-running each of 282 misses
//! with `retryFor`'s retry found 26 of the missed proofs, against 10 for the
//! one-limit advice it replaced. The bench's `--retry-misses` re-measures it.
//!
//! So is the order of the retries. A search that the budget or the nesting
//! guard stops has rarely lifted its limits on a passed cut, which it does
//! only once it runs out of alternatives under them. Of 182 such misses
//! (2026-12), the same search without those limits found 25, most in a
//! fraction of the budget, and the larger budget under the limits found
//! 30, only 3 of them among the 25. So the retries alternate: first
//! without the limits, then with them and the larger budget, then without
//! them at that budget. The three found 57 of the 182.

const std = @import("std");
const types = @import("../../tactic/types.zig");
const params = @import("./params.zig");
const options = @import("./options.zig");
const ParamValue = @import("../../tactic/api.zig").ParamValue;

/// What ended the whole call early, if anything.
pub const Stop = enum { none, budget, nesting, memory };

pub const MissReport = struct {
    stop: Stop,
    /// Forward saturation stopped at its bounds before a fixpoint.
    forward: bool,
    /// The search core ran (an `exact?`, or an `auto?` the core abstained
    /// on, leaves it false).
    core_ran: bool,
    /// The core ran out of alternatives at every depth
    /// (`types.CoreEnd.exhausted`): no limit hid a proof from it.
    exhausted: bool,
    /// The core searched every depth up to its limit
    /// (`types.CoreEnd.depth_limit`).
    depth_limit: bool = false,
    /// The deepest depth the core searched in full.
    core_depth_done: usize,
    /// The core searched without the limits on a passed cut
    /// (`SearchCounters.core_relaxed`).
    relaxed: bool = false,

    pub fn of(counters: *const types.SearchCounters) MissReport {
        const core_end = counters.core_end;
        return .{
            .stop = if (core_end == .nesting)
                .nesting
            else if (core_end == .memory)
                .memory
            else if (counters.work_budget_exhausted)
                .budget
            else
                .none,
            .forward = counters.forward_saturation_exhausted,
            .core_ran = counters.core_ran,
            .exhausted = core_end == .exhausted,
            .depth_limit = core_end == .depth_limit,
            // The core deepens one depth at a time, so every depth before
            // the one it stopped at was searched in full, and at its limit
            // that one too.
            .core_depth_done = if (core_end == .depth_limit)
                counters.gen_last_depth
            else
                counters.gen_last_depth -| 1,
            .relaxed = counters.core_relaxed,
        };
    }

    /// A limit cut the search short, so an empty result is inconclusive.
    pub fn truncated(self: MissReport) bool {
        return self.stop != .none or self.forward;
    }

    /// How the search ended, for a program to read. A `ref?` tries the
    /// references in reach and an `exact?` proofs of one step, so each
    /// covered its space when no limit stopped it; an `auto?` did only when the core ran out of alternatives at
    /// every depth, not when it searched one step alone (`core_declined`,
    /// `open_slot_alone`).
    pub fn end(self: MissReport, is_auto: bool) types.SearchEnd {
        const stop: ?types.SearchEnd.Stop = switch (self.stop) {
            .budget => .budget,
            .nesting => .nesting,
            .memory => .memory,
            .none => if (self.forward)
                .forward
            else if (self.depth_limit)
                .depth
            else
                null,
        };
        return .{
            .exhaustive = stop == null and (!is_auto or self.exhausted),
            .stop = stop,
        };
    }

    /// The search core searched every depth below `max_depth` in full, so
    /// the proof may be deeper than the limit.
    pub fn searchedBelowDepthLimit(self: MissReport, max_depth: usize) bool {
        return self.core_depth_done + 1 >= max_depth;
    }
};

/// The `auto?` parameters for one retry; null leaves a parameter as it is.
pub const Retry = struct {
    depth: ?u64 = null,
    budget: ?u64 = null,
    /// 1 searches without the limits on a passed cut from the start, 0
    /// with them (`GenerateOptions.relaxed`).
    cuts: ?u64 = null,

    /// The parameters the retry sets, as a marker carries them.
    pub fn params(self: Retry, allocator: std.mem.Allocator) ![]const ParamValue {
        var out: std.ArrayListUnmanaged(ParamValue) = .empty;
        inline for (comptime std.meta.fieldNames(Retry)) |field_name| {
            if (@field(self, field_name)) |value| {
                try out.append(allocator, .{ .name = field_name, .value = value });
            }
        }
        return out.items;
    }

    /// Format (`{f}`) the retry as `name: value` pairs joined by ", ".
    pub fn format(self: Retry, w: *std.Io.Writer) std.Io.Writer.Error!void {
        var first = true;
        inline for (comptime std.meta.fieldNames(Retry)) |field_name| {
            if (@field(self, field_name)) |value| {
                if (!first) try w.writeAll(", ");
                first = false;
                try w.print(field_name ++ ": {d}", .{value});
            }
        }
    }
};

/// The parameters an `auto?` retry should set after a miss, or null when
/// no parameter can help: the search core never ran or exhausted its
/// space, a guard stopped a search that had lifted its limits on a passed
/// cut, or every limit that was hit is already at its maximum.
///
/// A search the budget or the nesting guard stopped before it lifted those
/// limits is first searched again without them, at the same budget: the
/// proofs they hide are mostly short. A search that started without them
/// and missed goes back to them with the limits below raised.
///
/// Depth grows by 2 after a miss nothing cut short, and after one that
/// searched every depth below a limit the call set in full; with none, the
/// search core goes deeper by itself. The budget doubles when the budget ran
/// out or the depth grows, since a deeper search spends more of it.
pub fn retryFor(report: MissReport, gen: options.GenerateOptions) ?Retry {
    if (!report.core_ran or report.exhausted) return null;
    // A search asked to start without the limits has them off even when it
    // stopped in the proofs of one step, before the core lifts them.
    const limited = !report.relaxed and !gen.relaxed;
    if (limited and (report.stop == .budget or report.stop == .nesting)) return .{ .cuts = 1 };
    if (report.stop == .nesting or report.stop == .memory) return null;
    var retry = Retry{};
    const depth = gen.defaultDepth();
    if (!report.truncated() or (gen.max_depth != null and report.searchedBelowDepthLimit(depth))) {
        retry.depth = raised(depth + 2, depth, params.max_depth_value);
    }
    if (retry.depth != null or report.stop == .budget) {
        // No budget (`budget: 0`) stays uncapped.
        if (gen.global_budget) |limit| {
            const units = std.math.divCeil(u64, limit, params.ticks_per_budget_unit) catch unreachable;
            retry.budget = raised(units * 2, units, params.max_budget_value);
        }
    }
    if (std.meta.eql(retry, Retry{})) return null;
    if (gen.relaxed) retry.cuts = 0;
    return retry;
}

/// `proposed` clamped to `max`, or null when that does not raise `current`.
fn raised(proposed: u64, current: u64, max: u64) ?u64 {
    const value = @min(proposed, max);
    return if (value > current) value else null;
}
