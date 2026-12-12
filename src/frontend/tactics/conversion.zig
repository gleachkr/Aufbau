//! The conversion provider: `conversion?`, on the e-graph engine
//! (`conversion/driver.zig`), and the `@conversion` and `@compute`
//! directives that enroll its equations.

const std = @import("std");
const tactic = @import("../tactic/api.zig");
const types = @import("../tactic/types.zig");
const ExprId = @import("../expr.zig").ExprId;
const ConversionSearch = @import("./conversion/driver.zig");
const report = @import("./conversion/report.zig");
const Site = tactic.Site;

pub const rules = @import("./conversion/rules.zig");
pub const params = @import("./conversion/params.zig");

pub const provider: tactic.Provider = .{
    .name = "conversion",
    .register = register,
};

fn register(registry: *tactic.Registry, _: ?*anyopaque) tactic.RegisterError!void {
    try registry.addState(&rules.ConversionRules.state_spec);
    try registry.addDirective(rules.conversion_directive);
    try registry.addDirective(rules.compute_directive);
    try registry.add(.{
        .marker = "conversion?",
        .summary = "search: rewrite to a reference",
        .doc =
        \\Rewrite the goal, by a chain of enrolled `@conversion` rules applied
        \\anywhere and in either direction, to a hypothesis or an earlier line.
        \\
        \\On success it expands into ordinary rewrite, congruence, and transport
        \\lines — one per step.
        ,
        .params = &params.specs,
        .run = run,
    });
}

fn run(_: ?*anyopaque, site: *Site) anyerror!tactic.Outcome {
    const work = site.work;
    // A slot whose goal still has unknowns, like every inline slot, has no
    // conversion.
    if (site.inline_expectation) |expected| {
        if (expected.has_placeholder) return .{};
    }
    // Top-level lines only: the chain found is one that ends in the line's
    // own statement.
    if (site.path.len != 0) return .{};
    var conv_options = ConversionSearch.Options{};
    params.apply(
        &conv_options,
        site.params,
    );
    const goal_expr: ?ExprId = switch (site.line_goal) {
        .concrete => |expr| expr,
        else => null,
    };
    var conv_result = ConversionSearch.Result{};
    if (goal_expr) |expr| {
        var trial: tactic.Trial = try .init(site);
        conv_result = try ConversionSearch.run(
            work,
            site.context,
            site.theorem,
            expr,
            site.block.lines,
            site.line,
            &trial,
            conv_options,
        );
    }
    var outcome: tactic.Outcome = .{
        .miss = switch (conv_result.stats.outcome) {
            // A saturated miss is a forced negative ONLY without
            // `@compute` rules (the directed fold reduces each redex
            // once in one order, so its fixpoint certifies nothing)
            // and with an exact alpha pass (the pairing filter is
            // approximate only when it actually resolved a comparison
            // conservatively — `alpha_filter_skips` counts those in
            // the final pass; merely enrolling an alpha rule does not
            // weaken a miss).
            .saturated => if (conv_result.compute_rule_count != 0 or
                conv_result.stats.alpha_filter_skips != 0)
                types.SearchStatus.budget_exhausted
            else
                types.SearchStatus.miss,
            .iteration_capped,
            .node_capped,
            .budget_fixpoint,
            => .budget_exhausted,
        },
        .end = switch (conv_result.stats.outcome) {
            // A forced negative, as above; otherwise saturation ended with
            // no limit reached, but its fixpoint certifies nothing.
            .saturated => .{ .exhaustive = conv_result.compute_rule_count == 0 and
                conv_result.stats.alpha_filter_skips == 0 },
            .iteration_capped => .{ .stop = .iters },
            .node_capped => .{ .stop = .nodes },
            // A round's match budget, which no parameter raises.
            .budget_fixpoint => .{ .stop = .budget },
        },
    };
    if (conv_result.fragment) |fragment| {
        const fragments = try work.alloc(tactic.Fragment, 1);
        fragments[0] = fragment;
        // A null `via` is the equation-goal path: the chain joins the
        // goal's own sides, no reference is cited.
        fragments[0].title = if (conv_result.via) |via|
            try std.fmt.allocPrint(work, "conversion from {s}", .{via})
        else
            "conversion joining the goal's sides";
        outcome.fragments = fragments;
        // The chain was found, so its search has nothing to report should
        // it not check.
        outcome.miss = .miss;
        outcome.end = .{};
    } else if (site.options.status_detail) {
        outcome.detail = try report.buildConversionDetail(
            work,
            conv_result,
            conv_options,
            goal_expr != null,
        );
    }
    return outcome;
}
