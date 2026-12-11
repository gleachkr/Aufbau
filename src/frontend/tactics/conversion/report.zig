//! What a missed `conversion?` reports.

const std = @import("std");
const params = @import("./params.zig");
const ConversionSearch = @import("./driver.zig");
const text_util = @import("../../text_util.zig");

/// Failure report for a `conversion?` search. A saturated egraph with no
/// convertible pool formula is a forced negative (no chain of the enrolled
/// rules exists, period); a capped run gets the concrete next parameter.
pub fn buildConversionDetail(
    allocator: std.mem.Allocator,
    result: ConversionSearch.Result,
    conv_options: ConversionSearch.Options,
    goal_concrete: bool,
) !?[]const u8 {
    return try text_util.allocRender(
        allocator,
        writeConversionDetail,
        .{ result, conv_options, goal_concrete },
    );
}

fn writeConversionDetail(
    w: *std.Io.Writer,
    result: ConversionSearch.Result,
    conv_options: ConversionSearch.Options,
    goal_concrete: bool,
) !void {
    if (!goal_concrete) {
        try w.writeAll(
            "this line has a hole that the rest of the proof does not " ++
                "fix, and conversion? proves one statement. Write the " ++
                "hole's value out (for a relation in a frame, its context).",
        );
    } else if (result.rule_count == 0 and
        result.pool_equations == 0 and
        result.ac_heads == 0)
    {
        try w.writeAll(
            "nothing to rewrite with: no @conversion or @compute rule " ++
                "this goal can use is enrolled, and no hypothesis or " ++
                "earlier line it can use states an equation. Annotate " ++
                "theorems concluding rel(lhs, rhs) with '@conversion " ++
                "ltr|rtl|both', or state the equation the step needs on " ++
                "an earlier line (for a relation in a frame, at the " ++
                "goal's context).",
        );
    } else if (result.convertible_unlowered) {
        if (result.lower_capped) {
            try w.writeAll(
                "a conversion proving this goal was found, but the " ++
                    "extracted proof chain outgrew the lowering's emission " ++
                    "cap — the conversion is proven, its re-treeing proof " ++
                    "is too large to write out.",
            );
        } else if (result.missing_congr_name) |name| {
            try w.print(
                "a conversion proving this goal was found, but its proof " ++
                    "chain rewrites under '{s}', which has no @congr rule — " ++
                    "the rewrite cannot be lifted through that operator " ++
                    "into a proof line. Annotate a congruence theorem for " ++
                    "'{s}' with @congr to let the chain lower.",
                .{ name, name },
            );
        } else if (result.scoped_fact) |scoped| {
            if (scoped.by_rule) try w.print(
                "a conversion proving this goal was found, but its proof " ++
                    "chain proves a premise of '{s}' using {s}, which " ++
                    "rests on an assumption about a variable '{s}' binds. " ++
                    "The rule holds only where the context says nothing " ++
                    "about that variable, so the fact cannot be used.",
                .{ scoped.head, scoped.fact, scoped.head },
            ) else try w.print(
                "a conversion proving this goal was found, but its proof " ++
                    "chain rewrites under '{s}' using {s}, which rests on " ++
                    "an assumption about the variable '{s}' binds there. " ++
                    "Beneath the binder that assumption says nothing about " ++
                    "the bound variable, so the fact cannot be used.",
                .{ scoped.head, scoped.fact, scoped.head },
            );
        } else if (result.blocked_congr) |blocked| {
            const head = blocked.head orelse {
                try w.print(
                    "a conversion proving this goal was found, but its " ++
                        "proof chain uses '{s}' where '{s}' may not " ++
                        "depend on '{s}', and here the context mentions " ++
                        "that variable. A @conversion weaken rule lets " ++
                        "the step be proved in a smaller context.",
                    .{ blocked.rule, blocked.arg, blocked.bound },
                );
                return;
            };
            try w.print(
                "a conversion proving this goal was found, but its proof " ++
                    "chain rewrites under '{s}' where the @congr rule " ++
                    "'{s}' cannot lift it: '{s}' may not depend on '{s}', " ++
                    "and here that argument mentions it. Unless '{s}' " ++
                    "depends on the variable's name there, letting '{s}' " ++
                    "depend on '{s}' in '{s}' is sound and lets the chain " ++
                    "lower.",
                .{
                    head,          blocked.rule, blocked.arg,
                    blocked.bound, head,         blocked.arg,
                    blocked.bound, blocked.rule,
                },
            );
        } else if (result.chain_unwritten) {
            try w.writeAll(
                "a conversion proving this goal was found and a proof " ++
                    "chain extracted from it, but the chain could not be " ++
                    "written out as proof lines. This is a limit of " ++
                    "conversion?, not of the theory.",
            );
        } else {
            try w.writeAll(
                "a conversion proving this goal was found, but a proof " ++
                    "chain could not be extracted from it (missing @congr " ++
                    "coverage or a missing @relation transport are the usual " ++
                    "causes).",
            );
        }
    } else switch (result.stats.outcome) {
        .saturated => {
            try w.print(
                "the egraph saturated ({d} e-classes, {d} e-nodes, {d} " ++
                    "iterations, {d} rule orientations, {d} local equations): " ++
                    "no chain of the enrolled rules and local equations " ++
                    "connects this goal to any of the {d} pool references.",
                .{
                    result.classes,
                    result.nodes,
                    result.stats.iterations,
                    result.rule_count,
                    result.pool_equations,
                    result.pool_size,
                },
            );
            if (result.equation_goal) {
                try w.writeAll(
                    " The goal is itself a relation statement, so its two " ++
                        "sides were seeded directly; they never joined " ++
                        "either.",
                );
            }
            if (result.compute_rule_count != 0) {
                try w.print(
                    " {d} @compute orientations folded by the directed " ++
                        "scheduler, which reduces each redex once in " ++
                        "declaration order — alternative reduction " ++
                        "orders were never explored, so this is NOT a " ++
                        "forced negative.",
                    .{result.compute_rule_count},
                );
            }
            if (result.stats.alpha_filter_skips != 0) {
                try w.print(
                    " The alpha pairing scheduler resolved {d} candidate " ++
                        "comparison(s) approximately (cyclic classes, " ++
                        "greedy bag alignment, or truncated instance " ++
                        "enumeration) — some renaming opportunities may " ++
                        "have been skipped, so this is NOT a forced " ++
                        "negative.",
                    .{result.stats.alpha_filter_skips},
                );
            }
            if (result.stats.ac_match_capped != 0) {
                try w.writeAll(
                    " Some rule matches hit their enumeration budget, " ++
                        "so this is NOT a forced negative: assignments " ++
                        "were left untried.",
                );
            }
            if (result.stats.ac_cyclic_dropped != 0) {
                try w.writeAll(
                    " Some self-containing classes (idempotence/" ++
                        "absorption unions) were kept atomic during AC " ++
                        "canonicalization, so this is NOT a forced " ++
                        "negative: a few congruence merges were forfeited.",
                );
            }
        },
        .iteration_capped => try w.print(
            "the egraph hit its iteration cap ({d}) before saturating " ++
                "({d} e-nodes so far). A conversion may still exist — try " ++
                "'conversion? (iters: {d})'.",
            .{
                conv_options.max_iterations,
                result.nodes,
                @min(
                    conv_options.max_iterations * 2,
                    params.max_iters_value,
                ),
            },
        ),
        .node_capped => try w.print(
            "the egraph hit its e-node cap ({d}) after {d} iterations. " ++
                "A conversion may still exist — try 'conversion? " ++
                "(nodes: {d})'.",
            .{
                conv_options.max_nodes,
                result.stats.iterations,
                @min(conv_options.max_nodes * 2, params.max_nodes_value),
            },
        ),
        .budget_fixpoint => try w.print(
            "the egraph stopped after {d} iterations at a budget-limited " ++
                "fixpoint ({d} e-nodes): rule matching kept hitting its " ++
                "enumeration budget while no further iteration could make " ++
                "progress, so raising 'iters:' will not help. A conversion " ++
                "may still exist beyond the enumeration budget — this is " ++
                "NOT a forced negative. Dense clusters of interacting " ++
                "equations in the hypothesis pool are the usual cause.",
            .{
                result.stats.iterations,
                result.nodes,
            },
        ),
    }
    if (goal_concrete and result.stats.dep_deferred != 0) {
        try w.writeAll(
            " Some rule matches were refused because no instantiation " ++
                "could satisfy the rule's variable-dependency " ++
                "constraints; if a rewrite you expected did not fire, " ++
                "check the binders' declared dependencies.",
        );
    }
    if (goal_concrete and result.stats.premise_deferred != 0) {
        try w.writeAll(
            " Some conditional-rule matches stayed deferred: their " ++
                "hypotheses never became provable from the pool (an " ++
                "equational premise needs its sides to convert; any other " ++
                "premise needs a hypothesis or earlier line in its " ++
                "e-class, which takes @congr coverage on the premise's " ++
                "head), so those rewrites were never licensed.",
        );
    }
    if (goal_concrete and result.partial_ac_heads != 0) {
        try w.print(
            " {d} operator(s) hold an assoc/comm certificate without the " ++
                "partner law or @congr coverage; their certificates enroll " ++
                "as ordinary both-way rewrites instead of absorbing.",
            .{result.partial_ac_heads},
        );
    }
}
