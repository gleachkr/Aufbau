//! The providers compiled into this build, in the order their tactics are
//! offered.

const tactic = @import("./tactic.zig");
const source = @import("./source.zig");
const tunables = @import("./tunables.zig");

pub const all = [_]tactic.Provider{
    .{ .name = "search", .register = registerSearch },
    .{ .name = "conversion", .register = registerConversion },
};

fn registerSearch(registry: *tactic.Registry) tactic.RegisterError!void {
    try registry.add(.{
        .marker = "auto?",
        .summary = "search: multi-step proof",
        .doc =
        \\Search for a proof of this goal, synthesizing intermediate steps.
        \\
        \\The most capable and the most expensive of the placeholders. Bounded
        \\by a work budget, so it gives up rather than running forever.
        ,
        .params = &tunables.auto_specs,
        .run = runAuto,
    });
    try registry.add(.{
        .marker = "exact?",
        .summary = "search: one step from what is in reach",
        .doc =
        \\Close the goal with a single rule whose hypotheses are all discharged
        \\by the hypotheses (`#1`, `#2`, …) and earlier lines already in scope.
        \\
        \\Fast, and its answer is unambiguous. It invents no intermediate steps.
        ,
        .run = runExact,
    });
}

fn registerConversion(registry: *tactic.Registry) tactic.RegisterError!void {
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
        .params = &tunables.conversion_specs,
        .run = runConversion,
    });
}

fn runAuto(_: ?*anyopaque, site: *tactic.Site) anyerror!source.SourceSuggestions {
    return source.runCoreSearch(site, .auto);
}

fn runExact(_: ?*anyopaque, site: *tactic.Site) anyerror!source.SourceSuggestions {
    return source.runCoreSearch(site, .exact);
}

fn runConversion(_: ?*anyopaque, site: *tactic.Site) anyerror!source.SourceSuggestions {
    return source.runConversion(site);
}
