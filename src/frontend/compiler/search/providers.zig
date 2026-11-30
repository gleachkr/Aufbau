//! The providers compiled into this build, in the order their tactics are
//! offered.

const tactic = @import("./tactic.zig");
const source = @import("./source.zig");
const tunables = @import("./tunables.zig");
const types = @import("./types.zig");
const auto_rules = @import("./auto_rules.zig");
const conversion_rules = @import("./conversion/rules.zig");

pub const all = [_]tactic.Provider{ search(null), conversion };

/// `exact?` and `auto?`, on the search core, and the `@auto` directive
/// that says how they may use a rule. `config` is the host's
/// settings for it, which must outlive the registry; null takes the
/// defaults.
pub fn search(config: ?*types.CoreConfig) tactic.Provider {
    return .{ .name = "search", .ctx = config, .register = registerSearch };
}

/// `conversion?`, on the e-graph engine, and the `@conversion` and
/// `@compute` directives that enroll its equations.
pub const conversion: tactic.Provider = .{
    .name = "conversion",
    .register = registerConversion,
};

fn registerSearch(registry: *tactic.Registry, ctx: ?*anyopaque) tactic.RegisterError!void {
    try registry.addState(&auto_rules.AutoRules.state_spec);
    try registry.addDirective(auto_rules.directive);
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
        .ctx = ctx,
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
        .ctx = ctx,
        .run = runExact,
    });
}

fn registerConversion(registry: *tactic.Registry, _: ?*anyopaque) tactic.RegisterError!void {
    try registry.addState(&conversion_rules.ConversionRules.state_spec);
    try registry.addDirective(conversion_rules.conversion_directive);
    try registry.addDirective(conversion_rules.compute_directive);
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

const default_config: types.CoreConfig = .{};

fn coreConfig(ctx: ?*anyopaque) *const types.CoreConfig {
    const config: *types.CoreConfig = @ptrCast(@alignCast(ctx orelse return &default_config));
    return config;
}

fn runAuto(ctx: ?*anyopaque, site: *tactic.Site) anyerror!source.SourceSuggestions {
    return source.runCoreSearch(site, .auto, coreConfig(ctx));
}

fn runExact(ctx: ?*anyopaque, site: *tactic.Site) anyerror!source.SourceSuggestions {
    return source.runCoreSearch(site, .exact, coreConfig(ctx));
}

fn runConversion(_: ?*anyopaque, site: *tactic.Site) anyerror!source.SourceSuggestions {
    return source.runConversion(site);
}
