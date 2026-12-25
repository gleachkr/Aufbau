//! Fuzz target: the tactics of a theory's own scripts, with the scripts
//! edited.
//!
//! A proof case with a Lua script gets edits to that script (see
//! mutate.zig). It may not load, or its tactics may fail, never end or
//! return wrong proofs; the host must not panic, leak, hang or run away
//! with memory. The `compile` oracles hold with the tactics it still
//! defines, and compiling twice gives the same binary: what a script does
//! depends on nothing but the theory.
const std = @import("std");
const mm0 = @import("mm0");
const harness = @import("harness.zig");
const mutateScript = @import("mutate.zig").mutateScript;
const checkPair = @import("compile.zig").checkPair;

const Tactics = mm0.CompilerSupport.Tactics;

fn runScript(seeds: []const harness.Seed, input: harness.Input) !void {
    const gpa = input.gpa;
    const smith = input.smith;
    const seed = seeds[smith.index(seeds.len)];

    const scripts = try gpa.dupe(Tactics.Script, seed.scripts);
    defer gpa.free(scripts);
    const other = seeds[smith.index(seeds.len)].scripts[0].text;
    const script = &scripts[smith.index(scripts.len)];
    const text = try mutateScript(gpa, smith, script.text, other);
    defer gpa.free(text);
    script.text = text;
    input.dump("case.mm0", seed.mm0);
    input.dump("case.auf", seed.auf);
    input.dump("case.lua", text);

    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    const loaded = try Tactics.ofTheory(arena.allocator(), scripts);
    if (loaded.problem) |problem| {
        // What an editor shows.
        const span = problem.lineSpan(scripts[problem.script].text);
        if (span.start > span.end or span.end > scripts[problem.script].text.len)
            fail(seed.stem, "the place of an error is outside its script", .{});
    }
    if (!try checkPair(gpa, seed.stem, seed.mm0, seed.auf, &loaded.registry)) return;
    if (!smith.boolWeighted(3, 1)) return;

    var binaries: [2][]const u8 = undefined;
    for (&binaries) |*binary| {
        var compiler = mm0.Compiler.initWithProof(arena.allocator(), seed.mm0, seed.auf);
        compiler.tactics = &loaded.registry;
        binary.* = compiler.compileMmb(arena.allocator()) catch |err| {
            if (err == error.OutOfMemory) return err;
            fail(seed.stem, "the proof compiled, and then fails with {t}", .{err});
        };
    }
    if (!std.mem.eql(u8, binaries[0], binaries[1]))
        fail(seed.stem, "two compiles give different binaries", .{});
}

fn fail(name: []const u8, comptime format: []const u8, args: anytype) noreturn {
    std.debug.print("{s}: " ++ format ++ "\n", .{name} ++ args);
    @panic("script oracle failed");
}

/// The seeds with a script, but for those that call `auto!`: it is the
/// scripts that are to take the time.
var scripted: std.ArrayList(harness.Seed) = .empty;

// Each call may do 100 million steps of Lua, and a case has some ten.
test "fuzz tactic scripts" {
    try Tactics.require("lua");
    if (scripted.items.len == 0) for (try harness.seeds()) |seed| {
        if (seed.scripts.len == 0 or std.mem.indexOf(u8, seed.scripts[0].text, "auto") != null) continue;
        try scripted.append(std.heap.page_allocator, seed);
    };
    const seeds: []const harness.Seed = scripted.items;
    try harness.run("scripts", .{ .time_limit_s = 120 }, seeds, runScript);
}
