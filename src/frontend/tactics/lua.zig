//! The Lua provider: the tactics a theory writes for itself, in scripts.
//!
//! A script defines tactics, `tactic("rw", function(goal, ...) .. end)`.
//! One reads its goal, builds terms and returns a proof, a tree of rule
//! applications, which the checker reads as if the user had written it. So
//! no script is trusted, and nothing here knows of any logic.
//!
//! Every call starts clean, from Lua as the scripts of its proof's theory
//! left it when they were loaded, so no call can depend on an earlier one, nor
//! a proof on the scripts of a theory that imports its own. (`Scripts` has
//! the state, and puts its memory back.) Only the keys of an index stay, so
//! its function is to read nothing a tactic changes. What a script does is
//! counted, in instructions and in bytes, and never timed, and what differs
//! between two runs of one program (addresses, the clock) is kept from it: a
//! compile finds the same proofs every time.
//!
//! What a script can call is in `lua/host.zig`.

const std = @import("std");
const tactic = @import("../tactic/api.zig");
const host_mod = @import("./lua/host.zig");
const Host = host_mod.Host;
const Prepared = host_mod.Prepared;
const Script = @import("../tactics.zig").Script;
const Problem = @import("../tactics.zig").Problem;
const tunables = @import("../tactic/tunables.zig");
const ReclaimingAllocator = @import("../reclaiming_allocator.zig").ReclaimingAllocator;

/// A theory's scripts, loaded, and the tactics they define.
pub const Scripts = struct {
    /// In the order they run, all in one environment, so that a later file
    /// can use what an earlier one defines. Those of a proof's theory and
    /// what that imports are the first ones (`Script.from`).
    files: []const Script,
    prepared: *Prepared,
    /// As markers: `rw?`.
    tactics: []const Defined = &.{},
    /// The annotations they read that nothing else does: `@simp`.
    annotations: []const []const u8 = &.{},

    const Defined = struct { marker: []const u8, from: usize };

    pub const Loaded = union(enum) {
        scripts: Scripts,
        broken: Problem,
    };

    /// Compile `files` and run them, for the names of their tactics, none of
    /// which `registry` may have already, and of their annotations. A script
    /// that uses the theory outside a tactic is broken. Allocated on `arena`.
    pub fn load(arena: std.mem.Allocator, files: []const Script, registry: *const tactic.Registry) !Loaded {
        const kept_files = try arena.alloc(Script, files.len);
        for (files, kept_files) |file, *kept| kept.* = .{
            .label = try arena.dupe(u8, file.label),
            .text = try arena.dupe(u8, file.text),
            .from = file.from,
        };
        const prepared = try arena.create(Prepared);
        // The run's garbage goes with it.
        var work_state: ReclaimingAllocator = .init(std.heap.page_allocator);
        defer work_state.deinit();
        var host: Host = .{ .work = work_state.allocator(), .taken = registry, .work_left = default_work * work_unit };
        const message = switch (try host.load(kept_files, arena, prepared)) {
            .done => {
                const annotations = try arena.alloc([]const u8, host.declared.items.len);
                for (host.declared.items, annotations) |name, *kept| kept.* = try arena.dupe(u8, name);
                const defined = try arena.alloc(Defined, host.defined.items.len);
                var script: usize = 0;
                for (host.defined.items, defined, 0..) |name, *each, index| {
                    while (index >= prepared.stages[script].defined) script += 1;
                    each.* = .{
                        .marker = try std.mem.concat(arena, u8, &.{ name, "?" }),
                        .from = files[script].from,
                    };
                }
                return .{ .scripts = .{
                    .files = kept_files,
                    .prepared = prepared,
                    .tactics = defined,
                    .annotations = annotations,
                } };
            },
            .broken => |place| return .{ .broken = .{
                .script = place.chunk orelse host.running,
                .line = place.line,
                .message = try arena.dupe(u8, try host.withCalls(place.message, kept_files)),
            } },
            .stopped => |stop| switch (stop) {
                .work => "it does too much work outside its tactics",
                .memory => "it takes too much memory outside its tactics",
                .tries => unreachable,
            },
            .failed, .miss => "fail is for tactics",
        };
        return .{ .broken = .{ .script = host.running, .line = null, .message = message } };
    }

    /// How many of the files the proof at `at` has.
    fn countAt(self: *const Scripts, at: usize) usize {
        for (self.files, 0..) |file, index| if (file.from > at) return index;
        return self.files.len;
    }

    /// What a call can start from that has the first `count` files: the
    /// state of the scripts, or, inside other calls, one that the innermost
    /// of them has for it. Those are in the same proof, and have the same
    /// files. Nothing is allocated on the theory's arena, which may have
    /// moved since `load`.
    fn idle(self: *const Scripts, count: usize) !*Prepared {
        var prepared = self.prepared;
        while (prepared.running) |outer| {
            prepared = prepared.inner orelse inner: {
                const inner = try outer.create(Prepared);
                var host: Host = .{ .work = outer, .work_left = default_work * work_unit };
                // They have been loaded before, and do the same each time.
                if (try host.load(self.files[0..count], outer, inner) != .done) return error.OutOfMemory;
                prepared.inner = inner;
                break :inner inner;
            };
        }
        return prepared;
    }
};

/// The provider of the tactics of `scripts`, which outlives it.
pub fn provider(scripts: *const Scripts) tactic.Provider {
    return .{ .name = "lua", .ctx = @constCast(scripts), .register = register };
}

const params = [_]tactic.ParamSpec{
    .{ .name = "work", .min = 1, .max = 1_000_000 },
    .{ .name = "budget", .min = 1, .max = 100_000 },
};
/// `work:` counts in this many Lua instructions.
const work_unit = 1_000_000;
const default_work = 100;
/// `budget:` counts in this many ticks, about a second's, as `auto?`'s does.
const budget_unit = 1_000_000_000;
/// Enough for a few searches that find nothing.
const default_budget = 10;

fn register(registry: *tactic.Registry, ctx: ?*anyopaque) tactic.RegisterError!void {
    const scripts: *const Scripts = @ptrCast(@alignCast(ctx.?));
    try registry.addState(&host_mod.RuleIndexes.state_spec);
    for (scripts.tactics) |defined| try registry.add(.{
        .marker = defined.marker,
        .from = defined.from,
        .summary = "a tactic of this theory",
        .doc = "A tactic this theory defines in Lua.",
        .params = &params,
        .takes_arguments = true,
        .scripted = true,
        .ctx = ctx,
        .run = run,
    });
    for (scripts.annotations) |name| try registry.addDirective(.{
        .name = name,
        .summary = "an annotation of this theory",
        .assertion = true,
        .handle = keepAsWritten,
    });
}

/// A script finds the annotation at its rule (`RuleDecl.annotations`).
fn keepAsWritten(_: ?*anyopaque, _: *const tactic.DirectiveSite) anyerror!void {}

fn run(ctx: ?*anyopaque, site: *tactic.Site) anyerror!tactic.Outcome {
    const scripts: *const Scripts = @ptrCast(@alignCast(ctx.?));
    var work: u64 = default_work;
    var budget: u64 = default_budget;
    for (site.params) |param| {
        if (!tunables.accepted(&params, param)) continue;
        if (std.mem.eql(u8, param.name, "work")) work = param.value else budget = param.value;
    }
    var host: Host = .{
        .work = site.work,
        .site = site,
        .work_left = work * work_unit,
        .tries_limit = budget * budget_unit,
    };
    const count = scripts.countAt(site.block.span.start);
    switch (try host.call(try scripts.idle(count), count)) {
        .done => {
            const fragments = try site.work.alloc(tactic.Fragment, 1);
            fragments[0] = .{ .by = host.result.?, .lines = host.lines.items };
            return .{ .fragments = fragments };
        },
        .miss => return .{ .detail = try withOutput(&host, null) },
        .failed => |why| return .{ .detail = try withOutput(&host, why) },
        .broken => |place| {
            const message = try host.withCalls(place.message, scripts.files);
            return .{ .broken = try withOutput(&host, if (place.chunk) |chunk|
                try std.fmt.allocPrint(site.work, "{s}:{d}: {s}", .{ scripts.files[chunk].label, place.line.?, message })
            else
                message) };
        },
        .stopped => |stop| return .{
            .miss = .budget_exhausted,
            .detail = try withOutput(&host, switch (stop) {
                .work => try std.fmt.allocPrint(
                    site.work,
                    "it may take {d} million steps; give it more with (work: {d})",
                    .{ work, @min(10 * work, params[0].max) },
                ),
                .tries => try std.fmt.allocPrint(
                    site.work,
                    "what it tries may take {d} seconds' work in all; give it more with (budget: {d})",
                    .{ budget, @min(10 * budget, params[1].max) },
                ),
                .memory => std.fmt.comptimePrint(
                    "it may hold {d} MB in its variables",
                    .{host_mod.max_memory / (1024 * 1024)},
                ),
            }),
            .end = .{ .stop = switch (stop) {
                .work => .work,
                .memory => .memory,
                .tries => .budget,
            } },
        },
    }
}

/// `reason`, and what the tactic printed on its way there.
fn withOutput(host: *const Host, reason: ?[]const u8) !?[]const u8 {
    const output = std.mem.trimEnd(u8, host.output(), "\n");
    if (output.len == 0) return reason;
    return try std.mem.concat(host.work, u8, &.{
        reason orelse "",
        if (reason == null) "" else "\n",
        "it printed:\n",
        output,
    });
}
