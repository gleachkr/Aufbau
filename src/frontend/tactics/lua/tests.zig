//! The Lua provider's tests. Whole tactics are in `tests/lua_tactics/`; the
//! rest is about one thing a script can do, or do wrong, each.

const std = @import("std");
const tactic = @import("../../tactic/api.zig");
const tactics = @import("../../tactics.zig");
const lua = @import("../lua.zig");
const Compiler = @import("../../compiler.zig").Compiler;
const Diag = @import("../../diag.zig");
const verifyPair = @import("../../../lib.zig").verifyPair;

const Allocator = std.mem.Allocator;

/// The compiler for a theory with the script `script`, which has loaded.
/// Allocated on `arena`.
fn compilerFor(arena: Allocator, mm0: []const u8, auf: []const u8, script: []const u8) !Compiler {
    const scripts = try arena.create(lua.Scripts);
    scripts.* = (try lua.Scripts.load(arena, &.{.{ .name = "t.lua", .text = script }})).scripts;
    const registry = try arena.create(tactic.Registry);
    registry.* = try .initBuiltin(arena);
    try lua.provider(scripts).register(registry, scripts);
    var compiler = Compiler.initWithProof(arena, mm0, auf);
    compiler.tactics = registry;
    return compiler;
}

const mm0_src =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\sort nat;
    \\term im (a b: wff): wff; infixr im: $->$ prec 25;
    \\term an (a b: wff): wff; infixl an: $/\$ prec 30;
    \\term P (x: nat): wff;
    \\term all {x: nat} (p: wff x): wff;
    \\def np (a: wff) {.x: nat}: wff = $ all x (P x -> a) $;
    \\axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
    \\axiom an_i (a b: wff): $ a $ > $ b $ > $ a /\ b $;
    \\axiom an_l (a b: wff): $ a /\ b $ > $ a $;
    \\theorem t (a b: wff) (h: $ a $) (i: $ a -> b $): $ (a /\ a) /\ a $;
;

/// The tactic `t`, with `body`, as the proof of the last line. Its line is
/// `l2: $ (a /\ a) /\ a $ by <call>`, after `l1: $ a /\ a $`.
fn run(arena: Allocator, body: []const u8, call: []const u8) !?Diag.Diagnostic {
    const script = try std.fmt.allocPrint(arena, "tactic(\"t\", function(goal, ...)\n{s}\nend)", .{body});
    const auf = try std.fmt.allocPrint(
        arena,
        "t\n---\nl1: $ a /\\ a $ by an_i [#h, #h]\nl2: $ (a /\\ a) /\\ a $ by {s}\n",
        .{call},
    );
    var compiler = try compilerFor(arena, mm0_src, auf, script);
    _ = compiler.compileMmb(arena) catch return compiler.getDiagnostic().?;
    return null;
}

fn expectProof(body: []const u8, call: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = try run(arena.allocator(), body, call) orelse return;
    std.debug.print("{s}\n", .{@errorName(diag.err)});
    if (diag.detail == .tactic_failure) std.debug.print("{?s}\n", .{diag.detail.tactic_failure.reason});
    return error.TestUnexpectedResult;
}

/// The tactic `t` with `body` ends with `err`, for `reason`.
fn expectFailure(body: []const u8, call: []const u8, err: anyerror, reason: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try run(arena.allocator(), body, call)) orelse return error.TestExpectedError;
    try std.testing.expectEqual(err, diag.err);
    try std.testing.expectEqualStrings(reason, diag.detail.tactic_failure.reason orelse "");
}

fn expectBroken(body: []const u8, reason: []const u8) !void {
    try expectFailure(body, "t!", error.TacticBroken, reason);
}

test "the tactics of tests/lua_tactics" {
    try tactics.require("lua");
    var arena_state = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    inline for (.{ "nat", "prop" }) |stem| {
        const mm0 = try read(arena, stem ++ ".mm0");
        var compiler = try compilerFor(arena, mm0, try read(arena, stem ++ ".auf"), try read(arena, stem ++ ".lua"));
        const mmb = compiler.compileMmb(arena) catch |err| {
            const diag = compiler.getDiagnostic().?;
            std.debug.print("{s}: {?s} {?s}\n", .{ stem, diag.theorem_name, diag.line_label });
            if (diag.detail == .tactic_failure) std.debug.print("{?s}\n", .{diag.detail.tactic_failure.reason});
            return err;
        };
        try verifyPair(arena, mm0, mmb);
    }
}

fn read(arena: Allocator, name: []const u8) ![]const u8 {
    const path = try std.mem.concat(arena, u8, &.{ "tests/lua_tactics/", name });
    return try std.Io.Dir.cwd().readFileAlloc(std.testing.io, path, arena, .limited(1 << 20));
}

test "a script reads its goal and what the call cites and binds" {
    try tactics.require("lua");
    try expectProof(
        \\assert(goal.head == "an" and goal.kind == "app" and goal.sort == "wff" and #goal == 2)
        \\assert(tostring(goal) == "a /\\ a /\\ a" and goal[3] == nil and goal[0] == nil)
        \\local pair, a, unknown = ...
        \\assert(select("#", ...) == 3 and #cited == 3)
        \\assert(pair == goal[1] and a == goal[2] and a.kind == "var" and a.head == nil and #a == 0)
        \\assert(unknown == false)
        \\assert(given "x" == parse "a -> a" and given "y" == nil)
        \\return rule.an_i { cited[1], cited[3] }
    , "t! (x := $ a -> a $) [l1, #h, an_l [l1]]");
}

test "a script builds terms, matches rules and unfolds definitions" {
    try tactics.require("lua");
    try expectProof(
        \\local a = goal[2]
        \\assert(term.an(term.an(a, a), a) == goal and term.nothing == nil and rule.nothing == nil)
        \\local m = match("an_i", goal)
        \\assert(m[1] == goal[1] and m[2] == a and m.a == goal[1] and m.b == a)
        \\assert(match("mp", goal)[1] == false and match("mp", goal, 1, a) == nil)
        \\assert(match("mp", nil, 1, parse "a -> b")[2] == a and match("an_l", goal[1])[1] == false)
        \\local body, x = unfold(term.np(a))
        \\assert(body.head == "all" and body[1] == x and x.kind == "hole" and x.sort == "nat")
        \\assert(unfold(term.np(a), x) == body and unfold(goal) == nil)
        \\m[1], m[2] = cited[1], cited[2]
        \\return rule.an_i(m)
    , "t! [l1, #1]");
}

test "a line of a script's proof is one the script's later steps can cite" {
    try tactics.require("lua");
    try expectProof(
        \\local pair = have(goal[1], rule.an_i { cited[1], cited[1] })
        \\local a = have(goal[2], rule.an_l { pair })
        \\return rule.an_i { have(goal[1], rule.an_i { a, a }), a }
    , "t! [#h]");
}

test "calls on one line, and in the lines of a call's proof, keep their lines apart" {
    try tactics.require("lua");
    try expectProof(
        \\local p = cited[1]
        \\if goal.head ~= "an" then return rule.an_l { have(parse "a /\\ a", rule.an_i { p, p }) } end
        \\return rule.an_i { have(goal[1], call.t { p }), have(goal[2], call.t { p }) }
    , "an_i [t! [#h], t! [#h]]");
}

test "a script calls other tactics with parameters" {
    try tactics.require("lua");
    try tactics.require("search");
    try expectProof("return rule.an_i { call.auto { depth = 3 }, call.exact {} }", "t!");
}

test "the reason a tactic gives for a miss is reported" {
    try tactics.require("lua");
    try expectFailure("fail(\"no \" .. tostring(goal))", "t!", error.TacticFailed, "no a /\\ a /\\ a");
    try expectFailure("return nil", "t!", error.TacticFailed, "");
    try expectFailure("return given \"x\"", "t! (x := $ a -> $)", error.TacticFailed, "cannot read x: expected token in math string");
}

test "an error in a script is reported with its place" {
    try tactics.require("lua");
    try expectBroken("return goal.hed", "t.lua:2: a term has no field hed");
    try expectBroken("\nlocal x\nreturn x.y", "t.lua:4: attempt to index a nil value (local 'x')");
    try expectBroken("return term.an(goal)", "t.lua:2: arguments of an: 1 given, 2 needed");
    try expectBroken("return term.P(goal)", "t.lua:2: argument 1 of P is of sort wff, not nat: a /\\ a /\\ a");
    try expectBroken("return rule.an_i {}", "t.lua:2: premises of an_i: 0 given, 2 needed");
    try expectBroken("return rule.an_i { nil, rule.an_l }", "t.lua:2: premise 1 of an_i is no proof");
    try expectBroken("return rule.an_l(have(goal, rule.mp))", "t.lua:2: a function is no proof");
    try expectBroken("return call.auto(call.auto())", "t.lua:2: auto! got one proof; write auto! { p }");
    try expectBroken("return rule.an_l { call.t {}, c = goal }", "t.lua:2: an_l has no variable c");
    try expectBroken("return rule.an_l { call.t {}, a = 1 }", "t.lua:2: a is a number, not a term");
    try expectBroken("return goal", "a userdata is no proof");
    try expectBroken("return { [0] = 7 }", "this is no proof");
    try expectBroken("return { [0] = -1 }", "this is no proof");
    try expectBroken("return { [0] = goal }", "this is no proof");
    try expectBroken("return setmetatable({}, { __index = function() return rule end })", "a table is no proof");
    try expectBroken("return match(\"no\", goal)", "t.lua:2: there is no rule no here");
    try expectBroken("return parse \"a ->\"", "t.lua:2: cannot read $ a -> $: expected token in math string");
    try expectBroken("for k in pairs { [{}] = 1 } do end", "t.lua:2: the pairs of a table with a table as a key have no fixed order");
    try expectBroken("local f f = function() return 1 + f() end f()", "t.lua:2: stack overflow");
    try expectBroken("local p = call.t {} p[1] = p return p", "the proof nests more than 1024 steps; give some a line of their own with have");
}

test "scripts cannot read files, compile code, catch errors or see addresses" {
    try tactics.require("lua");
    try expectFailure(
        \\for _, name in ipairs { "io", "os", "debug", "load", "loadfile", "dofile", "require", "pcall", "xpcall",
        \\  "coroutine", "print", "warn", "collectgarbage", "string", "math", "package" } do
        \\  if _G[name] then fail(name) end
        \\end
        \\for _, x in ipairs { goal, term, rule, call } do assert(getmetatable(x) == false) end
        \\fail(tostring {} .. " " .. tostring(fail) .. " " .. tostring(1 / 3))
    , "t!", error.TacticFailed, "table function 0.33333333333333");
}

test "a call ends at its limit of work or of memory" {
    try tactics.require("lua");
    const Case = struct { body: []const u8, stop: []const u8 };
    for ([_]Case{
        .{ .body = "while true do end", .stop = "work" },
        .{ .body = "while true do parse \"a\" end", .stop = "work" },
        // As a tree this proof has 2^60 leaves.
        .{ .body = "local p = cited[1] for i = 1, 60 do p = rule.an_i { p, p } end return p", .stop = "work" },
        .{ .body = "local t = {} for i = 1, 1e9 do t[i] = { i } end", .stop = "memory" },
        .{ .body = "local s = \"x\" while true do s = s .. s end", .stop = "memory" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const diag = (try run(arena.allocator(), case.body, "t! (work: 20) [#h]")).?;
        try std.testing.expectEqual(error.TacticFailed, diag.err);
        try std.testing.expectEqualStrings(case.stop, diag.detail.tactic_failure.stop.?);
    }
}

test "a tactic that calls itself for ever is stopped" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try run(arena.allocator(), "return rule.an_l { call.t {}, a = goal, b = goal[2] }", "t!")).?;
    try std.testing.expectEqual(error.TacticNesting, diag.err);
}

test "the checker's error for a wrong proof is reported at the call" {
    try tactics.require("lua");
    // On its line, and on a line of the proof's own.
    for ([_][]const u8{
        "return rule.an_l { cited[1] }",
        "return rule.an_i { have(goal[1], rule.an_l { cited[1] }), cited[1] }",
    }) |body| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const diag = (try run(arena.allocator(), body, "t! [#h]")).?;
        try std.testing.expectEqualStrings("an_l", diag.rule_name.?);
        try std.testing.expectEqual(error.ExpectedTermApp, diag.err);
    }
}

test "an argument that cites nothing is reported where it stands" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try run(arena.allocator(), "return nil", "t! [l1, l7]")).?;
    try std.testing.expectEqual(error.UnknownLabel, diag.err);
    try std.testing.expectEqual(2, diag.span.?.end - diag.span.?.start);
}

test "scripts that do not load" {
    try tactics.require("lua");
    const Case = struct { files: []const lua.File, why: []const u8 };
    for ([_]Case{
        .{ .files = &.{.{ .name = "a.lua", .text = "\nx = = 1" }}, .why = "a.lua:2: unexpected symbol near '='" },
        .{ .files = &.{.{ .name = "a.lua", .text = "x.y = 1" }}, .why = "a.lua:1: attempt to index a nil value (global 'x')" },
        .{ .files = &.{.{ .name = "a.lua", .text = "local t = term.add()" }}, .why = "a.lua:1: the theory can be used only inside a tactic" },
        .{ .files = &.{.{ .name = "a.lua", .text = "tactic(\"a b\", print)" }}, .why = "a.lua:1: a b cannot name a tactic" },
        .{ .files = &.{.{ .name = "a.lua", .text = "while true do end" }}, .why = "the script does too much work outside its tactics" },
        .{ .files = &.{
            .{ .name = "a.lua", .text = "tactic(\"t\", fail)" },
            .{ .name = "b.lua", .text = "tactic(\"t\", fail)" },
        }, .why = "b.lua:1: the tactic t is defined twice" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const loaded = try lua.Scripts.load(arena.allocator(), case.files);
        try std.testing.expectEqualStrings(case.why, loaded.broken);
    }
}

test "a later file uses what an earlier one defines" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const loaded = try lua.Scripts.load(arena.allocator(), &.{
        .{ .name = "a.lua", .text = "function helper() end" },
        .{ .name = "b.lua", .text = "helper() tactic(\"u\", fail) tactic(\"v\", fail)" },
    });
    try std.testing.expectEqual(2, loaded.scripts.tactics.len);
    try std.testing.expectEqualStrings("v?", loaded.scripts.tactics[1]);
}
