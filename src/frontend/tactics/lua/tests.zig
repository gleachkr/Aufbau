//! The Lua provider's tests, each about one thing a script can do, or do
//! wrong. Whole tactics are in the proof cases `pass_lua_*`.

const std = @import("std");
const tactics = @import("../../tactics.zig");
const Compiler = @import("../../compiler.zig").Compiler;
const Diag = @import("../../diag.zig");
const suggestionsAtSourceOffset = @import("../../tactic/source.zig").suggestionsAtSourceOffset;
const SourceSuggestions = @import("../../tactic/types.zig").SourceSuggestions;
const kept_calls = @import("../../compiler/kept_calls.zig");

const Allocator = std.mem.Allocator;

/// The compiler for a theory with the script `script`, which has loaded.
/// Allocated on `arena`.
fn compilerFor(arena: Allocator, mm0: []const u8, auf: []const u8, script: []const u8) !Compiler {
    const loaded = try tactics.ofTheory(arena, &.{.{ .label = "t.lua", .text = script }});
    try std.testing.expect(loaded.problem == null);
    var compiler = Compiler.initWithProof(arena, mm0, auf);
    compiler.tactics = &loaded.registry;
    return compiler;
}

const mm0_src =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\--| @vars u v
    \\sort nat;
    \\term im (a b: wff): wff; infixr im: $->$ prec 25;
    \\term an (a b: wff): wff; infixl an: $/\$ prec 30;
    \\term P (x: nat): wff;
    \\term zero: nat;
    \\term all {x: nat} (p: wff x): wff;
    \\def np (a: wff) {.x: nat}: wff = $ all x (P x -> a) $;
    \\axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
    \\axiom an_i (a b: wff): $ a $ > $ b $ > $ a /\ b $;
    \\axiom an_l (a b: wff): $ a /\ b $ > $ a $;
    \\axiom all_c {x: nat} (a: wff): $ a $ > $ all x a $;
    \\axiom all_e {x: nat} (a: wff): $ all x a $ > $ a $;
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

test "a script reads its goal and what the call cites and binds" {
    try tactics.require("lua");
    try expectProof(
        \\assert(goal.head == "an" and goal.kind == "app" and goal.sort == "wff" and #goal == 2)
        \\assert(tostring(goal) == "a /\\ a /\\ a" and goal[3] == nil and goal[0] == nil)
        \\local pair, a, unknown = ...
        \\assert(select("#", ...) == 3 and #cited == 3)
        \\assert(pair == goal[1] and a == goal[2] and a.kind == "var" and a.head == nil and #a == 0)
        \\assert(unknown == "an_l")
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

/// The proof of the last line of `run`'s theorem, or of `body`'s, by the
/// tactics of `script`.
fn expectScript(script: []const u8, body: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const auf = try std.mem.concat(arena.allocator(), u8, &.{ "t\n---\n", body });
    var compiler = try compilerFor(arena.allocator(), mm0_src, auf, script);
    _ = compiler.compileMmb(arena.allocator()) catch |err| {
        const diag = compiler.getDiagnostic() orelse return err;
        std.debug.print("{s}\n", .{@errorName(diag.err)});
        if (diag.detail == .tactic_failure) std.debug.print("{?s}\n", .{diag.detail.tactic_failure.reason});
        return err;
    };
}

test "indexes find the facts and the rules with a key, the latest first" {
    try tactics.require("lua");
    try expectScript(
        \\local by_term = fact_index(function(s) return s end)
        \\local by_head = fact_index(function(s) return s.head or false end)
        \\local rules = rule_index(function(name, concl, ...)
        \\  assert(concl.kind ~= "var" and tostring(concl) ~= "")
        \\  if select("#", ...) == 2 then return concl.head or 2 end
        \\end)
        \\local function count(find, key)
        \\  local n = 0
        \\  for _ in find(key) do n = n + 1 end
        \\  return n
        \\end
        \\tactic("t", function(goal)
        \\  assert(count(rules, "im") == 0)
        \\  assert(rules("an")() == "an_i" and count(rules, "an") == 1 and rules(2)() == "mp")
        \\  for s, p in by_term(goal) do
        \\    assert(s == goal)
        \\    if count(by_head, "an") > 0 then return rule.an_l { rule.an_i { p, p } } end
        \\  end
        \\  local a, b = goal[1], goal[2]
        \\  return rule.an_i { by_term(a)() and call.t {}, call.t {} }
        \\end)
        \\tactic("last", function(goal)
        \\  local seen = {}
        \\  for s, p in by_head("an") do seen[#seen + 1] = s end
        \\  assert(#seen == 2 and seen[1] == goal and seen[2] == goal[1])
        \\  assert(count(by_head, "im") == 1)
        \\  local s, p = by_head("an")()
        \\  return rule.an_l { rule.an_i { p, p } }
        \\end)
    ,
        \\l1: $ a /\ a $ by an_i [#h, #h]
        \\l2: $ (a /\ a) /\ a $ by an_i [l1, #h]
        \\l3: $ (a /\ a) /\ a $ by last!
        \\l4: $ (a /\ a) /\ a $ by t!
        \\
    );
}

test "an index has the lines a tactic states while its calls run, and no longer" {
    try tactics.require("lua");
    try expectScript(
        \\local facts = fact_index(function(s) return s end)
        \\tactic("fact", function(goal)
        \\  local s, p = facts(goal)()
        \\  if s then return rule.an_l { rule.an_i { p, p } } end
        \\end)
        \\tactic("t", function(goal)
        \\  assert(facts(goal[1])() == nil)
        \\  have(goal[1], rule.an_i { cited[1], cited[1] })
        \\  return rule.an_i { call.fact {}, cited[1] }
        \\end)
    ,
        \\l1: $ (a /\ a) /\ a $ by t! [#h]
        \\l2: $ (a /\ a) /\ a $ by t! [#h]
        \\
    );
}

test "what an index refuses" {
    try tactics.require("lua");
    const cases = [_][2][]const u8{
        .{ "local x = fact_index(function(s) return s.hed end)", "t.lua:1: a term has no field hed\n    in the function at t.lua:1, called at t.lua:2" },
        .{ "local x = fact_index(function(s) return {} end)", "t.lua:2: a table is no key of an index" },
        .{ "local x = fact_index(function(s) return term.an(s, s) end)", "t.lua:1: the function of an index can only read what it is given\n    in the function at t.lua:1, called at t.lua:2" },
        .{ "local x = fact_index(function(s) while true do end end)", "t.lua:1: the function of an index does too much work\n    in the function at t.lua:1, called at t.lua:2" },
        .{ "local x = rule_index(function(n, s) return s end)", "t.lua:2: the key of a rule is a string or an integer, not a term" },
        .{ "local x = fact_index(function(s) local t = (\"x\"):rep(9) end)", "t.lua:1: attempt to call a nil value (method 'rep')\n    in the function at t.lua:1, called at t.lua:2" },
        .{ "local x = fact_index(function(s) local t = tostring(s) while true do t = t .. t end end)", "t.lua:2: the function of an index does too much work" },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const script = try std.fmt.allocPrint(arena.allocator(), "{s}\ntactic(\"t\", function() x = x(1) end)", .{case[0]});
        var compiler = try compilerFor(arena.allocator(), mm0_src, "t\n---\nl1: $ (a /\\ a) /\\ a $ by t!\n", script);
        try std.testing.expectError(error.TacticBroken, compiler.compileMmb(arena.allocator()));
        try std.testing.expectEqualStrings(case[1], compiler.getDiagnostic().?.detail.tactic_failure.reason.?);
    }
    try expectBroken("return fact_index(function() end)", "t.lua:2: an index is made outside the tactics");
}

test "what a script may not build, and what it may leave open" {
    try tactics.require("lua");
    try expectBroken("return term.all(term.zero(), goal)", "t.lua:2: argument 1 of all is to be a bound variable: zero");
    // A variable whose value has a hole is left to the checker.
    try expectProof("return rule.an_i { cited[1], cited[2], a = term.an(hole \"wff\", goal[2]) }", "t! [l1, #h]");
}

test "the key of a fact is a part of it" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var compiler = try compilerFor(arena.allocator(), mm0_src, "t\n---\nl1: $ (a /\\ a) /\\ a $ by t!\n",
        \\local wanted
        \\local facts = fact_index(function(s) return wanted end)
        \\tactic("t", function(goal) wanted = goal; facts(goal) end)
    );
    try std.testing.expectError(error.TacticBroken, compiler.compileMmb(arena.allocator()));
    try std.testing.expectEqualStrings(
        "t.lua:3: a term that is the key of a fact is to be a part of it",
        compiler.getDiagnostic().?.detail.tactic_failure.reason.?,
    );
}

test "a call's goal has the values earlier lines gave the unknowns in it" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var compiler = try compilerFor(arena.allocator(),
        \\delimiter $ ( ) $;
        \\--| @unknown ?
        \\provable sort wff;
        \\term an (a b: wff): wff; infixl an: $/\$ prec 30;
        \\axiom an_i (a b: wff): $ a $ > $ b $ > $ a /\ b $;
        \\axiom an_l (a b: wff): $ a /\ b $ > $ a $;
        \\theorem t (a: wff) (h: $ a $): $ a $;
    ,
        \\t
        \\---
        \\l1: $ ?x /\ a $ by an_i [#h, #h]
        \\l2: $ ?x /\ ?x $ by an_i [t! [#h], #h]
        \\l3: $ a $ by an_l [l2]
        \\
    ,
        \\tactic("t", function(goal, a)
        \\  assert(goal == a, tostring(goal))
        \\  return cited[1]
        \\end)
    );
    _ = compiler.compileMmb(arena.allocator()) catch {
        std.debug.print("{s}\n", .{compiler.getDiagnostic().?.detail.tactic_failure.reason orelse ""});
        return error.TestUnexpectedResult;
    };
}

test "every call starts from what the scripts left, one inside another too" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // `t` calls itself three deep. Each call has its own `count` and `seen`,
    // which it fills far enough to need more memory than the scripts did.
    var compiler = try compilerFor(arena.allocator(),
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\axiom same (a: wff): $ a $ > $ a $;
        \\theorem x (a: wff) (h: $ a $): $ a $;
    , "x\n---\nl1: $ a $ by t! [#h]\nl2: $ a $ by t! [l1]\n",
        \\local count, seen = 0, { start = "kept" }
        \\tactic("t", function(goal)
        \\  local depth = (given "a" and 1 or 0) + (given "b" and 1 or 0)
        \\  assert(count == 0 and #seen == 0 and seen.start == "kept")
        \\  count, seen.start = 1 + depth, nil
        \\  for i = 1, 20000 do seen[i] = "item " .. i + depth end
        \\  if depth < 2 then
        \\    assert(try(goal, call.t { cited[1], a = goal, b = depth == 1 and goal or nil }))
        \\  end
        \\  assert(count == 1 + depth and #seen == 20000 and seen[20000] == "item " .. 20000 + depth)
        \\  return rule.same { cited[1] }
        \\end)
    );
    _ = compiler.compileMmb(arena.allocator()) catch {
        std.debug.print("{s}\n", .{compiler.getDiagnostic().?.detail.tactic_failure.reason orelse ""});
        return error.TestUnexpectedResult;
    };
}

test "a rule's term is of no use outside its index's function" {
    try tactics.require("lua");
    for ([_][2][]const u8{
        .{ "local head = kept.head", "t.lua:2: a term of a rule can be used only by the index's function that is given it" },
        .{ "local both = term.an(kept, kept)", "t.lua:2: a term of a rule can be used only by the index's function that is given it" },
        .{ "local size = #kept", "t.lua:2: a term of a rule can be used only by the index's function that is given it" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const script = try std.fmt.allocPrint(arena.allocator(),
            \\local x = rule_index(function(n, s) kept = s end) tactic("t", function(goal) x(1)
            \\{s} end)
        , .{case[0]});
        var compiler = try compilerFor(arena.allocator(), mm0_src, "t\n---\nl1: $ (a /\\ a) /\\ a $ by t!\n", script);
        try std.testing.expectError(error.TacticBroken, compiler.compileMmb(arena.allocator()));
        try std.testing.expectEqualStrings(case[1], compiler.getDiagnostic().?.detail.tactic_failure.reason.?);
    }
}

test "outside the tactics a script does the same in every call" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // The index `named` is the second in every call, `late` declared or not.
    const script =
        \\local late, none = rule.late, term.none
        \\if late then rule_index(function() return "all" end) end
        \\local named = rule_index(function(name) return name end)
        \\tactic("t", function(goal)
        \\  assert(named("all")() == nil and named("early")() == "early")
        \\  return rule.late and late { rule.late { cited[1] } } or rule.early { cited[1] }
        \\end)
        \\tactic("u", function() return late {} end)
        \\tactic("v", function() return none() end)
    ;
    const mm0 =
        \\delimiter $ ( ) $;
        \\provable sort wff;
        \\axiom early (a: wff): $ a $ > $ a $;
        \\theorem x (a: wff): $ a $ > $ a $;
        \\axiom late (a: wff): $ a $ > $ a $;
        \\theorem y (a: wff): $ a $ > $ a $;
    ;
    var compiler = try compilerFor(arena.allocator(), mm0, "x\n---\nl1: $ a $ by t! [#1]\n\ny\n---\nl1: $ a $ by t! [#1]\n", script);
    _ = try compiler.compileMmb(arena.allocator());
    for ([_][2][]const u8{
        .{ "x\n---\nl1: $ a $ by u!\n\ny\n---\nl1: $ a $ by t! [#1]\n", "t.lua:8: there is no rule late here" },
        .{ "x\n---\nl1: $ a $ by v!\n\ny\n---\nl1: $ a $ by t! [#1]\n", "t.lua:9: there is no term none here" },
    }) |case| {
        var broken = try compilerFor(arena.allocator(), mm0, case[0], script);
        try std.testing.expectError(error.TacticBroken, broken.compileMmb(arena.allocator()));
        try std.testing.expectEqualStrings(case[1], broken.getDiagnostic().?.detail.tactic_failure.reason.?);
    }
}

test "the analysis of a failed compile takes what the compile's calls came to" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const script =
        \\tactic("t", function(goal)
        \\  local a = have(goal[1], rule.an_i { cited[1], cited[1] })
        \\  return rule.an_i { have(goal, rule.an_i { a, cited[1] }), cited[1] }
        \\end)
        \\tactic("u", function(goal) return rule.an_i { call.v { cited[1] }, call.v { cited[1] } } end)
        \\tactic("v", function(goal)
        \\  if goal.head ~= "an" then return cited[1] end
        \\  return rule.an_l { have(term.an(goal, goal), rule.an_i { call.u { cited[1] }, call.u { cited[1] } }) }
        \\end)
        \\tactic("no", function(goal) fail "never" end)
    ;
    // Four calls of the first line and one of the second come to something
    // before the third fails; the fourth is the analysis's own.
    const auf =
        \\t
        \\---
        \\l1: $ (a /\ a) /\ a $ by an_i [v! [#h], v! [#h]]
        \\l2: $ a /\ b $ by no!
        \\l3: $ b /\ a $ by no!
        \\
    ;
    var found = kept_calls.FoundCalls.init(std.testing.allocator);
    defer found.deinit();
    var compile = try compilerFor(arena.allocator(), mm0_src, auf, script);
    compile.found_calls = &found;
    try std.testing.expectError(error.TacticFailed, compile.compileMmb(arena.allocator()));
    const calls = found.calls.items.len;
    try std.testing.expect(calls > 3);
    var analysis = compile.failureAnalysis();
    try std.testing.expect(analysis.analyzeCompileFailure(&compile));
    try std.testing.expectEqual(calls + 1, found.calls.items.len);
    const diags = analysis.primaryDiagnostics();
    try std.testing.expectEqualStrings("l2", diags[0].line_label.?);
    try std.testing.expectEqualStrings("never", diags[0].detail.tactic_failure.reason.?);
    try std.testing.expectEqualStrings("l3", diags[1].line_label.?);
}

test "a call after another on its line sees the proof of the first" {
    try tactics.require("lua");
    try tactics.require("search");
    const script =
        \\tactic("ln", function(g) return rule.an_l { have(term.an(g, g), rule.an_i { cited[1], cited[1] }) } end)
        \\tactic("au", function(g) return call.auto {} end)
        \\tactic("it", function(g) assert(g.head == "an" and g[1].head == "an") return cited[1] end)
    ;
    for ([_][]const u8{
        "an_i [ln! [l1], exact!]",
        "an_i [au!, exact!]",
        "an_i [au!, ln! [#h]]",
        "an_i [exact!, ln! [#h]]",
        "an_i [ln! [l1], an_l [exact!]]",
        // Two rules down, all that is known of the goal is `(a /\ _) /\ _`.
        "an_i [l1, an_l [an_l [it! [l2]]]]",
    }) |by| {
        const body = try std.fmt.allocPrint(
            std.testing.allocator,
            "l1: $ a /\\ a $ by an_i [#h, #h]\nl2: $ (a /\\ a) /\\ b $ by an_i [l1, mp [#i, #h]]\nl3: $ (a /\\ a) /\\ a $ by {s}\n",
            .{by},
        );
        defer std.testing.allocator.free(body);
        expectScript(script, body) catch |err| {
            std.debug.print("{s}\n", .{by});
            return err;
        };
    }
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
    try expectBroken("return term.all(goal, goal)", "t.lua:2: argument 1 of all is of sort wff, not nat: a /\\ a /\\ a");
    try expectBroken("return call.no {}", "t.lua:2: attempt to call a nil value (field 'no')");
    try expectBroken("return hole \"no\"", "t.lua:2: there is no sort no here");
    try expectBroken("return depends(goal, goal)", "t.lua:2: this is no bound variable: a /\\ a /\\ a");
    try expectBroken("return statement(\"mp\", { c = goal })", "t.lua:2: mp has no variable c");
    try expectBroken("return have(goal, have(goal[1], rule.mp { rule.mp, rule.mp }))", "t.lua:2: premise 1 of mp is no proof");
    try expectBroken("return try(goal, goal)", "t.lua:2: a term is no proof");
    try expectBroken("return (\"%x\"):format(1)", "t.lua:2: format knows %s, %d and %%, nothing else");
    try expectBroken("return (\"%d\"):format \"x\"", "t.lua:2: format got a string for a %d");
    try expectBroken("return (\"%s\"):format()", "t.lua:2: format has no value for its %s number 1");
    try expectBroken("return rule.an_l { call.t {}, a = 1 }", "t.lua:2: a is a number, not a term");
    try expectBroken("return goal", "t returned a term, not a proof");
    try expectBroken("return { [0] = 7 }", "this is no proof");
    try expectBroken("return { [0] = -1 }", "this is no proof");
    try expectBroken("return { [0] = goal }", "this is no proof");
    try expectBroken("return setmetatable({}, { __index = function() return rule end })", "t returned a table, not a proof");
    try expectBroken("return match(\"no\", goal)", "t.lua:2: there is no rule no here");
    try expectBroken("return parse \"a ->\"", "t.lua:2: cannot read $ a -> $: expected token in math string");
    try expectBroken("for k in pairs { [{}] = 1 } do end", "t.lua:2: the pairs of a table with a table as a key have no fixed order");
    try expectBroken("for k in pairs { 1, [{}] = 1 } do break end", "t.lua:2: the pairs of a table with a table as a key have no fixed order");
    try expectBroken("setmetatable({}, { __gc = fail })", "t.lua:2: a metatable cannot have __gc here");
    try expectBroken("setmetatable({}, { __mode = \"k\" })", "t.lua:2: a metatable cannot have __mode here");
    try expectBroken("setmetatable({}, 1)", "t.lua:2: bad argument #2 to 'setmetatable' (nil or table expected, got number)");
    try expectBroken("table.concat { {} }", "t.lua:2: invalid value (table) at index 1 in table for 'concat'");
    try expectBroken("table.insert(1, 1)", "t.lua:2: bad argument #1 to 'insert' (table expected, got number)");
    try expectBroken("table.insert(setmetatable({}, { __len = function() return 1e9 end }), 1, 1)", "t.lua:2: table.insert takes no table with a __len");
    try expectBroken("local f f = function() return 1 + f() end f()", "t.lua:2: stack overflow\n    in f, called at t.lua:2 (10 times)\n    ..");
    // Raised outside the script's own functions, or with no level.
    try expectBroken("return tostring(setmetatable({}, { __tostring = fail }))", "t.lua:2: the reason is a table, not a string");
    try expectBroken("table.sort { goal, goal[1] }", "t.lua:2: attempt to compare two term values");
    try expectBroken("return goal + 1", "t.lua:2: attempt to perform arithmetic on a term value (local 'goal')");
    try expectBroken("error(\"why\", 0)", "t.lua:2: why");
    try expectBroken("error {}", "t.lua:2: an error that is a table, not a message");
    try expectBroken("local p = call.t {} p[1] = p return p", "the proof nests more than 200 steps; give some a line of their own with have");
}

test "an error in a script is reported with the calls that led to it" {
    try tactics.require("lua");
    // The last ones, when there are many.
    const both = "\n    in even, called at t.lua:5\n    in odd, called at t.lua:3";
    try expectBroken(
        \\local even, odd
        \\function even(n) return 1 + odd(n) end
        \\function odd(n)
        \\  return 1 + even(n)
        \\end
        \\even(1)
    ,
        "t.lua:3: stack overflow" ++ both ++ both ++ both ++ both ++ both ++ "\n    ..",
    );
    try expectBroken(
        \\local M = {}
        \\function M.field(f) f() end
        \\function M:method() M.field(function() error "why" end) end
        \\local function tail() return M:method() end
        \\tail()
    ,
        \\t.lua:4: why
        \\    in f, called at t.lua:3
        \\    in field, called at t.lua:4
        \\    in the function at t.lua:4, reached from t.lua:6
    );
    // Through a function that is not the script's, or a metamethod.
    try expectBroken(
        \\table.sort({ 2, 1 }, function(a, b) return a.x < b.x end)
    ,
        \\t.lua:2: attempt to index a number value (local 'a')
        \\    in the function at t.lua:2, called at t.lua:2
    );
    try expectBroken(
        \\local t = setmetatable({}, { __index = function(t, k)
        \\  error(k)
        \\end })
        \\local x = t.key
    ,
        \\t.lua:3: key
        \\    in the function at t.lua:2, called at t.lua:5
    );
}

test "scripts cannot read files, compile code, catch errors or see addresses" {
    try tactics.require("lua");
    try expectFailure(
        \\for _, name in ipairs { "io", "os", "debug", "load", "loadfile", "dofile", "require", "pcall", "xpcall",
        \\  "coroutine", "warn", "collectgarbage", "math", "package" } do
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
        .{ .body = "local s = \"\" while true do s = s .. \"x\" end", .stop = "work" },
        .{ .body = "local t = {} while true do table.insert(t, 1, 1) end", .stop = "work" },
        .{ .body = "table.move({}, 1, 1 << 62, 2)", .stop = "work" },
        .{ .body = "while true do table.unpack({}, 1, 1e5) end", .stop = "work" },
        // Its length is 2^62.
        .{ .body = "local t = {} for i = 62, 0, -1 do t[1 << i] = i end table.sort(t)", .stop = "work" },
        .{ .body = "local s = \"x\" for i = 1, 20 do s = s .. s end while true do local f = call[s] end", .stop = "work" },
        .{ .body = "local s = \"x\" for i = 1, 20 do s = s .. s end while true do try(goal, { [0] = s }) end", .stop = "work" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const diag = (try run(arena.allocator(), case.body, "t! (work: 20) [#h]")).?;
        try std.testing.expectEqual(error.TacticFailed, diag.err);
        try std.testing.expectEqualStrings(case.stop, diag.detail.tactic_failure.stop.?);
        try std.testing.expectEqualStrings(if (std.mem.eql(u8, case.stop, "work"))
            "it may take 20 million steps; give it more with (work: 200)"
        else
            "it may hold 128 MB in its variables", diag.detail.tactic_failure.reason.?);
    }
}

test "a tactic that calls itself for ever is stopped" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try run(arena.allocator(), "return rule.an_l { call.t {}, a = goal, b = goal[2] }", "t!")).?;
    try std.testing.expectEqual(error.TacticNesting, diag.err);
}

test "the checker's error for a wrong proof is reported at the call, with what the tactic wrote" {
    try tactics.require("lua");
    // On its line, and on a line of the proof's own.
    for ([_][2][]const u8{
        .{ "return rule.an_l { cited[1] }", "with the proof the tactic found: by an_l [#h]" },
        .{
            "return rule.an_i { have(goal[1], rule.an_l { cited[1] }), cited[1] }",
            "in the proof the tactic found: l2_1!1: $ a /\\ a $ by an_l [#h]",
        },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const diag = (try run(arena.allocator(), case[0], "t! [#h]")).?;
        try std.testing.expectEqualStrings("an_l", diag.rule_name.?);
        try std.testing.expectEqual(error.ExpectedTermApp, diag.err);
        try expectLastNote(arena.allocator(), case[1], diag);
    }
}

fn expectLastNote(arena: Allocator, expected: []const u8, diag: Diag.Diagnostic) !void {
    var text: std.Io.Writer.Allocating = .init(arena);
    const notes = diag.noteSlice();
    try Diag.renderNoteMessage(&text.writer, notes[notes.len - 1].message);
    try std.testing.expectEqualStrings(expected, text.written());
}

test "a call in a tactic's proof that fails is named, with the line it is on" {
    try tactics.require("lua");
    const Case = struct { body: []const u8, err: anyerror, name: []const u8, note: []const u8 };
    for ([_]Case{
        .{
            .body = "return rule.an_i { have(goal[1], { [0] = \"nope!\", cited[1] }), cited[1] }",
            .err = error.UnknownTactic,
            .name = "nope!",
            .note = "in the proof the tactic found: l2_1!1: $ a /\\ a $ by nope! [#h]",
        },
        .{
            .body = "if goal.kind == \"var\" then return end return rule.an_i { rule.an_i { cited[1], call.t {} }, cited[1] }",
            .err = error.TacticFailed,
            .name = "t!",
            .note = "with the proof the tactic found: by an_i [an_i [#h, t! []], #h]",
        },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const diag = (try run(arena.allocator(), case.body, "t! [#h]")).?;
        try std.testing.expectEqual(case.err, diag.err);
        try std.testing.expectEqualStrings(case.name, diag.rule_name.?);
        try expectLastNote(arena.allocator(), case.note, diag);
    }
}

test "what a tactic printed is shown with its failure, the end of it when it is long" {
    try tactics.require("lua");
    try expectFailure("print(goal, 1, {}) print() print(nil) fail \"no\"", "t!", error.TacticFailed, "no\nit printed:\na /\\ a /\\ a\t1\ttable\n\nnil");
    try expectFailure("print \"x\"", "t!", error.TacticFailed, "it printed:\nx");
    try expectBroken("print \"x\" goal()", "t.lua:2: attempt to call a term value (local 'goal')\nit printed:\nx");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try run(arena.allocator(), "for i = 1, 1e5 do print(\"line\", i) end", "t!")).?;
    const shown = diag.detail.tactic_failure.reason.?;
    try std.testing.expect(shown.len < 2100);
    try std.testing.expect(std.mem.startsWith(u8, shown, "it printed:\nline\t99"));
    try std.testing.expect(std.mem.endsWith(u8, shown, "\nline\t100000"));
}

test "a long reason and a long term in a message are cut" {
    try tactics.require("lua");
    const grow = "local t = goal for i = 1, 12 do t = term.an(t, t) end ";
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const reason = (try run(arena.allocator(), grow ++ "fail(tostring(t))", "t!")).?.detail.tactic_failure.reason.?;
    try std.testing.expect(std.mem.startsWith(u8, reason, "a /\\ a") and std.mem.endsWith(u8, reason, "…"));
    const message = (try run(arena.allocator(), grow ++ "term.P(t)", "t!")).?.detail.tactic_failure.reason.?;
    try std.testing.expect(std.mem.startsWith(u8, message, "t.lua:2: argument 1 of P") and std.mem.endsWith(u8, message, "…"));
    try std.testing.expect(message.len < 600);
}

/// What the marker that is the proof of the last line comes to, with the
/// tactics of `script`.
fn search(arena: Allocator, script: []const u8, marker: []const u8) !SourceSuggestions {
    const loaded = try tactics.ofTheory(arena, &.{.{ .label = "t.lua", .text = script }});
    const auf = try std.fmt.allocPrint(arena, "t\n---\nl1: $ (a /\\ a) /\\ a $ by {s}\n", .{marker});
    return try suggestionsAtSourceOffset(arena, mm0_src, auf, std.mem.findScalar(u8, auf, '?').?, .{ .tactics = &loaded.registry });
}

test "a search says why the proof its tactic found does not check" {
    try tactics.require("lua");
    const Case = struct { body: []const u8, why: []const u8 };
    for ([_]Case{
        .{
            .body = "return rule.an_i { have(goal[1], rule.an_l { cited[1] }), cited[1] }",
            .why = "\n    in the proof the tactic found: l1_1: $ a /\\ a $ by an_l [#h]",
        },
        .{
            .body = "return rule.an_l { cited[1] }",
            .why = "\n    with the proof the tactic found: by an_l [#h]",
        },
        .{
            .body = "if goal.kind == \"var\" then fail \"never\" end return rule.an_i { have(goal[1], call.t { cited[1] }), cited[1] }",
            .why = "\n    never\n    in the proof the tactic found: l1_1_1!1: $ a $ by t! [#h]\n    in the proof the tactic found: l1_1: $ a /\\ a $ by t! [#h]",
        },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const script = try std.fmt.allocPrint(arena.allocator(), "tactic(\"t\", function(goal) {s} end)", .{case.body});
        const missed = try search(arena.allocator(), script, "t? [#h]");
        try std.testing.expectEqual(0, missed.items.len);
        const why = missed.status_detail.?;
        try std.testing.expect(std.mem.startsWith(u8, why, "the proof it found does not check: "));
        std.testing.expect(std.mem.endsWith(u8, why, case.why)) catch |err| {
            std.debug.print("{s}\n", .{why});
            return err;
        };
    }
}

test "a search offers a proof that calls tactics, once they have proved their part" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const script =
        \\tactic("t", function(goal)
        \\  if goal.kind == "var" then return cited[1] end
        \\  return rule.an_i { call.t { cited[1] }, call.t { cited[1] } }
        \\end)
    ;
    const found = try search(arena.allocator(), script, "t? [#h]");
    try std.testing.expectEqualStrings("an_i [t! [#h], t! [#h]]", found.items[0].replacement);
}

test "a wrong proof is reported before what a call after it comes to" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const body = "if cited[1] then return rule.an_l { have(goal, rule.an_l { cited[1] }) } end fail \"no\"";
    const diag = (try run(arena.allocator(), body, "an_i [t! [#h], t!]")).?;
    try std.testing.expect(diag.err != error.TacticFailed);
    try std.testing.expectEqualStrings("an_l", diag.rule_name.?);
}

test "an argument that cites nothing is reported where it stands" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const diag = (try run(arena.allocator(), "return nil", "t! [l1, l7]")).?;
    try std.testing.expectEqual(error.UnknownLabel, diag.err);
    try std.testing.expectEqual(2, diag.span.?.end - diag.span.?.start);
}

test "a rule's statement can be read, and what variables a term may mention" {
    try tactics.require("lua");
    try expectProof(
        \\local a = goal[2]
        \\local c, m = statement "mp"
        \\assert(c == m.b and c.kind == "hole" and m[2] == m.a and m[1] == term.im(m.a, m.b) and m[3] == nil)
        \\c, m = statement("mp", { a = a })
        \\assert(m.a == a and m[2] == a and m.b.kind == "hole" and m.b ~= statement "mp")
        \\local h = hole "wff"
        \\assert(h ~= hole "wff" and h.sort == "wff" and h.kind == "hole" and not h.bound)
        \\local x = fresh "nat"
        \\local y = fresh("nat", x)
        \\assert(x == parse "u" and y == parse "v" and fresh("nat", term.P(x), y) == nil and fresh "wff" == nil)
        \\assert(x.bound and x.kind == "var" and not a.bound and not goal.bound)
        \\local px = term.P(x)
        \\assert(depends(px, x) and not depends(px, y) and not depends(a, x))
        \\assert(match("all_c", term.all(x, a)).a == a and match("all_c", term.all(x, px)) == nil)
        \\assert(match("all_c", term.all(x, term.P(y))).x == x)
        \\return rule.an_i { cited[1], cited[2] }
    , "t! [l1, #h]");
}

test "a table's length is no measure of the premises it has" {
    try tactics.require("lua");
    // Lua finds a length between these keys: the first gap ends the proof.
    for ([_][]const u8{ "62", "26" }) |last| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const table = try std.fmt.allocPrint(arena.allocator(),
            \\local p = {{ [0] = "an_i" }}
            \\for i = {s}, 0, -1 do p[1 << i] = cited[1] end
            \\
        , .{last});
        for ([_][]const u8{ "return p", "return try(goal, p)" }) |use| {
            const diag = (try run(arena.allocator(), try std.mem.concat(arena.allocator(), u8, &.{ table, use }), "t! [l1]")).?;
            try std.testing.expectEqual(error.TacticBroken, diag.err);
            try std.testing.expect(std.mem.indexOf(u8, diag.detail.tactic_failure.reason.?, "a nil is no proof") != null);
        }
    }
}

test "a rule is matched with terms of its sorts" {
    try tactics.require("lua");
    try expectProof(
        \\for _, t in next, { term.zero(), hole "nat" } do
        \\  assert(match("mp", t) == nil and match("mp", nil, 2, t) == nil)
        \\end
        \\assert(match("mp", goal, 2, goal).a == goal)
        \\return rule.an_i { cited[1], cited[2] }
    , "t! [l1, #h]");
}

test "a hole in a goal fits any part of a rule" {
    try tactics.require("lua");
    try expectProof(
        \\local a = goal[2]
        \\local h = hole "wff"
        \\-- `an_i` concludes a /\ b.
        \\local m = match("an_i", term.an(a, h))
        \\assert(m.a == a and m.b == h and match("an_i", h)[1] == false)
        \\-- What another place says is kept, whichever comes first.
        \\m = match("mp", h, 1, term.im(a, a))
        \\assert(m.a == a and m.b == a and match("mp", a, 1, term.im(a, h)).b == a)
        \\assert(match("mp", goal, 1, term.im(h, a)) == nil)
        \\return rule.an_i { cited[1], cited[2] }
    , "t! [l1, #h]");
}

test "replace leaves what is bound alone, and does not capture" {
    try tactics.require("lua");
    try expectProof(
        \\local a = goal[2]
        \\local x, y = parse "u", parse "v"
        \\local px, py = term.P(x), term.P(y)
        \\assert(replace(goal, a, px) == term.an(replace(goal[1], a, px), px))
        \\assert(replace(term.im(px, py), x, y) == term.im(py, py) and replace(x, x, y) == y and replace(px, y, x) == px)
        \\-- x is not free in A. x P x, nor P x a part of it.
        \\local both = term.im(px, term.all(x, px))
        \\assert(replace(both, x, y) == term.im(py, term.all(x, px)))
        \\assert(replace(both, px, a) == term.im(a, term.all(x, px)))
        \\assert(replace(term.all(x, py), y, x) == nil and replace(term.all(x, a), a, px) == nil)
        \\assert(replace(term.all(x, py), a, px) == term.all(x, py))
        \\-- However deep the term is.
        \\local deep, other = px, py
        \\for _ = 1, 200000 do deep, other = term.im(a, deep), term.im(a, other) end
        \\assert(replace(deep, x, y) == other and depends(deep, x) and not depends(deep, y))
        \\return rule.an_i { cited[1], cited[2] }
    , "t! [l1, #h]");
    try expectBroken("return replace(goal, goal, parse \"u\")", "t.lua:2: a term of sort wff cannot be replaced with one of sort nat");
}

test "the text functions" {
    try tactics.require("lua");
    try expectBroken("tostring()", "t.lua:2: tostring is given no value");
    try expectProof(
        \\local s = "simp_add"
        \\assert(s:sub(1, 5) == "simp_" and s:sub(-3) == "add" and s:sub(3, 2) == "" and s:sub(0, 99) == s)
        \\assert(string.sub(s, math_none, 1) == "s" and s:sub(-99, 2) == "si" and (""):sub(1) == "")
        \\assert(s:len() == 8 and #s == 8 and s:byte() == 115 and s:byte(-1) == 100 and s:byte(9) == nil)
        \\assert(("%s is %d%%, %s"):format(goal[2], 3, {}) == "a is 3%, table")
        \\assert(getmetatable(s) == false)
        \\return rule.an_i { cited[1], cited[2] }
    , "t! [l1, #h]");
}

test "try has a proof checked at once, and the tactic goes on when it does not hold" {
    try tactics.require("lua");
    try expectProof(
        \\if goal.kind == "var" then return cited[1] end
        \\local a = goal[2]
        \\local none, why = try(goal[1], rule.an_l { cited[1] })
        \\assert(none == nil and why:sub(1, 13) == "the statement", why)
        \\-- The lines before it can be cited, and what calls prove.
        \\local pair = have(goal[1], rule.an_i { cited[1], call.t { cited[1] } })
        \\local again = try(a, rule.an_l { pair })
        \\local found = try(goal[1], rule.an_i { call.t { cited[1] }, again })
        \\-- A citation proves what it states.
        \\assert(try(a, again) == again and have(goal[1], pair) == pair)
        \\none, why = try(goal, pair)
        \\assert(none == nil and why == "the fact cited is a /\\ a, not a /\\ a /\\ a", why)
        \\none, why = try(term.an(hole "wff", a), rule.an_i { again, again })
        \\assert(none == nil and why:sub(1, 6) == "a line")
        \\return rule.an_i { found, cited[1] }
    , "t! [#h]");
}

test "a tactic tries others in turn, on a line and inside one" {
    try tactics.require("lua");
    try tactics.require("search");
    const script =
        \\tactic("first", function(goal)
        \\  local why = "nothing to try"
        \\  for _, p in ipairs(cited) do
        \\    local done, reason = try(goal, p)
        \\    if done then return done end
        \\    why = reason
        \\  end
        \\  fail(why)
        \\end)
        \\tactic("no", function(goal) fail "never" end)
        \\tactic("pair", function(goal) return rule.an_i { have(goal[1], call.auto {}), call.auto {} } end)
    ;
    try expectScript(script,
        \\l1: $ a /\ a $ by first! [no!, auto!]
        \\l2: $ (a /\ a) /\ a $ by an_i [first! [no!, auto!], first! [no!, first! [no!, an_l [l1]]]]
        \\l3: $ (a /\ a) /\ a $ by first! [no!, pair!]
        \\
    );

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    // A search shows what was found, under labels a proof can have.
    const found = try search(arena.allocator(), script, "first? [no!, pair!]");
    try std.testing.expectEqual(1, found.items.len);
    try std.testing.expectEqualStrings(
        \\l1_3: $ a /\ a $ by an_i (a := $ a $, b := $ a $) [#1, #1]
        \\l1: $ (a /\ a) /\ a $ by an_i [l1_3, #1]
        \\
    , found.items[0].replacement);
}

test "a tactic may prove a line with one it has stated itself" {
    try tactics.require("lua");
    try expectProof("return have(goal, rule.an_i { cited[1], cited[2] })", "t! [l1, #h]");
    try expectProof(
        \\local p = have(goal, rule.an_i { cited[1], cited[2] })
        \\have(goal[1], rule.an_l { p })
        \\return p
    , "t! [l1, #h]");
    try expectBroken("return fact_index", "t returned a function, not a proof");
    try expectFailure("return cited[1]", "t! [l1]", error.TacticBroken, "t proved a line with a citation; a line needs a rule");
}

test "a term that a proof cannot write is refused with the reason" {
    try tactics.require("lua");
    const terms =
        \\local a = goal[2]
        \\local long, deep = a, a
        \\for _ = 1, 16 do long = term.im(long, long) end
        \\for _ = 1, 3000 do deep = term.im(a, deep) end
        \\
    ;
    try expectProof(terms ++
        \\local function refused(statement, why)
        \\  local p, reason = try(statement, rule.an_l { cited[1] })
        \\  why = "a line cannot state this, as " .. why .. ": "
        \\  assert(p == nil and reason:sub(1, #why) == why, reason)
        \\end
        \\refused(term.an(a, hole "wff"), "it has a hole")
        \\refused((unfold(term.np(a))), "it has a hole")
        \\refused(long, "it is longer than 65536 bytes")
        \\refused(deep, "it is nested more than 2048 deep")
        \\return rule.an_i { cited[1], cited[2] }
    , "t! [l1, #h]");

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    for ([_][2][]const u8{
        .{ "return rule.an_l { cited[1], b = long }", "b of an_l cannot be written, as it is longer than 65536 bytes: (" },
        .{ "have(deep, rule.an_l { cited[1] })", "a line cannot state this, as it is nested more than 2048 deep: a -> a" },
    }) |case| {
        const body = try std.mem.concat(arena.allocator(), u8, &.{ terms, case[0] });
        const diag = (try run(arena.allocator(), body, "t! [l1]")) orelse return error.TestExpectedError;
        const reason = diag.detail.tactic_failure.reason.?;
        if (std.mem.find(u8, reason, case[1]) == null) {
            std.debug.print("{s}\n", .{reason});
            return error.TestUnexpectedResult;
        }
    }
}

test "a line stated with have is to hold, also when a try comes after it" {
    try tactics.require("lua");
    for ([_][]const u8{ "t! [#h]", "an_i [t! [#h], #h]" }) |call| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const diag = (try run(arena.allocator(),
            \\have(cited and parse "a /\\ a", rule.an_l { cited[1] })
            \\try(goal, cited[1])
            \\try(parse "a /\\ a", rule.an_i { cited[1], cited[1] })
            \\fail "not reached"
        , call)).?;
        try std.testing.expectEqual(error.ExpectedTermApp, diag.err);
        try expectLastNote(arena.allocator(), "in the proof the tactic found: l2_1!1: $ a /\\ a $ by an_l [#h]", diag);
    }
}

test "the facts of a proof are those there when the tactic was called" {
    try tactics.require("lua");
    try expectScript(
        \\local facts = fact_index(function(s) return s end)
        \\tactic("fact", function(goal)
        \\  local s, p = facts(goal)()
        \\  return s and p
        \\end)
        \\tactic("t", function(goal)
        \\  assert(try(goal[1], rule.an_i { cited[1], cited[1] }))
        \\  assert(facts(goal[1])() == nil)
        \\  local both = try(goal, rule.an_i { call.fact {}, cited[1] })
        \\  assert(both and facts(goal[1])() == nil)
        \\  return both
        \\end)
    ,
        \\l1: $ (a /\ a) /\ a $ by t! [#h]
        \\l2: $ (a /\ a) /\ a $ by t! [#h]
        \\
    );
}

test "what a tactic tries has a limit of its own, for all that runs in it" {
    try tactics.require("lua");
    for ([_][]const u8{
        "while true do try(goal, rule.an_l { cited[1] }) end",
        // Each level tries the next twice.
        "try(goal, call.t { cited[1] }) try(goal, call.t { cited[1] }) fail \"no\"",
        // The steps of the tactics it runs count, not only the checks.
        "if #cited == 2 then while true do end end while true do try(goal, call.t { cited[1], cited[1] }) end",
    }) |body| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const diag = (try run(arena.allocator(), body, "t! (budget: 1) [#h]")).?;
        try std.testing.expectEqual(error.TacticFailed, diag.err);
        try std.testing.expectEqualStrings("budget", diag.detail.tactic_failure.stop.?);
        try std.testing.expectEqualStrings(
            "what it tries may take 1 seconds' work in all; give it more with (budget: 10)",
            diag.detail.tactic_failure.reason.?,
        );
    }
}

test "scripts that do not load" {
    try tactics.require("lua");
    const Case = struct { files: []const tactics.Script, why: []const u8 };
    for ([_]Case{
        .{ .files = &.{.{ .label = "a.lua", .text = "\nx = = 1" }}, .why = "a.lua:2: unexpected symbol near '='" },
        .{ .files = &.{.{ .label = "a.lua", .text = "x.y = 1" }}, .why = "a.lua:1: attempt to index a nil value (global 'x')" },
        .{ .files = &.{.{ .label = "a.lua", .text = "local t = term.add()" }}, .why = "a.lua:1: the theory can be used only inside a tactic" },
        .{ .files = &.{.{ .label = "a.lua", .text = "tactic(\"a b\", print)" }}, .why = "a.lua:1: a b cannot name a tactic" },
        .{ .files = &.{.{ .label = "a.lua", .text = "annotations \"@simp\"" }}, .why = "a.lua:1: @simp cannot name an annotation" },
        .{ .files = &.{.{ .label = "a.lua", .text = "error(\"0:0: x\", 0)" }}, .why = "a.lua:1: 0:0: x" },
        .{ .files = &.{.{ .label = "a.lua", .text = "while true do end" }}, .why = "a.lua: it does too much work outside its tactics" },
        .{ .files = &.{
            .{ .label = "a.lua", .text = "tactic(\"t\", fail)" },
            .{ .label = "b.lua", .text = "tactic(\"t\", fail)" },
        }, .why = "b.lua:1: the tactic t is defined twice" },
        .{ .files = &.{
            .{ .label = "a.lua", .text = "function f() error \"no\" end" },
            .{ .label = "b.lua", .text = "f()" },
        }, .why = "a.lua:1: no\n    in f, called at b.lua:1" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const loaded = try tactics.ofTheory(arena.allocator(), case.files);
        try std.testing.expectEqualStrings(case.why, loaded.registry.broken_scripts.?);
    }
}

test "a later file uses what an earlier one defines" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const loaded = try tactics.ofTheory(arena.allocator(), &.{
        .{ .label = "a.lua", .text = "function helper() end" },
        .{ .label = "b.lua", .text = "helper() tactic(\"u\", fail) tactic(\"v\", fail)", .from = 10 },
    });
    const registry = &loaded.registry;
    try std.testing.expect(registry.findAt("u?", 10) != null);
    try std.testing.expect(registry.findAt("v?", 11) != null);
    // Not for a proof that comes before, which does not depend on `b.lua`.
    try std.testing.expect(registry.findAt("u?", 9) == null);
    const alone = try tactics.ofTheory(arena.allocator(), &.{
        .{ .label = "a.lua", .text = "function helper() end" },
    });
    try std.testing.expectEqual(alone.registry.scriptsAt(0), registry.scriptsAt(9));
    try std.testing.expect(registry.scriptsAt(9) != registry.scriptsAt(10));
}

const annotated_src =
    \\delimiter $ ( ) $;
    \\provable sort wff;
    \\term an (a b: wff): wff; infixl an: $/\$ prec 30;
    \\--| Conjunction.
    \\--| @intro  first choice
    \\--| @intro
    \\--| @introduction
    \\axiom an_i (a b: wff): $ a $ > $ b $ > $ a /\ b $;
    \\--| @syntax elim
    \\axiom an_l (a b: wff): $ a /\ b $ > $ a $;
    \\theorem t (a: wff) (h: $ a $): $ a /\ a $;
;

test "a script reads the annotations of rules, those of the proof text too" {
    try tactics.require("lua");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var compiler = try compilerFor(arena.allocator(), annotated_src,
        \\--| @intro mine
        \\lemma twice (a: wff) (h: $ a $): $ a /\ a $
        \\---
        \\l1: $ a /\ a $ by an_i [#h, #h]
        \\
        \\t
        \\---
        \\l1: $ a /\ a $ by t! [#h]
        \\
    ,
        \\annotations("intro", "introduction", "congr")
        \\annotations "intro"
        \\local marked = rule_index(function(name, conclusion)
        \\  return annotation(name, "intro") and conclusion.head
        \\end)
        \\tactic("t", function(goal)
        \\  local first, second, third = annotation("an_i", "intro")
        \\  assert(first == "first choice" and second == "" and third == nil)
        \\  assert(annotation("an_i", "introduction") == "" and annotation("an_l", "intro") == nil)
        \\  assert(annotation("an_l", "syntax") == "elim" and annotation("an_i", "congr") == nil)
        \\  local found = marked("an")
        \\  assert(found() == "twice" and found() == "an_i" and found() == nil)
        \\  assert(annotation("twice", "intro") == "mine")
        \\  return rule.twice { cited[1] }
        \\end)
    );
    _ = try compiler.compileMmb(arena.allocator());
    try std.testing.expectEqual(0, compiler.warningDiagnostics().len);
}

test "an annotation no script declares is unknown, unless the scripts do not load" {
    try tactics.require("lua");
    const Case = struct { script: []const u8, unknown: usize };
    for ([_]Case{
        .{ .script = "annotations \"intro\"", .unknown = 1 },
        .{ .script = "", .unknown = 3 },
        .{ .script = "annotations \"intro\" oops()", .unknown = 0 },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const loaded = try tactics.ofTheory(arena.allocator(), &.{.{ .label = "t.lua", .text = case.script }});
        var compiler = Compiler.initWithProof(
            arena.allocator(),
            annotated_src,
            "t\n---\nl1: $ a /\\ a $ by an_i [#h, #h]\n",
        );
        compiler.tactics = &loaded.registry;
        _ = try compiler.compileMmb(arena.allocator());
        const warnings = compiler.warningDiagnostics();
        try std.testing.expectEqual(case.unknown, warnings.len);
        for (warnings) |warning| try std.testing.expectEqual(error.UnknownAnnotation, warning.err);
    }
}

test "what reading an annotation refuses" {
    try tactics.require("lua");
    try expectBroken("annotation(\"an_i\", \"intro\")", "t.lua:2: the annotation intro is not declared: annotations(\"intro\")");
    try expectBroken("annotation(\"nothing\", \"auto\")", "t.lua:2: there is no rule nothing here");
    try expectBroken("annotations \"intro\"", "t.lua:2: annotations are declared outside the tactics");
    const cases = [_][2][]const u8{
        .{ "local x = rule_index(function(n) return annotation(\"mp\", \"congr\") end)", "t.lua:1: the function of an index can only read what it is given\n    in the function at t.lua:1, called at t.lua:2" },
        .{ "local x = fact_index(function(s) return annotation(\"mp\", \"congr\") end)", "t.lua:1: the function of an index can only read what it is given\n    in the function at t.lua:1, called at t.lua:2" },
    };
    for (cases) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const script = try std.fmt.allocPrint(arena.allocator(), "{s}\ntactic(\"t\", function() x = x(1) end)", .{case[0]});
        var compiler = try compilerFor(arena.allocator(), mm0_src, "t\n---\nl1: $ (a /\\ a) /\\ a $ by t!\n", script);
        try std.testing.expectError(error.TacticBroken, compiler.compileMmb(arena.allocator()));
        try std.testing.expectEqualStrings(case[1], compiler.getDiagnostic().?.detail.tactic_failure.reason.?);
    }
}

test "a script's tactic cannot have the name of a built-in one" {
    try tactics.require("lua");
    try tactics.require("search");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const loaded = try tactics.ofTheory(arena.allocator(), &.{.{
        .label = "a.lua",
        .text = "\n  tactic(\"auto\", fail) ",
    }});
    const problem = loaded.problem.?;
    try std.testing.expectEqualStrings("there is already a tactic auto", problem.message);
    const span = problem.lineSpan("\n  tactic(\"auto\", fail) ");
    try std.testing.expectEqual(3, span.start);
    try std.testing.expectEqual(23, span.end);
}
