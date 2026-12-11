//! Tests for the conversion? egraph (split out of egraph.zig; everything
//! here exercises the egraph through its public API).

const std = @import("std");
const TemplateExpr = @import("../../../rules.zig").TemplateExpr;

const egraph = @import("../egraph.zig");
const EGraph = egraph.EGraph;
const Child = egraph.Child;
const ENode = egraph.ENode;
const EClassId = egraph.EClassId;
const LeafId = egraph.LeafId;
const Rule = egraph.Rule;
const Justification = egraph.Justification;
const SaturateOutcome = egraph.SaturateOutcome;
const SaturateOptions = egraph.SaturateOptions;
const Term = egraph.Term;
const termEql = egraph.termEql;
const Step = egraph.Step;

const testing = std.testing;

const ADD: u32 = 1;
const F: u32 = 2;
const ALL: u32 = 3;

fn testAdd2(eg: *EGraph, term_id: u32, a: Child, b: Child) !EClassId {
    return eg.add(.{ .app = .{
        .term_id = term_id,
        .children = &.{ a, b },
    } });
}

test "egraph hashcons dedupes structurally equal nodes" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());

    const x = try eg.add(.{ .leaf = 10 });
    const y = try eg.add(.{ .leaf = 11 });
    const first = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });
    const classes_before = eg.parents.items.len;
    const second = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });
    try testing.expectEqual(first, second);
    try testing.expectEqual(classes_before, eg.parents.items.len);
    try testing.expectEqual(@as(usize, 3), eg.eNodeCount());
}

test "terms are compared without unfolding the parts they share" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    var eg = EGraph.init(arena);

    // Two terms over one shared part, which unfolds to 2^64 leaves.
    var class = try eg.add(.{ .leaf = 10 });
    var part = try arena.create(Term);
    part.* = .{ .node = eg.class_node.items[class], .children = &.{} };
    for (0..64) |_| {
        class = try testAdd2(&eg, ADD, .{ .class = class }, .{ .class = class });
        const term = try arena.create(Term);
        term.* = .{
            .node = eg.class_node.items[class],
            .children = try arena.dupe(?*const Term, &.{ part, part }),
        };
        part = term;
    }
    const other = try arena.create(Term);
    other.* = part.*;
    try testing.expect(termEql(&eg, part, other));
}

test "egraph rebuild closes congruence only for enrolled heads" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();

    // Enrolled: f(a) and f(b) merge once a ~ b.
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, F, {});
    const a = try eg.add(.{ .leaf = 1 });
    const b = try eg.add(.{ .leaf = 2 });
    const fa = try testAdd2(&eg, F, .{ .class = a }, .{ .class = a });
    const fb = try testAdd2(&eg, F, .{ .class = b }, .{ .class = b });
    try testing.expect(!eg.sameClass(fa, fb));
    _ = try eg.merge(a, b, .{ .congruence = .{ .left = 0, .right = 1 } });
    const ids_before = eg.parents.items.len;
    _ = try eg.rebuild();
    try testing.expect(eg.sameClass(fa, fb));
    // Rebuild reuses ids — the microegg pitfall.
    try testing.expectEqual(ids_before, eg.parents.items.len);

    // Not enrolled: same setup stays split.
    var eg2 = EGraph.init(arena_state.allocator());
    const a2 = try eg2.add(.{ .leaf = 1 });
    const b2 = try eg2.add(.{ .leaf = 2 });
    const fa2 = try testAdd2(&eg2, F, .{ .class = a2 }, .{ .class = a2 });
    const fb2 = try testAdd2(&eg2, F, .{ .class = b2 }, .{ .class = b2 });
    _ = try eg2.merge(a2, b2, .{ .congruence = .{ .left = 0, .right = 1 } });
    _ = try eg2.rebuild();
    try testing.expect(!eg2.sameClass(fa2, fb2));
}

test "egraph keeps bound-position children rigid" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ALL, {});
    try eg.bound_masks.put(eg.allocator, ALL, 0b01);

    const p = try eg.add(.{ .leaf = 20 });
    const q = try eg.add(.{ .leaf = 21 });
    // all x. p / all y. p: identical body class, different bound atom —
    // congruence must NOT merge them (no @congr lemma can).
    const all_x_p = try testAdd2(&eg, ALL, .{ .bound = 1 }, .{ .class = p });
    const all_y_p = try testAdd2(&eg, ALL, .{ .bound = 2 }, .{ .class = p });
    // all x. p / all x. q with p ~ q: same bound atom — merges.
    const all_x_q = try testAdd2(&eg, ALL, .{ .bound = 1 }, .{ .class = q });
    _ = try eg.merge(p, q, .{ .congruence = .{ .left = 0, .right = 1 } });
    _ = try eg.rebuild();
    try testing.expect(!eg.sameClass(all_x_p, all_y_p));
    try testing.expect(eg.sameClass(all_x_p, all_x_q));
}

const BINDER_A = TemplateExpr{ .binder = 0 };
const BINDER_B = TemplateExpr{ .binder = 1 };
const BINDER_C = TemplateExpr{ .binder = 2 };

fn app2(comptime term_id: u32, comptime a: TemplateExpr, comptime b: TemplateExpr) TemplateExpr {
    return .{ .app = .{ .term_id = term_id, .args = &.{ a, b } } };
}

// add(a, b) ~ add(b, a)
const COMM_MATCH = app2(ADD, BINDER_A, BINDER_B);
const COMM_TARGET = app2(ADD, BINDER_B, BINDER_A);
// add(add(a, b), c) ~ add(a, add(b, c))
const ASSOC_MATCH = app2(ADD, app2(ADD, BINDER_A, BINDER_B), BINDER_C);
const ASSOC_TARGET = app2(ADD, BINDER_A, app2(ADD, BINDER_B, BINDER_C));

const AC_RULES = [_]Rule{
    .{
        .rule_id = 100,
        .reversed = false,
        .match_side = ASSOC_MATCH,
        .target_side = ASSOC_TARGET,
        .num_binders = 3,
    },
    .{
        .rule_id = 100,
        .reversed = true,
        .match_side = ASSOC_TARGET,
        .target_side = ASSOC_MATCH,
        .num_binders = 3,
    },
    .{
        .rule_id = 101,
        .reversed = false,
        .match_side = COMM_MATCH,
        .target_side = COMM_TARGET,
        .num_binders = 2,
    },
};

test "egraph saturation applies a commutativity rule to fixpoint" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    const x = try eg.add(.{ .leaf = 1 });
    const y = try eg.add(.{ .leaf = 2 });
    const xy = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });
    const yx = try testAdd2(&eg, ADD, .{ .class = y }, .{ .class = x });
    try testing.expect(!eg.sameClass(xy, yx));

    const stats = try eg.saturate(AC_RULES[2..], .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(xy, yx));
    try testing.expect(!eg.sameClass(xy, x));
}

test "egraph binder consistency: idempotent contraction matches only squares" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // add(a, a) ~ a
    const idem = [_]Rule{.{
        .rule_id = 102,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, BINDER_A),
        .target_side = BINDER_A,
        .num_binders = 1,
    }};

    const x = try eg.add(.{ .leaf = 1 });
    const y = try eg.add(.{ .leaf = 2 });
    const xy = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });
    const xx = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = x });

    const stats = try eg.saturate(&idem, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(xx, x));
    try testing.expect(!eg.sameClass(xy, x));
    try testing.expect(!eg.sameClass(xy, y));
}

test "egraph node cap stops saturation with a capped outcome" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // add(a, b) ~ add(f(a, b), b): each round the F node lands in a fresh
    // class (F is not a rule head and not congruence-enrolled), so the
    // matched ADD class accrues a genuinely new member every iteration and
    // the node cap must trip. (An `add(a,b) ~ add(add(a,b),b)` rule would
    // NOT work here: the unrolling collapses into one cyclic e-class and
    // saturates — that is the egraph working as intended.)
    const grow = [_]Rule{.{
        .rule_id = 103,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, BINDER_B),
        .target_side = app2(ADD, app2(F, BINDER_A, BINDER_B), BINDER_B),
        .num_binders = 2,
    }};

    const x = try eg.add(.{ .leaf = 1 });
    const y = try eg.add(.{ .leaf = 2 });
    _ = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });

    const stats = try eg.saturate(&grow, .{ .max_nodes = 32 });
    try testing.expectEqual(SaturateOutcome.node_capped, stats.outcome);
}

/// Left-comb sum of `n` fresh leaves: add(x1, add(x2, ... add(x_{n-1}, x_n))).
fn seedSum(eg: *EGraph, n: u32) !EClassId {
    var acc = try eg.add(.{ .leaf = n });
    var i: u32 = n - 1;
    while (true) {
        const leaf = try eg.add(.{ .leaf = i });
        acc = try testAdd2(eg, ADD, .{ .class = leaf }, .{ .class = acc });
        if (i == 1) break;
        i -= 1;
    }
    return acc;
}

/// The microegg closed-form AC oracle: a sum of n variables under
/// assoc(both) + comm saturates to exactly 2^n - 1 e-classes and
/// 3^n - 2^(n+1) + 1 add-nodes plus n leaf nodes.
fn checkAcOracle(n: u32, opts: SaturateOptions) !void {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    _ = try seedSum(&eg, n);
    const stats = try eg.saturate(&AC_RULES, opts);
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);

    const expected_classes = (std.math.pow(usize, 2, n)) - 1;
    const expected_nodes = std.math.pow(usize, 3, n) -
        std.math.pow(usize, 2, n + 1) + 1 + n;
    try testing.expectEqual(expected_classes, eg.classCount());
    try testing.expectEqual(expected_nodes, eg.eNodeCount());
}

// --- Explanation tests -------------------------------------------------

fn termClassOf(eg: *const EGraph, term: *const Term) EClassId {
    return eg.find(eg.nodes.items[term.node].class);
}

fn tLeaf(eg: *EGraph, leaf: u32) !*const Term {
    _ = try eg.add(.{ .leaf = leaf });
    const node = (try eg.lookupNode(.{ .leaf = leaf })).?;
    const term = try eg.allocator.create(Term);
    term.* = .{ .node = node, .children = &.{} };
    return term;
}

fn tApp2(
    eg: *EGraph,
    term_id: u32,
    a: *const Term,
    b: *const Term,
) !*const Term {
    const shape = ENode{ .app = .{ .term_id = term_id, .children = &.{
        .{ .class = termClassOf(eg, a) },
        .{ .class = termClassOf(eg, b) },
    } } };
    _ = try eg.add(shape);
    const node = (try eg.lookupNode(shape)).?;
    const children = try eg.allocator.alloc(?*const Term, 2);
    children[0] = a;
    children[1] = b;
    const term = try eg.allocator.create(Term);
    term.* = .{ .node = node, .children = children };
    return term;
}

/// Replay validator: apply each step's rewrite at its position, requiring
/// the redex to match `before` exactly. Returns the final term.
fn applyStepAt(
    eg: *EGraph,
    term: *const Term,
    position: []const u32,
    before: *const Term,
    after: *const Term,
) !?*const Term {
    if (position.len == 0) {
        if (!termEql(eg, term, before)) return null;
        return after;
    }
    const idx = position[0];
    const child = term.children[idx] orelse return null;
    const replaced = (try applyStepAt(
        eg,
        child,
        position[1..],
        before,
        after,
    )) orelse return null;
    const children = try eg.allocator.dupe(?*const Term, term.children);
    children[idx] = replaced;
    const rebuilt = try eg.allocator.create(Term);
    rebuilt.* = .{ .node = term.node, .children = children };
    return rebuilt;
}

fn applySteps(
    eg: *EGraph,
    from: *const Term,
    steps: []const Step,
) !?*const Term {
    var current = from;
    for (steps) |step| {
        current = (try applyStepAt(
            eg,
            current,
            step.position,
            step.before,
            step.after,
        )) orelse return null;
    }
    return current;
}

fn expectValidChain(
    eg: *EGraph,
    from: *const Term,
    to: *const Term,
    steps: []const Step,
) !void {
    const final = (try applySteps(eg, from, steps)) orelse {
        return error.ChainBroken;
    };
    try testing.expect(termEql(eg, final, to));
}

test "egraph explains a root commutativity step" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const from = try tApp2(&eg, ADD, x, y);
    const to = try tApp2(&eg, ADD, y, x);

    const rules = AC_RULES[2..];
    _ = try eg.saturate(rules, .{});
    const steps = (try eg.explain(rules, from, to, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expectEqual(@as(u32, 101), steps[0].source.rule);
    try testing.expect(!steps[0].needs_symm);
    try testing.expectEqual(@as(usize, 0), steps[0].position.len);
    try expectValidChain(&eg, from, to, steps);
}

test "egraph explains a congruence-lifted step at a position" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, F, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const z = try tLeaf(&eg, 3);
    const from = try tApp2(&eg, F, try tApp2(&eg, ADD, x, y), z);
    const to = try tApp2(&eg, F, try tApp2(&eg, ADD, y, x), z);

    const rules = AC_RULES[2..];
    _ = try eg.saturate(rules, .{});
    const steps = (try eg.explain(rules, from, to, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expectEqualSlices(u32, &.{0}, steps[0].position);
    try expectValidChain(&eg, from, to, steps);
}

test "egraph explains bare-binder contraction in both directions" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // add(a, a) ~ a
    const idem = [_]Rule{.{
        .rule_id = 102,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, BINDER_A),
        .target_side = BINDER_A,
        .num_binders = 1,
    }};

    const x = try tLeaf(&eg, 1);
    const xx = try tApp2(&eg, ADD, x, x);
    _ = try eg.saturate(&idem, .{});

    // Forward: the contraction as annotated.
    const forward = (try eg.explain(&idem, xx, x, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), forward.len);
    try testing.expect(!forward[0].needs_symm);
    try testing.expect(termEql(&eg, forward[0].after, x));
    try expectValidChain(&eg, xx, x, forward);
    // The binding renders the contracted class's representative.
    try testing.expect(forward[0].bindings[0] != null);
    try testing.expect(termEql(&eg, forward[0].bindings[0].?.term, x));

    // Reverse traversal: the same edge lowers through symm.
    const reverse = (try eg.explain(&idem, x, xx, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), reverse.len);
    try testing.expect(reverse[0].needs_symm);
    try expectValidChain(&eg, x, xx, reverse);
}

test "egraph explains through a pool-equation ground union" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, F, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const fx = try tApp2(&eg, F, x, x);
    const fy = try tApp2(&eg, F, y, y);
    _ = try eg.merge(
        termClassOf(&eg, x),
        termClassOf(&eg, y),
        .{ .pool_equation = .{ .pool_index = 3, .lhs = x, .rhs = y } },
    );
    _ = try eg.saturate(&.{}, .{});
    try testing.expect(eg.sameClass(
        termClassOf(&eg, fx),
        termClassOf(&eg, fy),
    ));

    // Forward: both congruence positions rewrite x -> y, citing the pool
    // entry as-is.
    const forward = (try eg.explain(&.{}, fx, fy, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 2), forward.len);
    for (forward) |step| {
        try testing.expectEqual(@as(u32, 3), step.source.pool_equation);
        try testing.expect(!step.needs_symm);
        try testing.expectEqual(@as(usize, 1), step.position.len);
    }
    try expectValidChain(&eg, fx, fy, forward);

    // Reverse traversal of the same edge needs symm.
    const reverse = (try eg.explain(&.{}, fy, fx, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 2), reverse.len);
    for (reverse) |step| {
        try testing.expectEqual(@as(u32, 3), step.source.pool_equation);
        try testing.expect(step.needs_symm);
    }
    try expectValidChain(&eg, fy, fx, reverse);
}

/// `all` term for tests: a bound atom at position 0, the body class at
/// position 1 (mirror of `tApp2` for a binder-headed term).
fn tAll(eg: *EGraph, atom: LeafId, body: *const Term) !*const Term {
    const shape = ENode{ .app = .{ .term_id = ALL, .children = &.{
        .{ .bound = atom },
        .{ .class = termClassOf(eg, body) },
    } } };
    _ = try eg.add(shape);
    const node = (try eg.lookupNode(shape)).?;
    const children = try eg.allocator.alloc(?*const Term, 2);
    children[0] = null;
    children[1] = body;
    const term = try eg.allocator.create(Term);
    term.* = .{ .node = node, .children = children };
    return term;
}

// all x. p ~ p, with the verifier's obligation that x not occur in p
// (binder 1 does not depend on binder 0).
const DROP_ALL = [_]Rule{.{
    .rule_id = 104,
    .reversed = false,
    .match_side = app2(ALL, BINDER_A, BINDER_B),
    .target_side = BINDER_B,
    .num_binders = 2,
    .bound_slots = &.{0},
    .restrictions = &.{.{ .bound_slot = 0, .term_slot = 1 }},
}};

test "dep gate refuses a match with no avoiding representative" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.bound_masks.put(eg.allocator, ALL, 0b01);

    // all v. f(v, v): the body class denotes only v-containing terms, so
    // the vacuous-quantifier drop must not fire.
    const v = try tLeaf(&eg, 1);
    const body = try tApp2(&eg, F, v, v);
    const all_v = try tAll(&eg, 1, body);

    const stats = try eg.saturate(&DROP_ALL, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(stats.dep_deferred > 0);
    try testing.expect(!eg.sameClass(
        termClassOf(&eg, all_v),
        termClassOf(&eg, body),
    ));

    // Control: without the declared restriction the same match unions —
    // the refusal above is the gate, not the matcher.
    var eg2 = EGraph.init(arena_state.allocator());
    try eg2.bound_masks.put(eg2.allocator, ALL, 0b01);
    const v2 = try tLeaf(&eg2, 1);
    const body2 = try tApp2(&eg2, F, v2, v2);
    const all_v2 = try tAll(&eg2, 1, body2);
    const ungated = [_]Rule{.{
        .rule_id = 104,
        .reversed = false,
        .match_side = app2(ALL, BINDER_A, BINDER_B),
        .target_side = BINDER_B,
        .num_binders = 2,
    }};
    _ = try eg2.saturate(&ungated, .{});
    try testing.expect(eg2.sameClass(
        termClassOf(&eg2, all_v2),
        termClassOf(&eg2, body2),
    ));
}

test "dep gate admits via a ground union and extraction cites the avoiding representative" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.bound_masks.put(eg.allocator, ALL, 0b01);

    // all v. f(v, v) with a local equation f(v, v) ~ c: the body class
    // now denotes the v-free `c`, so the drop is justified — and the
    // extracted instance must cite `c`, never f(v, v).
    const v = try tLeaf(&eg, 1);
    const body = try tApp2(&eg, F, v, v);
    const c = try tLeaf(&eg, 2);
    _ = try eg.merge(
        termClassOf(&eg, body),
        termClassOf(&eg, c),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = body, .rhs = c } },
    );
    const all_v = try tAll(&eg, 1, body);

    const stats = try eg.saturate(&DROP_ALL, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(
        termClassOf(&eg, all_v),
        termClassOf(&eg, c),
    ));

    const steps = (try eg.explain(&DROP_ALL, all_v, c, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try expectValidChain(&eg, all_v, c, steps);
    var saw_rule = false;
    for (steps) |step| switch (step.source) {
        .rule => {
            saw_rule = true;
            // The restricted binding extracts under the avoid-mask.
            try testing.expect(termEql(&eg, step.bindings[1].?.term, c));
        },
        .pool_equation, .ac_flatten, .image => {},
    };
    try testing.expect(saw_rule);
}

test "dep gate requires pairwise-distinct bound atoms" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();

    // all x. all y. p ~ all y. all x. p (p depends on both, so no
    // restrictions — only the distinctness half applies).
    const swap = [_]Rule{.{
        .rule_id = 105,
        .reversed = false,
        .match_side = app2(ALL, BINDER_A, app2(ALL, BINDER_B, BINDER_C)),
        .target_side = app2(ALL, BINDER_B, app2(ALL, BINDER_A, BINDER_C)),
        .num_binders = 3,
        .bound_slots = &.{ 0, 1 },
    }};

    // Same atom twice: all v. all v. q must defer.
    var eg = EGraph.init(arena_state.allocator());
    try eg.bound_masks.put(eg.allocator, ALL, 0b01);
    const q = try tLeaf(&eg, 3);
    const inner = try tAll(&eg, 1, q);
    _ = try tAll(&eg, 1, inner);
    const stats = try eg.saturate(&swap, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(stats.dep_deferred > 0);
    try testing.expectEqual(@as(usize, 0), stats.unions_applied);

    // Distinct atoms admit: all v. all w. q gains the swapped form.
    var eg2 = EGraph.init(arena_state.allocator());
    try eg2.bound_masks.put(eg2.allocator, ALL, 0b01);
    const q2 = try tLeaf(&eg2, 3);
    const inner2 = try tAll(&eg2, 2, q2);
    const outer2 = try tAll(&eg2, 1, inner2);
    const stats2 = try eg2.saturate(&swap, .{});
    try testing.expectEqual(@as(usize, 0), stats2.dep_deferred);
    const swapped_inner = try tAll(&eg2, 1, q2);
    const swapped_outer = try tAll(&eg2, 2, swapped_inner);
    try testing.expect(eg2.sameClass(
        termClassOf(&eg2, outer2),
        termClassOf(&eg2, swapped_outer),
    ));
}

test "egraph explains a two-step nested rewrite chain" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const z = try tLeaf(&eg, 3);
    const from = try tApp2(&eg, ADD, try tApp2(&eg, ADD, x, y), z);
    const to = try tApp2(&eg, ADD, z, try tApp2(&eg, ADD, y, x));

    const rules = AC_RULES[2..];
    _ = try eg.saturate(rules, .{});
    const steps = (try eg.explain(rules, from, to, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 2), steps.len);
    try expectValidChain(&eg, from, to, steps);
}

test "egraph AC oracle: four-variable closed form" {
    try checkAcOracle(4, .{});
}

test "egraph AC oracle: seven-variable closed form" {
    // Deliberately exhaustive: the closed form needs the full tree-mode
    // flood the production match budgets exist to throttle, so lift them
    // along with the node/iteration caps.
    try checkAcOracle(7, .{
        .max_iterations = 64,
        .max_nodes = 1_000_000,
        .ac_match_budget = std.math.maxInt(usize),
        .ac_iter_match_budget = std.math.maxInt(usize),
    });
}

// --- AC bag-representation tests ----------------------------------------

fn leafClassOf(eg: *EGraph, id: u32) !EClassId {
    return eg.add(.{ .leaf = id });
}

fn leftCombOf(eg: *EGraph, ids: []const u32) !EClassId {
    var acc = try leafClassOf(eg, ids[0]);
    for (ids[1..]) |id| {
        const next = try leafClassOf(eg, id);
        acc = try testAdd2(eg, ADD, .{ .class = acc }, .{ .class = next });
    }
    return acc;
}

fn rightCombOf(eg: *EGraph, ids: []const u32) !EClassId {
    var acc = try leafClassOf(eg, ids[ids.len - 1]);
    var i = ids.len - 1;
    while (i > 0) {
        i -= 1;
        const prev = try leafClassOf(eg, ids[i]);
        acc = try testAdd2(eg, ADD, .{ .class = prev }, .{ .class = acc });
    }
    return acc;
}

/// The three deterministic tree shapes per member list used by the bag
/// tests: ascending left comb, descending right comb, and (for three or
/// more members) a split pairing left and right combs of the halves.
fn shapeVariants(
    eg: *EGraph,
    ids: []const u32,
    reversed_buf: []u32,
    out: *std.ArrayListUnmanaged(EClassId),
) !void {
    try out.append(eg.allocator, try leftCombOf(eg, ids));
    for (ids, 0..) |id, i| reversed_buf[ids.len - 1 - i] = id;
    try out.append(eg.allocator, try rightCombOf(eg, reversed_buf[0..ids.len]));
    if (ids.len >= 3) {
        const half = ids.len / 2;
        const left = try leftCombOf(eg, ids[0..half]);
        const right = try rightCombOf(eg, ids[half..]);
        try out.append(eg.allocator, try testAdd2(
            eg,
            ADD,
            .{ .class = left },
            .{ .class = right },
        ));
    }
}

test "bag interning makes the AC closure definitional" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    const n: u5 = 5;
    var subset_classes: std.ArrayListUnmanaged(EClassId) = .empty;
    var mask: u32 = 1;
    while (mask < (@as(u32, 1) << n)) : (mask += 1) {
        var ids: std.ArrayListUnmanaged(u32) = .empty;
        for (1..n + 1) |id| {
            if ((mask >> @intCast(id - 1)) & 1 == 1) {
                try ids.append(eg.allocator, @intCast(id));
            }
        }
        var reversed_buf: [8]u32 = undefined;
        var variants: std.ArrayListUnmanaged(EClassId) = .empty;
        if (ids.items.len == 1) {
            try variants.append(
                eg.allocator,
                try leafClassOf(&eg, ids.items[0]),
            );
        } else {
            try shapeVariants(&eg, ids.items, &reversed_buf, &variants);
        }
        // Every grouping and order of one subset is one class at intern
        // time — no saturation ran at all.
        for (variants.items[1..]) |variant| {
            try testing.expect(eg.sameClass(variants.items[0], variant));
        }
        try subset_classes.append(eg.allocator, variants.items[0]);
    }
    // Distinct subsets stay distinct.
    for (subset_classes.items, 0..) |a, i| {
        for (subset_classes.items[i + 1 ..]) |b| {
            try testing.expect(!eg.sameClass(a, b));
        }
    }
    // ~2^n representation: one bag per compound subset plus the leaves,
    // where the tree representation's closure needs 3^n-ish nodes.
    const expected: usize = (std.math.pow(usize, 2, n)) - 1;
    try testing.expectEqual(expected, eg.classCount());
    try testing.expectEqual(expected, eg.eNodeCount());
}

test "bag egraph agrees with saturated tree egraph (differential oracle)" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();

    const n: u5 = 5;
    var tree = EGraph.init(arena_state.allocator());
    try tree.congr_heads.put(tree.allocator, ADD, {});
    var bagged = EGraph.init(arena_state.allocator());
    try bagged.congr_heads.put(bagged.allocator, ADD, {});
    try bagged.ac_heads.put(bagged.allocator, ADD, {});

    var tree_classes: std.ArrayListUnmanaged(EClassId) = .empty;
    var bag_classes: std.ArrayListUnmanaged(EClassId) = .empty;
    var mask: u32 = 1;
    while (mask < (@as(u32, 1) << n)) : (mask += 1) {
        var ids: std.ArrayListUnmanaged(u32) = .empty;
        for (1..n + 1) |id| {
            if ((mask >> @intCast(id - 1)) & 1 == 1) {
                try ids.append(arena_state.allocator(), @intCast(id));
            }
        }
        var reversed_buf: [8]u32 = undefined;
        if (ids.items.len == 1) {
            try tree_classes.append(
                tree.allocator,
                try leafClassOf(&tree, ids.items[0]),
            );
            try bag_classes.append(
                bagged.allocator,
                try leafClassOf(&bagged, ids.items[0]),
            );
            continue;
        }
        var tree_variants: std.ArrayListUnmanaged(EClassId) = .empty;
        try shapeVariants(&tree, ids.items, &reversed_buf, &tree_variants);
        try tree_classes.appendSlice(tree.allocator, tree_variants.items);
        var bag_variants: std.ArrayListUnmanaged(EClassId) = .empty;
        try shapeVariants(&bagged, ids.items, &reversed_buf, &bag_variants);
        try bag_classes.appendSlice(bagged.allocator, bag_variants.items);
    }

    // The tree side must saturate comm+assoc to see the equalities the
    // bag side gets at intern time — exhaustively, so lift the match
    // budgets that throttle exactly this workload in production.
    const stats = try tree.saturate(&AC_RULES, .{
        .max_iterations = 64,
        .max_nodes = 100_000,
        .ac_match_budget = std.math.maxInt(usize),
        .ac_iter_match_budget = std.math.maxInt(usize),
    });
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);

    try testing.expectEqual(tree_classes.items.len, bag_classes.items.len);
    for (tree_classes.items, bag_classes.items, 0..) |ta, ba, i| {
        for (
            tree_classes.items[i + 1 ..],
            bag_classes.items[i + 1 ..],
        ) |tb, bb| {
            try testing.expectEqual(
                tree.sameClass(ta, tb),
                bagged.sameClass(ba, bb),
            );
        }
    }
}

test "bag matching applies idempotence with extension semantics" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    // add(a, a) ~ a over bag {x, x, y}: the redex is a sub-multiset; the
    // leftover member rejoins the contracted target.
    const idem = [_]Rule{.{
        .rule_id = 102,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, BINDER_A),
        .target_side = BINDER_A,
        .num_binders = 1,
    }};

    const x = try eg.add(.{ .leaf = 1 });
    const y = try eg.add(.{ .leaf = 2 });
    const inner = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });
    const xxy = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = inner });
    const xy = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });
    try testing.expect(!eg.sameClass(xxy, xy));

    const stats = try eg.saturate(&idem, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(xxy, xy));
    try testing.expect(!eg.sameClass(xy, x));
    try testing.expect(!eg.sameClass(xy, y));
}

test "bag absorption saturates instead of minting to the cap" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, F, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, F, {});

    // Absorption or(a, an(a, b)) ~ a (ADD as or, F as an) unions p with a
    // compound containing p's class. In tree representation comm/assoc
    // then mint fresh nodes from the cyclic class up to any cap; the bag
    // cycle guard keeps the class atomic inside its own bag instead.
    const absorb = [_]Rule{.{
        .rule_id = 106,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, app2(F, BINDER_A, BINDER_B)),
        .target_side = BINDER_A,
        .num_binders = 2,
    }};

    const p = try eg.add(.{ .leaf = 1 });
    const q = try eg.add(.{ .leaf = 2 });
    const an_pq = try testAdd2(&eg, F, .{ .class = p }, .{ .class = q });
    const or_p = try testAdd2(&eg, ADD, .{ .class = p }, .{ .class = an_pq });

    const stats = try eg.saturate(&absorb, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(or_p, p));
    try testing.expect(eg.eNodeCount() < 10);
    // The guard forfeits merges, so the honesty stat must record it: a
    // saturated miss here is not a forced negative.
    try testing.expect(stats.ac_cyclic_dropped != 0);
}

test "bag cycle guard drops exactly the bags on a cycle" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    // p = x + q and q = y + p: p's sum has q as a member and q's sum has
    // p, so neither class's sum reaches itself directly, only through the
    // other. Both sums must be dropped as cyclic. t = p + r and
    // r = z + p reach that cycle (t twice, once through r) without lying
    // on it, so both stay; t's sum is the oldest, so the search starts
    // there. s = w + s is its own member.
    const p = try tLeaf(&eg, 1);
    const q = try tLeaf(&eg, 2);
    const x = try tLeaf(&eg, 3);
    const y = try tLeaf(&eg, 4);
    const z = try tLeaf(&eg, 5);
    const s = try tLeaf(&eg, 6);
    const w = try tLeaf(&eg, 7);
    const r0 = try tLeaf(&eg, 8);
    const t = try tApp2(&eg, ADD, p, r0);
    const xq = try tApp2(&eg, ADD, x, q);
    const yp = try tApp2(&eg, ADD, y, p);
    const r = try tApp2(&eg, ADD, z, p);
    const ws = try tApp2(&eg, ADD, w, s);
    _ = try eg.merge(
        termClassOf(&eg, p),
        termClassOf(&eg, xq),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = p, .rhs = xq } },
    );
    _ = try eg.merge(
        termClassOf(&eg, q),
        termClassOf(&eg, yp),
        .{ .pool_equation = .{ .pool_index = 1, .lhs = q, .rhs = yp } },
    );
    _ = try eg.merge(
        termClassOf(&eg, s),
        termClassOf(&eg, ws),
        .{ .pool_equation = .{ .pool_index = 2, .lhs = s, .rhs = ws } },
    );
    _ = try eg.merge(
        termClassOf(&eg, r0),
        termClassOf(&eg, r),
        .{ .pool_equation = .{ .pool_index = 3, .lhs = r0, .rhs = r } },
    );

    const stats = try eg.saturate(&.{}, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(!eg.sameClass(termClassOf(&eg, p), termClassOf(&eg, q)));
    const cyclic = struct {
        fn at(g: *const EGraph, term: *const Term) bool {
            return g.bag_cyclic.contains(EGraph.bagKey(ADD, termClassOf(g, term)));
        }
    }.at;
    try testing.expect(cyclic(&eg, p));
    try testing.expect(cyclic(&eg, q));
    try testing.expect(cyclic(&eg, s));
    try testing.expect(!cyclic(&eg, r));
    try testing.expect(!cyclic(&eg, t));
    try testing.expectEqual(@as(usize, 3), eg.bag_cyclic.count());
}

test "bag matching binds a residual binder to a materialized sub-bag" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, F, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    // add(a, b) ~ f(a, b) over bag {x, y, z}: in tree land the rule hits
    // add(x, add(y, z)), so `b` must be able to bind the {y, z} sub-bag.
    const fold = [_]Rule{.{
        .rule_id = 107,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, BINDER_B),
        .target_side = app2(F, BINDER_A, BINDER_B),
        .num_binders = 2,
    }};

    const x = try eg.add(.{ .leaf = 1 });
    const y = try eg.add(.{ .leaf = 2 });
    const z = try eg.add(.{ .leaf = 3 });
    const yz = try testAdd2(&eg, ADD, .{ .class = y }, .{ .class = z });
    const xyz = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = yz });

    // One iteration is enough for the root-level fold (the rule is
    // generative under further iterations, which is not under test).
    _ = try eg.saturate(&fold, .{ .max_iterations = 1 });
    const f_x_yz = try testAdd2(&eg, F, .{ .class = x }, .{ .class = yz });
    try testing.expect(eg.sameClass(xyz, f_x_yz));
}

/// Build a policied binary application the way the driver's seed
/// translation does: the node interns as a bag; the term's children are
/// the flattened members sorted by class root (mirroring the node).
fn tAc2(
    eg: *EGraph,
    term_id: u32,
    a: *const Term,
    b: *const Term,
) !*const Term {
    const shape = ENode{ .app = .{ .term_id = term_id, .children = &.{
        .{ .class = termClassOf(eg, a) },
        .{ .class = termClassOf(eg, b) },
    } } };
    _ = try eg.add(shape);
    const node = (try eg.lookupNode(shape)).?;
    var members: std.ArrayListUnmanaged(*const Term) = .empty;
    try collectAcMembers(eg, term_id, a, &members);
    try collectAcMembers(eg, term_id, b, &members);
    std.mem.sort(*const Term, members.items, eg, termClassLess);
    const children = try eg.allocator.alloc(?*const Term, members.items.len);
    for (members.items, 0..) |member, idx| children[idx] = member;
    const term = try eg.allocator.create(Term);
    term.* = .{ .node = node, .children = children };
    return term;
}

fn collectAcMembers(
    eg: *EGraph,
    term_id: u32,
    term: *const Term,
    out: *std.ArrayListUnmanaged(*const Term),
) !void {
    switch (eg.nodes.items[term.node].node) {
        .bag => |bag| if (bag.term_id == term_id) {
            for (term.children) |child| {
                try collectAcMembers(eg, term_id, child.?, out);
            }
            return;
        },
        else => {},
    }
    try out.append(eg.allocator, term);
}

fn termClassLess(eg: *EGraph, a: *const Term, b: *const Term) bool {
    return termClassOf(eg, a) < termClassOf(eg, b);
}

test "bag explain: pure AC difference needs zero steps" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const z = try tLeaf(&eg, 3);
    const from = try tAc2(&eg, ADD, try tAc2(&eg, ADD, x, y), z);
    const to = try tAc2(&eg, ADD, z, try tAc2(&eg, ADD, y, x));

    // Reassociation and permutation are one interned node: the terms are
    // already identical, so the extraction has nothing to prove — the AC
    // debt is paid at the lowering seams, not here.
    const steps = (try eg.explain(&.{}, from, to, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 0), steps.len);
}

test "bag explain: idempotence step with extension replays" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    const idem = [_]Rule{.{
        .rule_id = 102,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, BINDER_A),
        .target_side = BINDER_A,
        .num_binders = 1,
    }};

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const from = try tAc2(&eg, ADD, x, try tAc2(&eg, ADD, x, y));
    const to = try tAc2(&eg, ADD, x, y);
    _ = try eg.saturate(&idem, .{});
    try testing.expect(eg.sameClass(
        termClassOf(&eg, from),
        termClassOf(&eg, to),
    ));

    const steps = (try eg.explain(&idem, from, to, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expectEqual(@as(u32, 102), steps[0].source.rule);
    const info = steps[0].bag orelse return error.ExpectedBagInfo;
    try testing.expectEqual(@as(usize, 2), info.matched_before.len);
    try testing.expectEqual(@as(usize, 1), info.matched_after.len);
    try expectValidChain(&eg, from, to, steps);
}

test "bag explain: structured rewrite through a sub-bag pattern replays" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, F, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    // Distributivity-style: f(a, add(b, c)) ~ add(f(a, b), f(a, c)); the
    // match side's add-subpattern must cover a bag member exactly, and
    // the target instantiates to a fresh bag.
    const distr = [_]Rule{.{
        .rule_id = 108,
        .reversed = false,
        .match_side = app2(F, BINDER_A, app2(ADD, BINDER_B, BINDER_C)),
        .target_side = app2(
            ADD,
            app2(F, BINDER_A, BINDER_B),
            app2(F, BINDER_A, BINDER_C),
        ),
        .num_binders = 3,
    }};

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const z = try tLeaf(&eg, 3);
    const yz = try tAc2(&eg, ADD, y, z);
    const fx_yz = try tApp2(&eg, F, x, yz);
    const to = try tAc2(
        &eg,
        ADD,
        try tApp2(&eg, F, x, y),
        try tApp2(&eg, F, x, z),
    );

    _ = try eg.saturate(&distr, .{ .max_iterations = 4 });
    try testing.expect(eg.sameClass(
        termClassOf(&eg, fx_yz),
        termClassOf(&eg, to),
    ));
    const steps = (try eg.explain(&distr, fx_yz, to, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try expectValidChain(&eg, fx_yz, to, steps);
}

test "bag explain: absorption through a cyclic class replays" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, F, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, F, {});

    const absorb = [_]Rule{.{
        .rule_id = 106,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, app2(F, BINDER_A, BINDER_B)),
        .target_side = BINDER_A,
        .num_binders = 2,
    }};

    const p = try tLeaf(&eg, 1);
    const q = try tLeaf(&eg, 2);
    const an_pq = try tAc2(&eg, F, p, q);
    const or_p = try tAc2(&eg, ADD, p, an_pq);

    const stats = try eg.saturate(&absorb, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(
        termClassOf(&eg, or_p),
        termClassOf(&eg, p),
    ));
    const steps = (try eg.explain(&absorb, or_p, p, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try expectValidChain(&eg, or_p, p, steps);
}

test "bag ladder: ten-atom AC closure is free at default caps" {
    // The AC-4 acceptance gate: the tree-representation baseline needs
    // 57,012 e-nodes for the ten-atom closure (5.7x over the default cap;
    // see docs/design_notes/ac_representation.md). With comm/assoc
    // absorbed there is nothing to saturate at all: the closure exists at
    // intern time. Incremental seeding interns each partial sum once (a
    // distinct sub-term, so a distinct e-node): n leaves plus n - 1
    // suffix sums = 2n - 1 nodes, linear where the tree is exponential.
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    const n: u32 = 10;
    _ = try seedSum(&eg, n);
    const stats = try eg.saturate(&.{}, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expectEqual(@as(usize, 0), stats.unions_applied);
    try testing.expectEqual(@as(usize, 2 * n - 1), eg.eNodeCount());

    // Every reassociation and permutation of the same sum interns to the
    // same class with zero additional work: the reversed comb adds only
    // its own n - 2 new prefix sub-sums (the full sum memo-hits), and no
    // union is ever needed.
    var reversed = try eg.add(.{ .leaf = 1 });
    var i: u32 = 2;
    while (i <= n) : (i += 1) {
        const leaf = try eg.add(.{ .leaf = i });
        reversed = try testAdd2(
            &eg,
            ADD,
            .{ .class = reversed },
            .{ .class = leaf },
        );
    }
    const original = try seedSum(&eg, n);
    try testing.expect(eg.sameClass(reversed, original));
    try testing.expectEqual(@as(usize, 3 * n - 3), eg.eNodeCount());
}

test "bag match budget trips are reported, not silent" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, F, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    const fold = [_]Rule{.{
        .rule_id = 107,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, BINDER_B),
        .target_side = app2(F, BINDER_A, BINDER_B),
        .num_binders = 2,
    }};

    _ = try seedSum(&eg, 8);
    const stats = try eg.saturate(&fold, .{
        .max_iterations = 1,
        .ac_match_budget = 3,
    });
    try testing.expect(stats.ac_match_capped > 0);
}

test "tree match budget trips are reported, not silent" {
    // solvePairs walks every same-head member of each child class, so a
    // nested pattern against merge-heavy classes goes combinatorial with
    // no bag anywhere in sight (AC-style laws enrolled as plain tree
    // rewrites are the archetype). The per-(rule, node) budget must
    // charge those candidate visits too.
    const assoc = [_]Rule{.{
        .rule_id = 108,
        .reversed = false,
        .match_side = ASSOC_MATCH,
        .target_side = ASSOC_TARGET,
        .num_binders = 3,
    }};

    // add(xy, w) where xy's class also holds xz: the nested add(a, b)
    // sub-pattern has two candidate members to enumerate.
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    const x = try eg.add(.{ .leaf = 1 });
    const y = try eg.add(.{ .leaf = 2 });
    const z = try eg.add(.{ .leaf = 3 });
    const w = try eg.add(.{ .leaf = 4 });
    const xy = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = y });
    const xz = try testAdd2(&eg, ADD, .{ .class = x }, .{ .class = z });
    _ = try eg.merge(xy, xz, .{ .congruence = .{ .left = 0, .right = 1 } });
    _ = try testAdd2(&eg, ADD, .{ .class = xy }, .{ .class = w });
    const stats = try eg.saturate(&assoc, .{
        .max_iterations = 1,
        .ac_match_budget = 1,
    });
    // The budget admits the first candidate's solution and early-outs on
    // the second: one union lands, and the trip is reported.
    try testing.expect(stats.ac_match_capped > 0);
    try testing.expectEqual(@as(usize, 1), stats.unions_applied);

    // Sanity: the default budget enumerates both candidates.
    var eg2 = EGraph.init(arena_state.allocator());
    const x2 = try eg2.add(.{ .leaf = 1 });
    const y2 = try eg2.add(.{ .leaf = 2 });
    const z2 = try eg2.add(.{ .leaf = 3 });
    const w2 = try eg2.add(.{ .leaf = 4 });
    const xy2 = try testAdd2(&eg2, ADD, .{ .class = x2 }, .{ .class = y2 });
    const xz2 = try testAdd2(&eg2, ADD, .{ .class = x2 }, .{ .class = z2 });
    _ = try eg2.merge(xy2, xz2, .{ .congruence = .{ .left = 0, .right = 1 } });
    _ = try testAdd2(&eg2, ADD, .{ .class = xy2 }, .{ .class = w2 });
    const stats2 = try eg2.saturate(&assoc, .{ .max_iterations = 1 });
    try testing.expectEqual(@as(usize, 2), stats2.unions_applied);
    try testing.expectEqual(@as(usize, 0), stats2.ac_match_capped);
}

test "tree iteration match budget throttles and still ratchets to fixpoint" {
    // The per-iteration retained-match budget must apply to tree egraphs
    // too (it was bag-gated once): capped collection stops the flood, and
    // because applied effects are deduped free, later iterations spend
    // their budget on fresh unions until genuine saturation.
    const comm = [_]Rule{.{
        .rule_id = 109,
        .reversed = false,
        .match_side = COMM_MATCH,
        .target_side = COMM_TARGET,
        .num_binders = 2,
    }};

    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    const a = try eg.add(.{ .leaf = 1 });
    const b = try eg.add(.{ .leaf = 2 });
    const c = try eg.add(.{ .leaf = 3 });
    const d = try eg.add(.{ .leaf = 4 });
    const ab = try testAdd2(&eg, ADD, .{ .class = a }, .{ .class = b });
    const cd = try testAdd2(&eg, ADD, .{ .class = c }, .{ .class = d });
    const stats = try eg.saturate(&comm, .{ .ac_iter_match_budget = 1 });
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(stats.ac_match_capped > 0);
    const ba = try testAdd2(&eg, ADD, .{ .class = b }, .{ .class = a });
    const dc = try testAdd2(&eg, ADD, .{ .class = d }, .{ .class = c });
    try testing.expect(eg.sameClass(ab, ba));
    try testing.expect(eg.sameClass(cd, dc));
}

test "pool-equation bag terms survive a member re-sort (regression)" {
    // A union can renumber a member's canonical root, re-sorting the
    // stored bag node's members in place. The seed-time Justification
    // terms must be re-paired at explain time, or a proven conversion
    // degrades to an unexplainable miss.
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, F, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const xy = try tAc2(&eg, ADD, x, y);
    const c = try tLeaf(&eg, 3);
    const z = try tLeaf(&eg, 4);
    // h1: (x + y) = c
    _ = try eg.merge(
        termClassOf(&eg, xy),
        termClassOf(&eg, c),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = xy, .rhs = c } },
    );
    // h2: x = z  (x's root merges into z's higher root -> member re-sort)
    _ = try eg.merge(
        termClassOf(&eg, x),
        termClassOf(&eg, z),
        .{ .pool_equation = .{ .pool_index = 1, .lhs = x, .rhs = z } },
    );
    _ = try eg.saturate(&.{}, .{});

    // Goal z + y converts to c via h1 (citing h2 inside).
    const goal = try tAc2(&eg, ADD, z, y);
    const c2 = try tLeaf(&eg, 3);
    try testing.expect(eg.sameClass(
        termClassOf(&eg, goal),
        termClassOf(&eg, c2),
    ));
    const steps = (try eg.explain(&.{}, goal, c2, .{})).?;
    try testing.expect(steps.len != 0);
}

test "pool-equation bag terms explain through a splice twin" {
    // When a seeded equation side's member class later denotes a
    // same-head bag, the stored node keeps its written member count (the
    // flat view is a twin node behind a `.splice` edge), so the citation
    // re-pairs cleanly and the chain crosses the twin via an
    // `.ac_flatten` regroup step plus the member's own equation.
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const c = try tLeaf(&eg, 3);
    const xy = try tAc2(&eg, ADD, x, y);
    const a = try tLeaf(&eg, 4);
    const b = try tLeaf(&eg, 5);
    const ab = try tAc2(&eg, ADD, a, b);

    // h1: (x + y) = c
    _ = try eg.merge(
        termClassOf(&eg, xy),
        termClassOf(&eg, c),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = xy, .rhs = c } },
    );
    // h2: x = (a + b)  -> x's class denotes a same-head bag; the stored
    // {x, y} node splices to {a, b, y}.
    _ = try eg.merge(
        termClassOf(&eg, x),
        termClassOf(&eg, ab),
        .{ .pool_equation = .{ .pool_index = 1, .lhs = x, .rhs = ab } },
    );
    _ = try eg.saturate(&.{}, .{});

    const goal = try tAc2(&eg, ADD, a, try tAc2(&eg, ADD, b, y));
    const c2 = try tLeaf(&eg, 3);
    try testing.expect(eg.sameClass(
        termClassOf(&eg, goal),
        termClassOf(&eg, c2),
    ));
    const steps = (try eg.explain(&.{}, goal, c2, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try expectValidChain(&eg, goal, c2, steps);
    // The chain must regroup {a, b, y} into {(a + b), y} before citing
    // the equations; both citations appear.
    var saw_flatten = false;
    var saw_h1 = false;
    var saw_h2 = false;
    for (steps) |step| switch (step.source) {
        .ac_flatten => saw_flatten = true,
        .pool_equation => |pool_idx| {
            if (pool_idx == 0) saw_h1 = true;
            if (pool_idx == 1) saw_h2 = true;
        },
        .rule, .image => {},
    };
    try testing.expect(saw_flatten);
    try testing.expect(saw_h1);
    try testing.expect(saw_h2);
}

// --- alpha scheduler ------------------------------------------------------

const SB: u32 = 40;

fn app3(
    comptime term_id: u32,
    comptime a: TemplateExpr,
    comptime b: TemplateExpr,
    comptime c: TemplateExpr,
) TemplateExpr {
    return .{ .app = .{ .term_id = term_id, .args = &.{ a, b, c } } };
}

// rel(ALL x p, ALL y (SB x y p)) with binder 0 = x (bound), 1 = p,
// 2 = y (bound, target-only). Restriction: y must avoid p (the capture
// side condition, derived from p's absent y-dep at enrollment).
const ALPHA_RULE = Rule{
    .rule_id = 0,
    .reversed = false,
    .match_side = app2(ALL, BINDER_A, BINDER_B),
    .target_side = app2(ALL, BINDER_C, app3(SB, BINDER_A, BINDER_C, BINDER_B)),
    .num_binders = 3,
    .bound_slots = &.{ 0, 2 },
    .restrictions = &.{.{ .bound_slot = 2, .term_slot = 1 }},
    .alpha = true,
    .alpha_old_slot = 0,
    .alpha_new_slot = 2,
};

// rel(SB x a (F x), F a): reduces the substitution image the alpha fire
// mints. Binder 0 = x (bound), 1 = a.
const SB_F_RULE = Rule{
    .rule_id = 1,
    .reversed = false,
    .match_side = app3(SB, BINDER_A, BINDER_B, .{ .app = .{
        .term_id = F,
        .args = &.{BINDER_A},
    } }),
    .target_side = .{ .app = .{ .term_id = F, .args = &.{BINDER_B} } },
    .num_binders = 2,
    .bound_slots = &.{0},
};

fn alphaTestGraph(arena: std.mem.Allocator) !EGraph {
    var eg = EGraph.init(arena);
    try eg.congr_heads.put(eg.allocator, ALL, {});
    try eg.bound_masks.put(eg.allocator, ALL, 1);
    try eg.bound_masks.put(eg.allocator, SB, 1);
    return eg;
}

fn addUnary(eg: *EGraph, term_id: u32, child: Child) !EClassId {
    return eg.add(.{ .app = .{ .term_id = term_id, .children = &.{child} } });
}

test "alpha scheduler merges renamed binder instances" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());

    const x: LeafId = 1;
    const z: LeafId = 2;
    const xl = try eg.add(.{ .leaf = x });
    const zl = try eg.add(.{ .leaf = z });
    const fx = try addUnary(&eg, F, .{ .class = xl });
    const fz = try addUnary(&eg, F, .{ .class = zl });
    const all_x = try testAdd2(&eg, ALL, .{ .bound = x }, .{ .class = fx });
    const all_z = try testAdd2(&eg, ALL, .{ .bound = z }, .{ .class = fz });
    try testing.expect(!eg.sameClass(all_x, all_z));

    const rules = [_]Rule{ ALPHA_RULE, SB_F_RULE };
    const stats = try eg.saturate(&rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(stats.alpha_applied >= 1);
    try testing.expect(eg.sameClass(all_x, all_z));
}

test "alpha scheduler never merges a capturing rename" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());

    // ALL x (add x c) vs ALL c (add c c): renaming x -> c captures the
    // free c, so the dep gate refuses that direction. The reverse fire
    // (c -> x) is sound but mints ALL x ([c/x](add c c)), whose body is
    // (add x x) once reduced — a different formula. Either way the two
    // seeded instances must stay separate.
    const x: LeafId = 1;
    const c: LeafId = 2;
    const xl = try eg.add(.{ .leaf = x });
    const cl = try eg.add(.{ .leaf = c });
    const add_xc = try testAdd2(&eg, ADD, .{ .class = xl }, .{ .class = cl });
    const add_cc = try testAdd2(&eg, ADD, .{ .class = cl }, .{ .class = cl });
    const all_x = try testAdd2(&eg, ALL, .{ .bound = x }, .{ .class = add_xc });
    const all_c = try testAdd2(&eg, ALL, .{ .bound = c }, .{ .class = add_cc });

    const rules = [_]Rule{ ALPHA_RULE, SB_F_RULE };
    const stats = try eg.saturate(&rules, .{});
    _ = stats;
    try testing.expect(!eg.sameClass(all_x, all_c));
}

// rel(SB x a (ADD p q), ADD (SB x a p) (SB x a q)): distributes the
// substitution image through ADD so a fired rename over an ADD body can
// reduce to its partner. Binder 0 = x (bound), 1 = a, 2/3 = the operands.
const SB_ADD_RULE = Rule{
    .rule_id = 2,
    .reversed = false,
    .match_side = app3(SB, BINDER_A, BINDER_B, app2(ADD, BINDER_C, .{
        .binder = 3,
    })),
    .target_side = app2(
        ADD,
        app3(SB, BINDER_A, BINDER_B, BINDER_C),
        app3(SB, BINDER_A, BINDER_B, .{ .binder = 3 }),
    ),
    .num_binders = 4,
    .bound_slots = &.{0},
};

test "alpha rename memo is atom-sensitive (decoy pair cannot poison a later valid pair)" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // The decoy ALL y (add (F w) (F x)) is inserted FIRST, so the pair
    // (decoy, ALL w (add (F w) (F w))) is compared before the valid
    // pair. Walking the decoy pair's second operand compares body
    // classes (F x, F w) under y -> w — false. The valid pair
    // (ALL x (add (F x) (F x)), ALL w (add (F w) (F w))) then compares
    // the SAME class pair under x -> w, which is true; an atom-blind
    // memo key inherited the decoy's false verdict and silently killed
    // the fire. The decoy corresponds with neither instance (its free
    // x resp. free w blocks every rename), so no alternate route can
    // mask the miss.
    const x: LeafId = 1;
    const y: LeafId = 2;
    const w: LeafId = 3;
    const xl = try eg.add(.{ .leaf = x });
    const wl = try eg.add(.{ .leaf = w });
    const fx = try addUnary(&eg, F, .{ .class = xl });
    const fw = try addUnary(&eg, F, .{ .class = wl });
    const decoy_body =
        try testAdd2(&eg, ADD, .{ .class = fw }, .{ .class = fx });
    const body_x =
        try testAdd2(&eg, ADD, .{ .class = fx }, .{ .class = fx });
    const body_w =
        try testAdd2(&eg, ADD, .{ .class = fw }, .{ .class = fw });
    const decoy =
        try testAdd2(&eg, ALL, .{ .bound = y }, .{ .class = decoy_body });
    const all_x =
        try testAdd2(&eg, ALL, .{ .bound = x }, .{ .class = body_x });
    const all_w =
        try testAdd2(&eg, ALL, .{ .bound = w }, .{ .class = body_w });

    const rules = [_]Rule{ ALPHA_RULE, SB_F_RULE, SB_ADD_RULE };
    const stats = try eg.saturate(&rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(all_x, all_w));
    try testing.expect(!eg.sameClass(decoy, all_x));
    try testing.expect(!eg.sameClass(decoy, all_w));
}

test "alpha scan is incremental: an unchanged egraph re-saturates without pair comparisons" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());

    const x: LeafId = 1;
    const z: LeafId = 2;
    const xl = try eg.add(.{ .leaf = x });
    const zl = try eg.add(.{ .leaf = z });
    const fx = try addUnary(&eg, F, .{ .class = xl });
    const fz = try addUnary(&eg, F, .{ .class = zl });
    const all_x = try testAdd2(&eg, ALL, .{ .bound = x }, .{ .class = fx });
    const all_z = try testAdd2(&eg, ALL, .{ .bound = z }, .{ .class = fz });

    const rules = [_]Rule{ ALPHA_RULE, SB_F_RULE };
    const first = try eg.saturate(&rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, first.outcome);
    try testing.expect(first.alpha_pairs_compared > 0);
    try testing.expect(eg.sameClass(all_x, all_z));

    // Nothing changed: every pair verdict is answered by the settled
    // cache, so a repeat saturation compares zero pairs.
    const second = try eg.saturate(&rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, second.outcome);
    try testing.expectEqual(@as(usize, 0), second.alpha_pairs_compared);

    // A later-inserted instance is still discovered against the settled
    // population and joined — the watermark scan is not a one-shot.
    const w: LeafId = 3;
    const wl = try eg.add(.{ .leaf = w });
    const fw = try addUnary(&eg, F, .{ .class = wl });
    const all_w = try testAdd2(&eg, ALL, .{ .bound = w }, .{ .class = fw });
    const third = try eg.saturate(&rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, third.outcome);
    try testing.expect(third.alpha_pairs_compared > 0);
    try testing.expect(eg.sameClass(all_w, all_x));
}

// rel(F a, ADD a a): a head-distinct ordinary rewrite the fairness test
// below can watch make progress. Binder 0 = a.
const F_DOUBLE_RULE = Rule{
    .rule_id = 3,
    .reversed = false,
    .match_side = .{ .app = .{ .term_id = F, .args = &.{BINDER_A} } },
    .target_side = app2(ADD, BINDER_A, BINDER_A),
    .num_binders = 1,
};

test "alpha pairing draws from its own pool: ordinary rules fire under heavy alpha load" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());

    // Ordinary work, seeded FIRST so the node-ordered rule loop reaches
    // it inside its own budget: F a0 must join ADD a0 a0.
    const a0: LeafId = 100;
    const a0l = try eg.add(.{ .leaf = a0 });
    const fa0 = try addUnary(&eg, F, .{ .class = a0l });
    const add_a0 = try testAdd2(&eg, ADD, .{ .class = a0l }, .{ .class = a0l });
    try testing.expect(!eg.sameClass(fa0, add_a0));

    // Fourteen binder instances whose bodies never correspond (each pairs
    // a bound xi with a distinct free ci): the pairing scan alone
    // overruns a 40-step iteration budget every pass and never makes
    // progress. The rewrite above must fire anyway, because the alpha
    // scheduler draws from its OWN copy of the step pool.
    var i: u32 = 0;
    while (i < 14) : (i += 1) {
        const xi: LeafId = @intCast(1 + i * 2);
        const ci: LeafId = @intCast(2 + i * 2);
        const xil = try eg.add(.{ .leaf = xi });
        const cil = try eg.add(.{ .leaf = ci });
        const fxi = try addUnary(&eg, F, .{ .class = xil });
        const fci = try addUnary(&eg, F, .{ .class = cil });
        const body =
            try testAdd2(&eg, ADD, .{ .class = fxi }, .{ .class = fci });
        _ = try testAdd2(&eg, ALL, .{ .bound = xi }, .{ .class = body });
    }

    const rules = [_]Rule{ ALPHA_RULE, F_DOUBLE_RULE };
    const stats = try eg.saturate(&rules, .{ .ac_iter_step_budget = 40 });
    // The alpha pool tripped (counted like every budget trip)...
    try testing.expect(stats.ac_match_capped > 0);
    // ...and the ordinary loop still got its whole budget.
    try testing.expect(eg.sameClass(fa0, add_a0));
}

// rel(SB x a (ALL y p), ALL y (SB x a p)): pushes a substitution image
// through an inner binder — the commutation prerequisite for nested
// renames. The dep gate's distinctness half refuses x = y (where the
// substitution must instead stop at the shadowing binder), and the
// restrictions mirror the MM0 axiom's dependency rows: a regular `a`
// may be neither binder. Binder 0 = x (bound), 1 = a, 2 = y (bound),
// 3 = p.
const SB_ALL_RULE = Rule{
    .rule_id = 4,
    .reversed = false,
    .match_side = app3(SB, BINDER_A, BINDER_B, app2(ALL, BINDER_C, .{
        .binder = 3,
    })),
    .target_side = app2(ALL, BINDER_C, app3(SB, BINDER_A, BINDER_B, .{
        .binder = 3,
    })),
    .num_binders = 4,
    .bound_slots = &.{ 0, 2 },
    .restrictions = &.{
        .{ .bound_slot = 0, .term_slot = 1 },
        .{ .bound_slot = 2, .term_slot = 1 },
    },
};

// rel(SB x a p, p) for x-avoiding p: erases a vacuous substitution.
// Binder 0 = x (bound), 1 = a, 2 = p; the restriction row IS the rule
// (without it every substitution image would collapse unconditionally).
const SB_CONST_RULE = Rule{
    .rule_id = 5,
    .reversed = false,
    .match_side = app3(SB, BINDER_A, BINDER_B, BINDER_C),
    .target_side = BINDER_C,
    .num_binders = 3,
    .bound_slots = &.{0},
    .restrictions = &.{.{ .bound_slot = 0, .term_slot = 2 }},
};

const nested_alpha_rules = [_]Rule{
    ALPHA_RULE, SB_F_RULE, SB_ADD_RULE, SB_ALL_RULE, SB_CONST_RULE,
};

/// ALL a (ALL b (ADD (F a) (F b))): the standard two-level nested body,
/// referencing the outer and the inner binder side by side.
fn addNestedPair(eg: *EGraph, outer: LeafId, inner: LeafId) !EClassId {
    const ol = try eg.add(.{ .leaf = outer });
    const il = try eg.add(.{ .leaf = inner });
    const fo = try addUnary(eg, F, .{ .class = ol });
    const fi = try addUnary(eg, F, .{ .class = il });
    const body = try testAdd2(eg, ADD, .{ .class = fo }, .{ .class = fi });
    const in_all = try testAdd2(eg, ALL, .{ .bound = inner }, .{
        .class = body,
    });
    return testAdd2(eg, ALL, .{ .bound = outer }, .{ .class = in_all });
}

test "alpha comparator renames two nested binders outside-in" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // ALL x (ALL y (ADD (F x) (F y))) vs ALL z (ALL w (ADD (F z) (F w))):
    // the body references BOTH binders, so no single rename closes the
    // pair. The comparator accepts it under the environment [x→z, y→w];
    // only the OUTER lemma instance fires, commutation pushes the image
    // through the inner binder, and a later pass pairs the materialized
    // ALL y (ADD (F z) (F y)) with ALL w (ADD (F z) (F w)) as an
    // ordinary depth-one candidate.
    const lhs = try addNestedPair(&eg, 1, 2);
    const rhs = try addNestedPair(&eg, 3, 4);
    try testing.expect(!eg.sameClass(lhs, rhs));

    const stats = try eg.saturate(&nested_alpha_rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(stats.alpha_applied >= 2);
    try testing.expect(eg.sameClass(lhs, rhs));
}

test "alpha nested rename stalls soundly without commutation" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // Same pair, but no SB_ALL_RULE enrolled: the outer fire's image
    // cannot cross the inner binder, so the classes never merge —
    // sound, incomplete, exactly the documented theory-prerequisite
    // failure mode. The filter itself stays exact.
    const lhs = try addNestedPair(&eg, 1, 2);
    const rhs = try addNestedPair(&eg, 3, 4);

    const rules = [_]Rule{ ALPHA_RULE, SB_F_RULE, SB_ADD_RULE, SB_CONST_RULE };
    const stats = try eg.saturate(&rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expectEqual(@as(usize, 0), stats.alpha_filter_skips);
    try testing.expect(!eg.sameClass(lhs, rhs));
}

test "alpha comparator iterates three nested binders outside-in" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // ALL a (ALL b (ALL c (ADD (F a) (ADD (F b) (F c))))) against its
    // full u/v/t renaming: three environment entries in the comparator,
    // three separate outside-in firings in the schedule.
    const build = struct {
        fn go(g: *EGraph, a: LeafId, b: LeafId, c: LeafId) !EClassId {
            const al = try g.add(.{ .leaf = a });
            const bl = try g.add(.{ .leaf = b });
            const cl = try g.add(.{ .leaf = c });
            const fa = try addUnary(g, F, .{ .class = al });
            const fb = try addUnary(g, F, .{ .class = bl });
            const fc = try addUnary(g, F, .{ .class = cl });
            const bc = try testAdd2(g, ADD, .{ .class = fb }, .{ .class = fc });
            const body = try testAdd2(g, ADD, .{ .class = fa }, .{ .class = bc });
            const all_c = try testAdd2(g, ALL, .{ .bound = c }, .{ .class = body });
            const all_b = try testAdd2(g, ALL, .{ .bound = b }, .{ .class = all_c });
            return testAdd2(g, ALL, .{ .bound = a }, .{ .class = all_b });
        }
    };
    const lhs = try build.go(&eg, 1, 2, 3);
    const rhs = try build.go(&eg, 4, 5, 6);

    const stats = try eg.saturate(&nested_alpha_rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(stats.alpha_applied >= 3);
    try testing.expect(eg.sameClass(lhs, rhs));
}

test "alpha nested rename never captures a free atom" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // ALL x (ALL y (ADD (F y) (F c))) vs ALL z (ALL c (ADD (F c) (F c))):
    // renaming the INNER binder y to the free atom c would capture the
    // body's free c. The comparator may pass the pair (its equal-class
    // rule deliberately ignores capture), but the dep gate must refuse
    // the capturing fire, and the reverse fire's image reduces to a
    // different body — either way the classes stay separate.
    const x: LeafId = 1;
    const y: LeafId = 2;
    const z: LeafId = 3;
    const c: LeafId = 4;
    const cl = try eg.add(.{ .leaf = c });
    const fc = try addUnary(&eg, F, .{ .class = cl });
    const yl = try eg.add(.{ .leaf = y });
    const fy = try addUnary(&eg, F, .{ .class = yl });
    const lhs_body = try testAdd2(&eg, ADD, .{ .class = fy }, .{ .class = fc });
    const lhs_in = try testAdd2(&eg, ALL, .{ .bound = y }, .{ .class = lhs_body });
    const lhs = try testAdd2(&eg, ALL, .{ .bound = x }, .{ .class = lhs_in });
    const rhs_body = try testAdd2(&eg, ADD, .{ .class = fc }, .{ .class = fc });
    const rhs_in = try testAdd2(&eg, ALL, .{ .bound = c }, .{ .class = rhs_body });
    const rhs = try testAdd2(&eg, ALL, .{ .bound = z }, .{ .class = rhs_in });

    const stats = try eg.saturate(&nested_alpha_rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(!eg.sameClass(lhs, rhs));
    try testing.expect(!eg.sameClass(lhs_in, rhs_in));
}

test "alpha comparator scopes shadowed rebindings lexically" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());

    // ALL x (ALL x (F x)): the inner binding of x shadows the outer.
    const x: LeafId = 1;
    const z: LeafId = 2;
    const w: LeafId = 3;
    const xl = try eg.add(.{ .leaf = x });
    const fx = try addUnary(&eg, F, .{ .class = xl });
    const shadow_in = try testAdd2(&eg, ALL, .{ .bound = x }, .{ .class = fx });
    const shadow = try testAdd2(&eg, ALL, .{ .bound = x }, .{ .class = shadow_in });

    // Renaming only the OUTER binder is vacuous (the body avoids it once
    // the inner rebinding shadows): the identity entry pushed for the
    // inner pair (x→x) must shadow the outer (x→z) in the equal-class
    // rule, or the comparator wrongly refuses.
    const rhs_same = try testAdd2(&eg, ALL, .{ .bound = z }, .{
        .class = shadow_in,
    });
    // The fully renamed partner ALL z (ALL w (F w)) closes through a
    // vacuous outer image (SB_CONST) plus an ordinary inner fire.
    const wl = try eg.add(.{ .leaf = w });
    const fw = try addUnary(&eg, F, .{ .class = wl });
    const rhs_in = try testAdd2(&eg, ALL, .{ .bound = w }, .{ .class = fw });
    const rhs_full = try testAdd2(&eg, ALL, .{ .bound = z }, .{ .class = rhs_in });

    const stats = try eg.saturate(&nested_alpha_rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(shadow, rhs_same));
    try testing.expect(eg.sameClass(shadow, rhs_full));
}

test "alpha comparator refuses an aliased rename into a shadowing binder" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try alphaTestGraph(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});

    // ALL x (ALL y (ADD (F x) (F y))) vs ALL z (ALL z (ADD (F z) (F z))):
    // mapping both binders to the same atom z is not a renaming — on the
    // right, the inner z shadows the outer, so F z twice reads both
    // occurrences as the INNER binder while the left body references
    // both. The environment's one-sided triggers must refuse x→z once
    // the inner entry y→z claims z.
    const lhs = try addNestedPair(&eg, 1, 2);
    const z: LeafId = 3;
    const zl = try eg.add(.{ .leaf = z });
    const fz = try addUnary(&eg, F, .{ .class = zl });
    const rhs_body = try testAdd2(&eg, ADD, .{ .class = fz }, .{ .class = fz });
    const rhs_in = try testAdd2(&eg, ALL, .{ .bound = z }, .{ .class = rhs_body });
    const rhs = try testAdd2(&eg, ALL, .{ .bound = z }, .{ .class = rhs_in });

    const stats = try eg.saturate(&nested_alpha_rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(!eg.sameClass(lhs, rhs));
}

// rel(H (F a) b, b): an ordinary projection whose match side nests a
// structured subpattern. Binder 0 = a, 1 = b.
const H: u32 = 41;
const H_PROJ_RULE = Rule{
    .rule_id = 6,
    .reversed = false,
    .match_side = app2(H, .{ .app = .{
        .term_id = F,
        .args = &.{BINDER_A},
    } }, BINDER_B),
    .target_side = BINDER_B,
    .num_binders = 2,
};

test "cycle guard still matches finite members of a self-containing class" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());

    // A pool-style union can merge a term with its own subterm:
    // H (F x) y ~ F x leaves the merged class holding an H node built
    // over the class itself. Matching H (F a) b anchors on that H node
    // and descends into the anchor's own class for the F subpattern —
    // the cycle guard must not refuse the whole descent, because the
    // pre-existing F x member is finite and matches legitimately (the
    // age filter only skips members minted after the anchor node).
    const xl = try eg.add(.{ .leaf = 1 });
    const yl = try eg.add(.{ .leaf = 2 });
    const fx = try addUnary(&eg, F, .{ .class = xl });
    const h = try testAdd2(&eg, H, .{ .class = fx }, .{ .class = yl });
    try testing.expect(!eg.sameClass(h, yl));
    _ = try eg.merge(h, fx, .{ .congruence = .{ .left = 0, .right = 1 } });
    _ = try eg.rebuild();

    const rules = [_]Rule{H_PROJ_RULE};
    const stats = try eg.saturate(&rules, .{});
    try testing.expectEqual(SaturateOutcome.saturated, stats.outcome);
    try testing.expect(eg.sameClass(fx, yl));
}

// ---------------------------------------------------------------------
// Conditional rules (premises discharged at match time; #237).

/// Unary predicate / function heads for the conditional-rule tests.
const P: u32 = 4;
const G: u32 = 5;
const EQ: u32 = 6;

fn app1(comptime term_id: u32, comptime a: TemplateExpr) TemplateExpr {
    return .{ .app = .{ .term_id = term_id, .args = &.{a} } };
}

fn tApp1(eg: *EGraph, term_id: u32, a: *const Term) !*const Term {
    const shape = ENode{ .app = .{ .term_id = term_id, .children = &.{
        .{ .class = termClassOf(eg, a) },
    } } };
    _ = try eg.add(shape);
    const node = (try eg.lookupNode(shape)).?;
    const children = try eg.allocator.alloc(?*const Term, 1);
    children[0] = a;
    const term = try eg.allocator.create(Term);
    term.* = .{ .node = node, .children = children };
    return term;
}

// f(a) ~ a  if  P(a)
const COND_FACT = [_]Rule{.{
    .rule_id = 200,
    .reversed = false,
    .match_side = app1(F, BINDER_A),
    .target_side = BINDER_A,
    .num_binders = 1,
    .premises = &.{.{ .template = app1(P, BINDER_A), .kind = .fact }},
}};

// g(a) ~ a  if  eq(f(a), a)
const COND_EQUATION = [_]Rule{.{
    .rule_id = 201,
    .reversed = false,
    .match_side = app1(G, BINDER_A),
    .target_side = BINDER_A,
    .num_binders = 1,
    .premises = &.{.{
        .template = app2(EQ, app1(F, BINDER_A), BINDER_A),
        .kind = .equation,
    }},
}};

test "conditional rule defers until its fact premise is proven, then fires" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, P, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const fy = try tApp1(&eg, F, y);
    const px = try tApp1(&eg, P, x);

    // No fact anywhere: the match is deferred (not consumed) and
    // saturation still reaches a fixpoint — a permanently deferred
    // match is not a budget event.
    const first = try eg.saturate(&COND_FACT, .{});
    try testing.expectEqual(SaturateOutcome.saturated, first.outcome);
    try testing.expectEqual(@as(usize, 0), first.unions_applied);
    try testing.expect(first.premise_deferred > 0);
    try testing.expect(!eg.sameClass(termClassOf(&eg, fy), termClassOf(&eg, y)));
    // The premise instance P(y) was materialized so congruence can
    // reach it later.
    const py_shape = ENode{ .app = .{ .term_id = P, .children = &.{
        .{ .class = termClassOf(&eg, y) },
    } } };
    try testing.expect((try eg.lookupNode(py_shape)) != null);

    // Seed P(x) as a pool fact and union x ~ y: rebuild merges P(y)
    // into the proven class, and the deferred match fires.
    try eg.addFact(px, 7);
    _ = try eg.merge(
        termClassOf(&eg, x),
        termClassOf(&eg, y),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = x, .rhs = y } },
    );
    const second = try eg.saturate(&COND_FACT, .{});
    try testing.expectEqual(SaturateOutcome.saturated, second.outcome);
    try testing.expectEqual(@as(usize, 1), second.unions_applied);
    try testing.expect(eg.sameClass(termClassOf(&eg, fy), termClassOf(&eg, y)));

    // The step carries the premise proof: the fact P(x) converts to the
    // instance P(y) by the pool equation at the argument position.
    const steps = (try eg.explain(&COND_FACT, fy, y, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expectEqual(@as(u32, 200), steps[0].source.rule);
    try testing.expectEqual(@as(usize, 1), steps[0].premises.len);
    const premise = steps[0].premises[0];
    try testing.expectEqual(Rule.Premise.Kind.fact, premise.kind);
    try testing.expectEqual(@as(u32, 7), premise.pool_index);
    try testing.expectEqual(@as(usize, 1), premise.steps.len);
    try testing.expectEqual(@as(u32, 0), premise.steps[0].source.pool_equation);
    try testing.expectEqual(@as(usize, 1), premise.steps[0].position.len);
    try expectValidChain(&eg, premise.from, premise.to, premise.steps);
    try expectValidChain(&eg, fy, y, steps);
}

test "conditional rule discharges an equational premise by class equality" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());

    const x = try tLeaf(&eg, 1);
    const fx = try tApp1(&eg, F, x);
    const gx = try tApp1(&eg, G, x);

    const first = try eg.saturate(&COND_EQUATION, .{});
    try testing.expectEqual(SaturateOutcome.saturated, first.outcome);
    try testing.expectEqual(@as(usize, 0), first.unions_applied);
    try testing.expect(first.premise_deferred > 0);

    // f(x) ~ x from the pool licenses g(x) ~ x. No fact seeding is
    // involved: the premise is a relation statement, discharged by the
    // union alone.
    _ = try eg.merge(
        termClassOf(&eg, fx),
        termClassOf(&eg, x),
        .{ .pool_equation = .{ .pool_index = 4, .lhs = fx, .rhs = x } },
    );
    const second = try eg.saturate(&COND_EQUATION, .{});
    try testing.expectEqual(SaturateOutcome.saturated, second.outcome);
    try testing.expectEqual(@as(usize, 1), second.unions_applied);
    try testing.expect(eg.sameClass(termClassOf(&eg, gx), termClassOf(&eg, x)));

    const steps = (try eg.explain(&COND_EQUATION, gx, x, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expectEqual(@as(usize, 1), steps[0].premises.len);
    const premise = steps[0].premises[0];
    try testing.expectEqual(Rule.Premise.Kind.equation, premise.kind);
    try testing.expectEqual(@as(usize, 1), premise.steps.len);
    try testing.expectEqual(@as(u32, 4), premise.steps[0].source.pool_equation);
    try testing.expectEqual(@as(usize, 0), premise.steps[0].position.len);
    try expectValidChain(&eg, premise.from, premise.to, premise.steps);
}

test "premise explanation is age-bounded: never through a younger route" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, P, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const z = try tLeaf(&eg, 3);
    const px = try tApp1(&eg, P, x);
    const pz = try tApp1(&eg, P, z);
    const fz = try tApp1(&eg, F, z);
    try eg.addFact(px, 7);

    // x ~ y ~ z through two pool equations (ages 0 and 1); rebuild
    // merges P(z) into P(x)'s proven class.
    _ = try eg.merge(
        termClassOf(&eg, x),
        termClassOf(&eg, y),
        .{ .pool_equation = .{ .pool_index = 1, .lhs = x, .rhs = y } },
    );
    _ = try eg.merge(
        termClassOf(&eg, y),
        termClassOf(&eg, z),
        .{ .pool_equation = .{ .pool_index = 2, .lhs = y, .rhs = z } },
    );
    _ = try eg.saturate(&.{}, .{});
    try testing.expectEqual(px.node, eg.provenNode(termClassOf(&eg, pz)).?);

    // Fire the conditional rule by hand, exactly as the apply path
    // records it: P(z) discharged through the class, dated now.
    const fired_at = eg.clock;
    const subst = [_]?Child{.{ .class = termClassOf(&eg, z) }};
    try testing.expect(try eg.merge(
        termClassOf(&eg, fz),
        termClassOf(&eg, z),
        .{ .rule = .{
            .rule_slot = 0,
            .from_node = fz.node,
            .to_node = z.node,
            .subst = &subst,
            .premises = &.{.{ .fact = .{
                .premise_node = pz.node,
                .fact_node = px.node,
            } }},
            .fired_at = fired_at,
        } },
    ));
    // A younger shortcut: a direct x ~ z pool equation recorded AFTER
    // the firing (a no-op union, kept as an alternate route edge).
    try testing.expect(!try eg.merge(
        termClassOf(&eg, x),
        termClassOf(&eg, z),
        .{ .pool_equation = .{ .pool_index = 3, .lhs = x, .rhs = z } },
    ));

    // Unbounded, the shortcut IS the preferred route from x to z...
    const direct = (try eg.explain(&COND_FACT, x, z, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), direct.len);
    try testing.expectEqual(@as(u32, 3), direct[0].source.pool_equation);

    // ...but the premise proof inside the rule step may only use edges
    // older than the firing: P(x) -> P(z) goes x ~ y ~ z.
    const steps = (try eg.explain(&COND_FACT, fz, z, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expectEqual(@as(usize, 1), steps[0].premises.len);
    const premise = steps[0].premises[0];
    try testing.expectEqual(@as(usize, 2), premise.steps.len);
    for (premise.steps) |step| {
        const idx = step.source.pool_equation;
        try testing.expect(idx == 1 or idx == 2);
    }
    try expectValidChain(&eg, premise.from, premise.to, premise.steps);
}

// --- intern-time splice twins ---------------------------------------------

const MUL_T: u32 = 42;

/// A term over a bag node, children in the node's member order (sorted by
/// class root).
fn bagTerm(
    eg: *EGraph,
    node: egraph.ENodeId,
    members: []const *const Term,
) !*const Term {
    const sorted = try eg.allocator.dupe(*const Term, members);
    std.mem.sort(*const Term, sorted, eg, termClassLess);
    const children = try eg.allocator.alloc(?*const Term, sorted.len);
    for (sorted, 0..) |member, idx| children[idx] = member;
    const term = try eg.allocator.create(Term);
    term.* = .{ .node = node, .children = children };
    return term;
}

/// The two terms explain into each other by AC re-trees alone.
fn expectAcRetree(eg: *EGraph, from: *const Term, to: *const Term) !void {
    const steps = (try eg.explain(&.{}, from, to, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try expectValidChain(eg, from, to, steps);
    try testing.expect(steps.len != 0);
    for (steps) |step| try testing.expect(step.source == .ac_flatten);
}

test "intern-time splice keeps the nested view only where a member class carries other structure" {
    // A member class that denotes only same-head bags is fully represented
    // by its members: a pure AC regrouping interns to the one flat bag.
    // A member class that ALSO holds a leaf, an application, or a bag of
    // another head loses that view under the flat form, so the nested
    // node (members as given) is kept beside its flat twin — one class,
    // linked by a splice edge the explanation crosses as a pure AC
    // re-tree, the shape rebuild gives later acquisitions.
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, MUL_T, {});
    try eg.ac_heads.put(eg.allocator, MUL_T, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const z = try tLeaf(&eg, 3);
    const a = try tLeaf(&eg, 4);
    const b = try tLeaf(&eg, 5);

    // Pure regrouping: (x + y) + z is the one node {x, y, z}.
    const xy = try tAc2(&eg, ADD, x, y);
    const pure_before = eg.eNodeCount();
    _ = try tAc2(&eg, ADD, xy, z);
    try testing.expectEqual(pure_before + 1, eg.eNodeCount());

    // x * y = a + b: the product's class also denotes a sum.
    const xy_mul = try tAc2(&eg, MUL_T, x, y);
    const ab = try tAc2(&eg, ADD, a, b);
    _ = try eg.merge(
        termClassOf(&eg, xy_mul),
        termClassOf(&eg, ab),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = xy_mul, .rhs = ab } },
    );
    _ = try eg.saturate(&.{}, .{});

    // (x * y) * z: the flat product {x, y, z} dissolves the sum the
    // factor class holds, so both views are kept.
    const mixed_before = eg.eNodeCount();
    const nested_shape = ENode{ .app = .{ .term_id = MUL_T, .children = &.{
        .{ .class = termClassOf(&eg, xy_mul) },
        .{ .class = termClassOf(&eg, z) },
    } } };
    const class = try eg.add(nested_shape);
    try testing.expectEqual(mixed_before + 2, eg.eNodeCount());
    const nested_id = (try eg.lookupNode(nested_shape)).?;
    const flat_shape = ENode{ .bag = .{ .term_id = MUL_T, .members = &.{
        termClassOf(&eg, x),
        termClassOf(&eg, y),
        termClassOf(&eg, z),
    } } };
    const flat_id = (try eg.lookupNode(flat_shape)).?;
    try testing.expect(nested_id != flat_id);
    try testing.expectEqual(
        @as(usize, 2),
        eg.nodes.items[nested_id].node.bag.members.len,
    );
    try testing.expectEqual(
        @as(usize, 3),
        eg.nodes.items[flat_id].node.bag.members.len,
    );
    try testing.expect(eg.sameClass(class, eg.nodes.items[flat_id].class));
    // Re-interning either view is a memo hit.
    _ = try eg.add(nested_shape);
    _ = try eg.add(flat_shape);
    try testing.expectEqual(mixed_before + 2, eg.eNodeCount());

    // The views explain into each other across the intern-time splice
    // edge, in both directions.
    const nested_term = try bagTerm(&eg, nested_id, &.{ xy_mul, z });
    const flat_term = try bagTerm(&eg, flat_id, &.{ x, y, z });
    try expectAcRetree(&eg, nested_term, flat_term);
    try expectAcRetree(&eg, flat_term, nested_term);

    // Between rebuilds the splice index still lists a class a union just
    // gave a leaf; the leaf view is exactly what the flat form would
    // dissolve, so the nested node is kept there too ...
    const c = try tLeaf(&eg, 6);
    const w = try tLeaf(&eg, 7);
    _ = try eg.merge(
        termClassOf(&eg, c),
        termClassOf(&eg, xy),
        .{ .pool_equation = .{ .pool_index = 1, .lhs = c, .rhs = xy } },
    );
    const stale_before = eg.eNodeCount();
    _ = try tAc2(&eg, ADD, xy, w);
    try testing.expectEqual(stale_before + 2, eg.eNodeCount());
    // ... and once the rebuild exempts the class from splicing (atomic
    // representative), the nested shape is the canonical one.
    _ = try eg.saturate(&.{}, .{});
    const v = try tLeaf(&eg, 8);
    const exempt_before = eg.eNodeCount();
    _ = try tAc2(&eg, ADD, xy, v);
    try testing.expectEqual(exempt_before + 1, eg.eNodeCount());
}

// --- sub-bag claims -----------------------------------------------------

const NEG_T: u32 = 43;
const Z_T: u32 = 44;

test "sub-bag claim: a structured pattern member folds a rewritten sub-sum back into one member" {
    // add(a, neg(a)) ~ z(a) over the flat sum {x, y, w, v} after the pool
    // union x + y = neg(w). The sum was seeded before the union, so `x + y`
    // is two of its members and `neg(a)` has no member to match: the
    // class of `x + y` holds `neg(w)`, which the flat member list
    // dissolved. The structured member claims the {x, y} sub-bag, the
    // union anchors on the regrouped twin {(x + y), w, v}, and the
    // explanation crosses the twin as a pure AC re-tree before the rule.
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, NEG_T, {});
    try eg.congr_heads.put(eg.allocator, Z_T, {});

    const cancel = [_]Rule{.{
        .rule_id = 246,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, app1(NEG_T, BINDER_A)),
        .target_side = app1(Z_T, BINDER_A),
        .num_binders = 1,
    }};

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const w = try tLeaf(&eg, 3);
    const v = try tLeaf(&eg, 4);
    const xy = try tAc2(&eg, ADD, x, y);
    const sum = try tAc2(&eg, ADD, try tAc2(&eg, ADD, xy, w), v);
    try testing.expectEqual(
        @as(usize, 4),
        eg.nodes.items[sum.node].node.bag.members.len,
    );

    // Nothing to claim yet: the sub-sum's class holds only its own bag.
    const before_union = eg.eNodeCount();
    var stats = try eg.saturate(&cancel, .{});
    try testing.expectEqual(@as(usize, 0), stats.unions_applied);
    try testing.expectEqual(before_union, eg.eNodeCount());

    const neg_w = try tApp1(&eg, NEG_T, w);
    _ = try eg.merge(
        termClassOf(&eg, xy),
        termClassOf(&eg, neg_w),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = xy, .rhs = neg_w } },
    );
    stats = try eg.saturate(&cancel, .{});
    try testing.expect(stats.subbag_applied >= 1);
    const target = try tAc2(&eg, ADD, try tApp1(&eg, Z_T, w), v);
    try testing.expect(eg.sameClass(termClassOf(&eg, sum), termClassOf(&eg, target)));

    // The regrouped twin sits in the sum's class with the sub-sum as ONE
    // member.
    const twin_shape = ENode{ .bag = .{ .term_id = ADD, .members = &.{
        termClassOf(&eg, xy),
        termClassOf(&eg, w),
        termClassOf(&eg, v),
    } } };
    const twin = (try eg.lookupNode(twin_shape)).?;
    try testing.expect(twin != sum.node);
    try testing.expectEqual(@as(usize, 3), eg.nodes.items[twin].node.bag.members.len);
    try testing.expect(eg.sameClass(termClassOf(&eg, sum), eg.nodes.items[twin].class));

    // Flat seed -> AC re-tree onto the twin -> the rule; replays exactly.
    const steps = (try eg.explain(&cancel, sum, target, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try expectValidChain(&eg, sum, target, steps);
    var saw_retree = false;
    var saw_rule = false;
    for (steps) |step| switch (step.source) {
        .ac_flatten => saw_retree = true,
        .rule => |id| if (id == 246) {
            saw_rule = true;
        },
        else => {},
    };
    try testing.expect(saw_retree);
    try testing.expect(saw_rule);
}

// --- fold sinks and twins -------------------------------------------------

const ZERO_T: u32 = 45;
const ZERO = TemplateExpr{ .app = .{ .term_id = ZERO_T, .args = &.{} } };

fn tApp0(eg: *EGraph, term_id: u32) !*const Term {
    const shape = ENode{ .app = .{ .term_id = term_id, .children = &.{} } };
    _ = try eg.add(shape);
    const node = (try eg.lookupNode(shape)).?;
    const term = try eg.allocator.create(Term);
    term.* = .{ .node = node, .children = &.{} };
    return term;
}

// add(a, neg(a)) ~ zero and add(a, zero) ~ a as `@compute` folds.
const CANCEL_FOLDS = [_]Rule{
    .{
        .rule_id = 244,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, ZERO),
        .target_side = BINDER_A,
        .num_binders = 1,
        .compute = true,
    },
    .{
        .rule_id = 245,
        .reversed = false,
        .match_side = app2(ADD, BINDER_A, app1(NEG_T, BINDER_A)),
        .target_side = ZERO,
        .num_binders = 1,
        .compute = true,
    },
};

fn cancelGraph(arena: std.mem.Allocator) !EGraph {
    var eg = EGraph.init(arena);
    try eg.congr_heads.put(eg.allocator, ADD, {});
    try eg.ac_heads.put(eg.allocator, ADD, {});
    try eg.congr_heads.put(eg.allocator, NEG_T, {});
    try eg.congr_heads.put(eg.allocator, ZERO_T, {});
    return eg;
}

const CapRun = struct { outcome: SaturateOutcome, nodes: usize, capped: usize };

/// Saturates `a + b` (no redex, so its fold scan is recorded as quiet),
/// then adds `p + q + 0`, whose fold match would build the sub-sum
/// `p + q`, and saturates again with the node cap already exceeded.
fn foldScanOverCap(arena: std.mem.Allocator, forget_scans: bool) !CapRun {
    var eg = try cancelGraph(arena);
    _ = try tAc2(&eg, ADD, try tLeaf(&eg, 1), try tLeaf(&eg, 2));
    const p = termClassOf(&eg, try tLeaf(&eg, 3));
    const q = termClassOf(&eg, try tLeaf(&eg, 4));
    const zero = termClassOf(&eg, try tApp0(&eg, ZERO_T));
    const first = try eg.saturate(&CANCEL_FOLDS, .{});
    try testing.expectEqual(SaturateOutcome.saturated, first.outcome);
    const cap = eg.nodes.items.len;
    _ = try eg.add(.{ .bag = .{ .term_id = ADD, .members = &.{ p, q, zero } } });
    if (forget_scans) @memset(eg.scans.quiet.items, null);
    const second = try eg.saturate(&CANCEL_FOLDS, .{ .max_nodes = cap });
    return .{
        .outcome = second.outcome,
        .nodes = eg.nodes.items.len,
        .capped = second.ac_match_capped,
    };
}

test "a fold scan replayed over a graph already past the node cap stops where a rerun would" {
    // Rerun, the scan of `a + b` is the first compute call and stops the
    // fold capped; replayed, it must stop there too, before `p + q + 0`
    // builds its sub-sum.
    var rerun_arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer rerun_arena.deinit();
    var replay_arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer replay_arena.deinit();
    const rerun = try foldScanOverCap(rerun_arena.allocator(), true);
    const replay = try foldScanOverCap(replay_arena.allocator(), false);
    try testing.expectEqual(SaturateOutcome.node_capped, rerun.outcome);
    try testing.expectEqual(rerun, replay);
}

// Cancellation folds plus a general rule (`--a = a`), for driving fold
// rounds and the general collect loop together.
const CANCEL_AND_NEGNEG = CANCEL_FOLDS ++ [_]Rule{.{
    .rule_id = 247,
    .reversed = false,
    .match_side = app1(NEG_T, app1(NEG_T, BINDER_A)),
    .target_side = BINDER_A,
    .num_binders = 1,
}};

const CascadeStep = struct {
    outcome: SaturateOutcome,
    iterations: usize,
    unions_applied: usize,
    fold_applied: usize,
    ac_match_capped: usize,
    nodes: usize,
    unions: usize,
};

/// Saturates a cancellation cascade one iteration per call, as the
/// driver does, checking the kept structures after every call. With
/// `forget_scans` every recorded scan is dropped before each call, so
/// every scan runs for real: the steps must come out the same either way.
fn cancellationCascade(arena: std.mem.Allocator, forget_scans: bool) ![10]CascadeStep {
    var eg = try cancelGraph(arena);
    const a = try tLeaf(&eg, 1);
    const b = try tLeaf(&eg, 2);
    const c = try tLeaf(&eg, 3);
    const d = try tLeaf(&eg, 4);
    const x = try tLeaf(&eg, 5);
    const y = try tLeaf(&eg, 6);
    const p = try tLeaf(&eg, 7);
    const q = try tLeaf(&eg, 8);
    // a + -a + b + -b + c cancels over several rounds (one fire per
    // class per round).
    const s1 = try tAc2(&eg, ADD, try tAc2(&eg, ADD, a, try tApp1(&eg, NEG_T, a)), try tAc2(&eg, ADD, try tAc2(&eg, ADD, b, try tApp1(&eg, NEG_T, b)), c));
    // c + d, with c = x + -x: a splice twin that cancels.
    _ = try tAc2(&eg, ADD, c, d);
    const xx = try tAc2(&eg, ADD, x, try tApp1(&eg, NEG_T, x));
    _ = try eg.merge(termClassOf(&eg, c), termClassOf(&eg, xx), .{ .pool_equation = .{ .pool_index = 0, .lhs = c, .rhs = xx } });
    // --y + y for the general rule; p = y + q and q = d + p, a cycle.
    _ = try tAc2(&eg, ADD, try tApp1(&eg, NEG_T, try tApp1(&eg, NEG_T, y)), y);
    const yq = try tAc2(&eg, ADD, y, q);
    const dp = try tAc2(&eg, ADD, d, p);
    _ = try eg.merge(termClassOf(&eg, p), termClassOf(&eg, yq), .{ .pool_equation = .{ .pool_index = 1, .lhs = p, .rhs = yq } });
    _ = try eg.merge(termClassOf(&eg, q), termClassOf(&eg, dp), .{ .pool_equation = .{ .pool_index = 2, .lhs = q, .rhs = dp } });
    _ = s1;
    // e + w has no redex until w joins -e's class between two calls: its
    // recorded scan must then run again (no other node holds e and -e, so
    // only its own fold finds the cancellation).
    const e = try tLeaf(&eg, 10);
    const w = try tLeaf(&eg, 9);
    _ = try tAc2(&eg, ADD, e, w);
    const neg_e = try tApp1(&eg, NEG_T, e);

    var steps: [10]CascadeStep = undefined;
    for (&steps, 0..) |*step, i| {
        if (i == 3) _ = try eg.merge(termClassOf(&eg, w), termClassOf(&eg, neg_e), .{ .pool_equation = .{ .pool_index = 3, .lhs = w, .rhs = neg_e } });
        if (forget_scans) {
            @memset(eg.scans.quiet.items, null);
            @memset(eg.scans.quiet_collect.items, null);
        }
        const stats = try eg.saturate(&CANCEL_AND_NEGNEG, .{ .max_iterations = 1 });
        try eg.expectIncrementalMatchesFull();
        step.* = .{
            .outcome = stats.outcome,
            .iterations = stats.iterations,
            .unions_applied = stats.unions_applied,
            .fold_applied = stats.fold_applied,
            .ac_match_capped = stats.ac_match_capped,
            .nodes = eg.nodes.items.len,
            .unions = eg.unions.items.len,
        };
    }
    return steps;
}

test "a saturation that replays recorded scans takes the same steps as one that reruns them" {
    var rerun_arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer rerun_arena.deinit();
    var replay_arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer replay_arena.deinit();
    const rerun = try cancellationCascade(rerun_arena.allocator(), true);
    const replay = try cancellationCascade(replay_arena.allocator(), false);
    // The cascade does fold, so the comparison is not vacuous.
    var folds: usize = 0;
    for (rerun) |step| folds += step.fold_applied;
    try testing.expect(folds >= 3);
    // ...and the union between calls reopens the recorded `e + w`.
    try testing.expect(rerun[3].fold_applied != 0);
    for (rerun, replay) |want, got| try testing.expectEqual(want, got);
}

test "a splice twin shares its node's fold ledger entry" {
    // `c + t + -t` is seeded before the pool union c = a + b, so rebuild
    // mints its flat twin {a, b, t, -t}. Both hold the redex `t + -t`;
    // they are one redex in two groupings, and only the node fires it.
    // With a ledger entry per NODE the twin fired its own copy — in a
    // different pair order, since the expansion re-sorts the members —
    // and every intermediate of a cancellation cascade spawned a second
    // chain that was twinned in turn (#244).
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try cancelGraph(arena_state.allocator());

    const a = try tLeaf(&eg, 1);
    const b = try tLeaf(&eg, 2);
    const c = try tLeaf(&eg, 3);
    const t = try tLeaf(&eg, 4);
    const sum = try tAc2(&eg, ADD, try tAc2(&eg, ADD, c, t), try tApp1(&eg, NEG_T, t));
    const ab = try tAc2(&eg, ADD, a, b);
    _ = try eg.merge(
        termClassOf(&eg, c),
        termClassOf(&eg, ab),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = c, .rhs = ab } },
    );
    _ = try eg.rebuild();
    const twin_shape = ENode{ .bag = .{ .term_id = ADD, .members = &.{
        termClassOf(&eg, a),
        termClassOf(&eg, b),
        termClassOf(&eg, t),
        termClassOf(&eg, try tApp1(&eg, NEG_T, t)),
    } } };
    const twin = (try eg.lookupNode(twin_shape)).?;
    try testing.expect(twin != sum.node);
    try testing.expectEqual(sum.node, eg.twin_of.get(twin).?);

    const stats = try eg.saturate(&CANCEL_FOLDS, .{});
    try testing.expect(eg.sameClass(termClassOf(&eg, sum), termClassOf(&eg, c)));
    // add_neg on the node, then add_zero on its result — and nothing on
    // the twin.
    try testing.expectEqual(@as(usize, 2), stats.fold_applied);
    try testing.expect(eg.fold_consumed.contains(sum.node));
    try testing.expect(!eg.fold_consumed.contains(twin));
}

// `add_zero` on `y + 0` after `y`'s class was absorbed into the sum's:
// the target is the bare binder `y`, whose designated class node is now
// the sum itself. That is not a self-loop (nothing was built and the
// union already holds); it is a no-op that consumes the node. Classified
// as a self-loop, the node stayed unconsumed and its dedup key blocked
// the fold on every splice twin, which then fired an inner cancellation
// instead and minted a fresh `{0, 0, ...}` twin per round — a 20x
// slowdown on the radical Cardano search.
test "a bare-binder fold target already in the node's class is a no-op, not a self-loop" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = try cancelGraph(arena_state.allocator());

    const y = try tLeaf(&eg, 1);
    const zero = try tApp0(&eg, ZERO_T);
    const sum = try tAc2(&eg, ADD, y, zero);
    // `merge(a, b)` keeps b's root: the sum's class survives, and its
    // designated node is the sum.
    _ = try eg.merge(
        termClassOf(&eg, y),
        termClassOf(&eg, sum),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = y, .rhs = sum } },
    );
    _ = try eg.rebuild();

    const stats = try eg.saturate(&CANCEL_FOLDS, .{});
    try testing.expectEqual(@as(usize, 0), stats.fold_applied);
    try testing.expect(eg.fold_consumed.contains(sum.node));
}

const CV: u32 = 46;

test "egraph joins two terms whose images are one class and explains the join by the images" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.image_heads.put(eg.allocator, CV, {});

    const x = try tLeaf(&eg, 1);
    const y = try tLeaf(&eg, 2);
    const c = try tLeaf(&eg, 3);
    const cx = try tApp1(&eg, CV, x);
    const cy = try tApp1(&eg, CV, y);
    // cv x = c and cv y = c: no equation relates x and y.
    _ = try eg.merge(
        termClassOf(&eg, cx),
        termClassOf(&eg, c),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = cx, .rhs = c } },
    );
    _ = try eg.merge(
        termClassOf(&eg, cy),
        termClassOf(&eg, c),
        .{ .pool_equation = .{ .pool_index = 1, .lhs = cy, .rhs = c } },
    );
    _ = try eg.saturate(&.{}, .{});
    try testing.expect(eg.sameClass(termClassOf(&eg, x), termClassOf(&eg, y)));

    // One step from x to y; what proves it is the chain from cv x to
    // cv y through the two equations, as it stood before the join.
    const steps = (try eg.explain(&.{}, x, y, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expect(steps[0].source == .image);
    try testing.expect(!steps[0].needs_symm);
    try expectValidChain(&eg, x, y, steps);
    const images = steps[0].premises[0];
    try testing.expect(termEql(&eg, images.from, cx));
    try testing.expect(termEql(&eg, images.to, cy));
    try testing.expectEqual(@as(usize, 2), images.steps.len);
    try testing.expectEqual(@as(u32, 0), images.steps[0].source.pool_equation);
    try testing.expect(!images.steps[0].needs_symm);
    try testing.expectEqual(@as(u32, 1), images.steps[1].source.pool_equation);
    try testing.expect(images.steps[1].needs_symm);
    try expectValidChain(&eg, cx, cy, images.steps);

    // The images are equal by the same two equations, whichever way the
    // route to them goes: never by the join they gave.
    const lifted = (try eg.explain(&.{}, cx, cy, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try expectValidChain(&eg, cx, cy, lifted);
}

test "egraph explains joins through one image as one join" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.image_heads.put(eg.allocator, CV, {});

    // cv m is built first: both joins are made with m.
    const m = try tLeaf(&eg, 1);
    const x = try tLeaf(&eg, 2);
    const y = try tLeaf(&eg, 3);
    const cm = try tApp1(&eg, CV, m);
    const cx = try tApp1(&eg, CV, x);
    const cy = try tApp1(&eg, CV, y);
    _ = try eg.merge(
        termClassOf(&eg, cx),
        termClassOf(&eg, cy),
        .{ .pool_equation = .{ .pool_index = 0, .lhs = cx, .rhs = cy } },
    );
    _ = try eg.merge(
        termClassOf(&eg, cx),
        termClassOf(&eg, cm),
        .{ .pool_equation = .{ .pool_index = 1, .lhs = cx, .rhs = cm } },
    );
    _ = try eg.saturate(&.{}, .{});
    try testing.expect(eg.sameClass(termClassOf(&eg, x), termClassOf(&eg, y)));

    // x and y are equal because cv x and cv y are, which one equation
    // says: the proof does not go round by m.
    const steps = (try eg.explain(&.{}, x, y, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 1), steps.len);
    try testing.expect(steps[0].source == .image);
    try expectValidChain(&eg, x, y, steps);
    const images = steps[0].premises[0];
    try testing.expectEqual(@as(usize, 1), images.steps.len);
    try testing.expectEqual(@as(u32, 0), images.steps[0].source.pool_equation);
    try expectValidChain(&eg, cx, cy, images.steps);
}

test "egraph does not prove two images equal from the join their being equal made" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.image_heads.put(eg.allocator, CV, {});

    const a = try tLeaf(&eg, 1);
    const c = try tLeaf(&eg, 2);
    const p = try tLeaf(&eg, 3);
    const z = try tLeaf(&eg, 4);
    const ca = try tApp1(&eg, CV, a);
    const cc = try tApp1(&eg, CV, c);
    const equations = [_][2]*const Term{ .{ z, ca }, .{ ca, p }, .{ z, p }, .{ cc, z } };
    for (equations, 0..) |sides, idx| {
        _ = try eg.merge(
            termClassOf(&eg, sides[0]),
            termClassOf(&eg, sides[1]),
            .{ .pool_equation = .{
                .pool_index = @intCast(idx),
                .lhs = sides[0],
                .rhs = sides[1],
            } },
        );
    }
    _ = try eg.saturate(&.{}, .{});
    try testing.expect(eg.sameClass(termClassOf(&eg, a), termClassOf(&eg, c)));

    // From p to cv c: by z, as two equations say. Not to cv a and then
    // to cv c because a and c are equal, which they are only because
    // cv a and cv c were.
    const steps = (try eg.explain(&.{}, p, cc, .{})) orelse {
        return error.ExpectedExplanation;
    };
    try testing.expectEqual(@as(usize, 2), steps.len);
    try testing.expectEqual(@as(u32, 2), steps[0].source.pool_equation);
    try testing.expectEqual(@as(u32, 3), steps[1].source.pool_equation);
    try expectValidChain(&eg, p, cc, steps);
}

const History = @import("history.zig").History;

test "history reads joins as of a bound" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());

    // A chain of joins, each into the class the last one made, so the
    // forest of joins is as deep as it gets.
    const count = 40;
    var leaves: [count]EClassId = undefined;
    for (&leaves, 0..) |*leaf, idx| leaf.* = try eg.add(.{ .leaf = @intCast(100 + idx) });
    var ages: [count]u32 = undefined;
    for (1..count) |idx| {
        ages[idx] = eg.clock;
        _ = try eg.merge(leaves[idx - 1], leaves[idx], .{ .congruence = .{
            .left = eg.class_node.items[leaves[idx - 1]],
            .right = eg.class_node.items[leaves[idx]],
        } });
    }
    const history = try History.init(&eg);
    const node = struct {
        fn of(g: *const EGraph, class: EClassId) u32 {
            return g.class_node.items[class];
        }
    }.of;
    for (0..count) |i| for (i + 1..count) |j| {
        // Two leaves became one with the join of the later one.
        const age = ages[j];
        const a = node(&eg, leaves[i]);
        const b = node(&eg, leaves[j]);
        try testing.expectEqual(@as(?u32, age), history.joinAge(a, b));
        try testing.expect(!history.joined(a, b, age));
        try testing.expect(history.joined(a, b, age + 1));
    };
    // A leaf on its own was in no class with the others.
    const lone = try eg.add(.{ .leaf = 999 });
    const history2 = try History.init(&eg);
    try testing.expectEqual(@as(?u32, null), history2.joinAge(node(&eg, lone), node(&eg, leaves[0])));
}

test "history dates a congruence by when its arguments joined" {
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    var eg = EGraph.init(arena_state.allocator());
    try eg.congr_heads.put(eg.allocator, F, {});

    const a = try eg.add(.{ .leaf = 1 });
    const b = try eg.add(.{ .leaf = 2 });
    const fa = try testAdd2(&eg, F, .{ .class = a }, .{ .class = a });
    const fb = try testAdd2(&eg, F, .{ .class = b }, .{ .class = b });
    _ = try eg.merge(a, b, .{ .congruence = .{
        .left = eg.class_node.items[a],
        .right = eg.class_node.items[b],
    } });
    // Unrelated joins before the graph notices that f a = f b.
    var filler = try eg.add(.{ .leaf = 50 });
    for (0..5) |idx| {
        const next = try eg.add(.{ .leaf = @intCast(51 + idx) });
        _ = try eg.merge(filler, next, .{ .congruence = .{
            .left = eg.class_node.items[filler],
            .right = eg.class_node.items[next],
        } });
        filler = next;
    }
    _ = try eg.rebuild();
    try testing.expect(eg.sameClass(fa, fb));

    const history = try History.init(&eg);
    const nodes = eg.nodes.items;
    const fa_node = eg.class_node.items[fa];
    const fb_node = eg.class_node.items[fb];
    const args = history.joinAge(eg.class_node.items[a], eg.class_node.items[b]).?;
    const expected = @max(args + 1, nodes[fa_node].built, nodes[fb_node].built);
    try testing.expectEqual(@as(?u32, expected), history.joinAge(fa_node, fb_node));
}
