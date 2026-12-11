//! How a saturated e-graph came to be, as far as writing out its proofs
//! needs to know: when two nodes became one class, and the smallest term
//! each class held at each point.
//!
//! Every edge between two nodes has an age, its place in the order things
//! were recorded (`EGraph.clock`), and a proof of it may use only what is
//! older. That is what keeps proofs from going round in circles, so most
//! of what is asked here comes with a bound: what held when only the edges
//! of an age below it had been recorded.

const std = @import("std");

const eg_mod = @import("../egraph.zig");
const EGraph = eg_mod.EGraph;
const EClassId = eg_mod.EClassId;
const ENodeId = eg_mod.ENodeId;
const ENode = eg_mod.ENode;
const LeafId = eg_mod.LeafId;
const Justification = eg_mod.Justification;
const justEndpoints = eg_mod.justEndpoints;
const explain_mod = @import("explain.zig");
const Term = explain_mod.Term;
const termAvoids = explain_mod.termAvoids;

/// The bound no edge is past.
pub const no_bound = std.math.maxInt(u32);

/// A set of variables a term must not mention (`History.internMask`).
pub const Mask = u32;
pub const no_mask: Mask = 0;
/// Asks for a node's term without regard to what can be rewritten in it.
const as_built: Mask = std.math.maxInt(Mask);

pub const History = struct {
    eg: *EGraph,
    /// Everything recorded between two nodes.
    edges: []Edge,
    /// The joins that made the classes, oldest first: a spanning forest
    /// of `edges`.
    joins: []const Join = &.{},
    /// A tree over the graph's nodes and then, one for each of `joins`,
    /// the class that join made. A vertex's parent is the class it was
    /// next joined into, and is always the larger number.
    parents: []?Vertex = &.{},
    /// `jumps[k][v]` is the ancestor of `v` 2^k steps up the tree (or
    /// the root it reaches), and `depth[v]` its distance from its root:
    /// the joins a class went through are found in logarithmic time.
    jumps: [][]Vertex = &.{},
    depth: []u32 = &.{},
    /// `masks[mask]` is the variables to avoid, ascending.
    masks: std.ArrayListUnmanaged([]const LeafId) = .empty,
    tables: std.AutoHashMapUnmanaged(Mask, []Smallest) = .empty,
    bags: std.AutoHashMapUnmanaged(ENodeId, []const EClassId) = .empty,
    held: std.AutoHashMapUnmanaged(*const Term, u32) = .empty,

    const Vertex = u32;
    const Join = struct { age: u32, a: ENodeId, b: ENodeId };

    /// The smallest term of a vertex, there from the bound `since`.
    const Smallest = struct {
        term: ?*const Term = null,
        size: usize = std.math.maxInt(usize),
        since: u32 = 0,
    };

    pub const Edge = struct { just: Justification, age: u32 };

    const Found = struct { term: *const Term, bound: u32 };

    pub fn init(eg: *EGraph) error{OutOfMemory}!History {
        const alloc = eg.allocator;
        var edges: std.ArrayListUnmanaged(Edge) = .empty;
        for (eg.expl_parent.items) |maybe_edge| {
            const edge = maybe_edge orelse continue;
            try edges.append(alloc, .{ .just = edge.just, .age = edge.age });
        }
        for (eg.alt_edges.items) |edge| {
            try edges.append(alloc, .{ .just = edge.just, .age = edge.age });
        }
        var history = History{ .eg = eg, .edges = edges.items };
        try history.masks.append(alloc, &.{});
        try history.joinAll();
        while (try history.redate()) try history.joinAll();
        return history;
    }

    /// Set `joins` and `parents` from the ages of the edges, and forget
    /// what was worked out from other ages.
    fn joinAll(self: *History) error{OutOfMemory}!void {
        const alloc = self.eg.allocator;
        const order = try alloc.alloc(u32, self.edges.len);
        for (order, 0..) |*slot, idx| slot.* = @intCast(idx);
        std.mem.sort(u32, order, self.edges, struct {
            fn older(edges: []Edge, x: u32, y: u32) bool {
                return edges[x].age < edges[y].age;
            }
        }.older);
        const nodes = self.eg.nodes.items.len;
        self.parents = try alloc.alloc(?Vertex, nodes + @max(nodes, 1) - 1);
        @memset(self.parents, null);
        const tops = try self.eachItsOwnTop();
        var joins: std.ArrayListUnmanaged(Join) = .empty;
        for (order) |idx| {
            const ends = justEndpoints(self.edges[idx].just);
            const a = topOf(tops, ends.a);
            const b = topOf(tops, ends.b);
            if (a == b) continue;
            const made = self.vertexOf(joins.items.len);
            try joins.append(alloc, .{ .age = self.edges[idx].age, .a = ends.a, .b = ends.b });
            for ([_]Vertex{ a, b }) |top| {
                self.parents[top] = made;
                tops[top] = made;
            }
        }
        self.joins = joins.items;
        self.tables = .empty;
        self.held = .empty;
        try self.buildJumps();
    }

    fn buildJumps(self: *History) error{OutOfMemory}!void {
        const alloc = self.eg.allocator;
        const count = self.parents.len;
        self.depth = try alloc.alloc(u32, count);
        var levels: usize = 1;
        while ((@as(usize, 1) << @intCast(levels)) < count) levels += 1;
        self.jumps = try alloc.alloc([]Vertex, levels);
        const first = try alloc.alloc(Vertex, count);
        // A parent is always the larger number, so going down from the
        // top meets each parent before its children.
        var vertex = count;
        while (vertex > 0) {
            vertex -= 1;
            const parent = self.parents[vertex] orelse {
                first[vertex] = @intCast(vertex);
                self.depth[vertex] = 0;
                continue;
            };
            first[vertex] = parent;
            self.depth[vertex] = self.depth[parent] + 1;
        }
        self.jumps[0] = first;
        for (1..levels) |k| {
            const below = self.jumps[k - 1];
            const level = try alloc.alloc(Vertex, count);
            for (level, below) |*slot, half| slot.* = below[half];
            self.jumps[k] = level;
        }
    }

    /// Lower the age of each congruence to when it could have been
    /// recorded: past the joins of its arguments, and no older than its
    /// ends. The graph often notices later. Whether any age changed.
    fn redate(self: *History) error{OutOfMemory}!bool {
        const nodes = self.eg.nodes.items;
        var changed = false;
        for (self.edges) |*edge| {
            if (edge.just != .congruence) continue;
            const ends = justEndpoints(edge.just);
            const bound = (try self.congruentFrom(ends.a, ends.b)) orelse continue;
            const age = @max(bound, nodes[ends.a].built, nodes[ends.b].built);
            if (age >= edge.age) continue;
            edge.age = age;
            changed = true;
        }
        return changed;
    }

    /// The least bound under which two applications of one head are
    /// congruent; null when a `@congr` rule keeps that from being told by
    /// looking.
    fn congruentFrom(self: *History, left: ENodeId, right: ENodeId) error{OutOfMemory}!?u32 {
        const a = self.eg.nodes.items[left].born;
        const b = self.eg.nodes.items[right].born;
        if (a != .app or b != .app) return null;
        if (self.eg.image_heads.contains(a.app.term_id)) return null;
        if (!try self.openAsBuilt(left) or !try self.openAsBuilt(right)) return null;
        const class_node = self.eg.class_node.items;
        var bound: u32 = 0;
        for (a.app.children, b.app.children) |x, y| {
            if (x != .class) continue;
            const from = self.joinedFrom(class_node[x.class], class_node[y.class]);
            bound = @max(bound, from orelse return null);
        }
        return bound;
    }

    /// Whether the own terms a node was built over leave it open to
    /// rewriting.
    fn openAsBuilt(self: *History, node: ENodeId) error{OutOfMemory}!bool {
        const app = switch (self.eg.nodes.items[node].born) {
            .app => |app| app,
            .leaf, .bag => return true,
        };
        const restrictions = self.eg.congr_restrictions.get(app.term_id) orelse return true;
        const own = try self.ownTerm(node);
        for (restrictions) |restriction| {
            const atom = switch (app.children[restriction.bound_slot]) {
                .bound => |leaf| leaf,
                .class => continue,
            };
            const part = own.children[restriction.term_slot] orelse continue;
            if (!termAvoids(self.eg, part, &.{atom})) return false;
        }
        return true;
    }

    /// A node's own term.
    pub fn ownTerm(self: *History, node: ENodeId) error{OutOfMemory}!*const Term {
        return (try self.termOfNode(node, no_mask)).?;
    }

    fn vertexOf(self: *const History, join: usize) Vertex {
        return @intCast(self.eg.nodes.items.len + join);
    }

    /// When a vertex came to be; a node's own vertex was there from the
    /// start.
    fn ageOfVertex(self: *const History, vertex: Vertex) u32 {
        const nodes = self.eg.nodes.items.len;
        return if (vertex < nodes) 0 else self.joins[vertex - nodes].age;
    }

    fn eachItsOwnTop(self: *const History) error{OutOfMemory}![]Vertex {
        const tops = try self.eg.allocator.alloc(Vertex, self.parents.len);
        for (tops, 0..) |*top, vertex| top.* = @intCast(vertex);
        return tops;
    }

    fn topOf(tops: []Vertex, start: Vertex) Vertex {
        var at = start;
        while (tops[at] != at) {
            tops[at] = tops[tops[at]];
            at = tops[at];
        }
        return at;
    }

    /// The age of the join that made two nodes one class; null when none
    /// did, and for a node and itself.
    pub fn joinAge(self: *const History, n1: ENodeId, n2: ENodeId) ?u32 {
        var a: Vertex = n1;
        var b: Vertex = n2;
        if (a == b) return null;
        if (self.depth[a] < self.depth[b]) std.mem.swap(Vertex, &a, &b);
        var rise = self.depth[a] - self.depth[b];
        var k: usize = 0;
        while (rise != 0) : (k += 1) {
            if (rise & 1 != 0) a = self.jumps[k][a];
            rise >>= 1;
        }
        if (a == b) return self.ageOfVertex(a);
        k = self.jumps.len;
        while (k > 0) {
            k -= 1;
            if (self.jumps[k][a] != self.jumps[k][b]) {
                a = self.jumps[k][a];
                b = self.jumps[k][b];
            }
        }
        const top = self.parents[a] orelse return null;
        if (self.parents[b] != top) return null;
        return self.ageOfVertex(top);
    }

    pub fn joined(self: *const History, n1: ENodeId, n2: ENodeId, bound: u32) bool {
        if (n1 == n2) return true;
        return (self.joinAge(n1, n2) orelse return false) < bound;
    }

    /// The least bound under which two nodes are one class.
    pub fn joinedFrom(self: *const History, n1: ENodeId, n2: ENodeId) ?u32 {
        if (n1 == n2) return 0;
        return (self.joinAge(n1, n2) orelse return null) + 1;
    }

    /// The class of `node` as it was.
    fn classOf(self: *const History, node: ENodeId, bound: u32) Vertex {
        // A vertex's ancestors came to be later the higher they are.
        var at: Vertex = node;
        var k = self.jumps.len;
        while (k > 0) {
            k -= 1;
            const up = self.jumps[k][at];
            if (up != at and self.ageOfVertex(up) < bound) at = up;
        }
        return at;
    }

    /// The mask of an ascending list of variables. Few are ever asked
    /// for, so the search is linear.
    pub fn internMask(self: *History, atoms: []const LeafId) error{OutOfMemory}!Mask {
        for (self.masks.items, 0..) |existing, mask| {
            if (std.mem.eql(LeafId, existing, atoms)) return @intCast(mask);
        }
        const alloc = self.eg.allocator;
        try self.masks.append(alloc, try alloc.dupe(LeafId, atoms));
        return @intCast(self.masks.items.len - 1);
    }

    pub fn maskAtoms(self: *const History, mask: Mask) []const LeafId {
        return if (mask == as_built) &.{} else self.masks.items[mask];
    }

    /// The term of one node: its head over the smallest terms the classes
    /// it was built over held then, so that all it says was known when
    /// the node was built. Where a `@congr` rule keeps an argument apart
    /// from a variable the head binds, only a term without the variable
    /// will do, since nothing can be rewritten beside any other; failing
    /// that the term is the one with no regard to such rules. Null when
    /// the node has no term without the variables of `mask` (yet).
    pub fn termOfNode(self: *History, node: ENodeId, mask: Mask) error{OutOfMemory}!?*const Term {
        const own = (try self.table(mask))[node];
        return if (own.since == 0) own.term else null;
    }

    /// The smallest term the class of `node` held, with `bound`. Where it
    /// held none, the first it got and the least bound for that, if one
    /// below `limit` will do.
    pub fn termOfClass(
        self: *History,
        node: ENodeId,
        mask: Mask,
        bound: u32,
        limit: u32,
    ) error{OutOfMemory}!?Found {
        const smallest = try self.table(mask);
        var at = self.classOf(node, bound);
        var from = bound;
        while (true) {
            if (smallest[at].term) |term| {
                const there = @max(from, smallest[at].since);
                if (there == bound or there < limit) return .{ .term = term, .bound = there };
            }
            at = self.parents[at] orelse return null;
            from = @max(from, self.ageOfVertex(at) + 1);
        }
    }

    fn table(self: *History, mask: Mask) error{OutOfMemory}![]Smallest {
        if (self.tables.get(mask)) |made| return made;
        const alloc = self.eg.allocator;
        const out = try alloc.alloc(Smallest, self.parents.len);
        @memset(out, .{});
        var making = Making{
            .history = self,
            .mask = mask,
            .out = out,
            .tops = try self.eachItsOwnTop(),
        };
        for (self.eg.nodes.items, 0..) |stored, idx| {
            const node: ENodeId = @intCast(idx);
            try making.joinBefore(stored.built);
            switch (try making.smallestOf(node)) {
                .found => |found| out[node] = found,
                .wait => |on| try making.waitOn(on, node),
                .never => {},
            }
        }
        try making.joinBefore(no_bound);
        try self.tables.put(alloc, mask, out);
        return out;
    }

    /// A table being filled in, in the order things happened.
    const Making = struct {
        history: *History,
        mask: Mask,
        out: []Smallest,
        /// Each vertex's class so far.
        tops: []Vertex,
        /// How many of the joins have been made.
        made: usize = 0,
        /// The nodes with no term yet, under the class whose term they
        /// wait on (its top when they were put there).
        waiting: std.AutoHashMapUnmanaged(Vertex, std.ArrayListUnmanaged(ENodeId)) = .empty,

        const Attempt = union(enum) {
            found: Smallest,
            /// The class whose term would have to change first.
            wait: Vertex,
            never,
        };

        fn waitOn(self: *Making, on: Vertex, node: ENodeId) error{OutOfMemory}!void {
            const alloc = self.history.eg.allocator;
            const gop = try self.waiting.getOrPut(alloc, on);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(alloc, node);
        }

        fn joinBefore(self: *Making, bound: u32) error{OutOfMemory}!void {
            const joins = self.history.joins;
            while (self.made < joins.len and joins[self.made].age < bound) {
                const join = joins[self.made];
                const a = topOf(self.tops, join.a);
                const b = topOf(self.tops, join.b);
                const vertex = self.history.vertexOf(self.made);
                self.made += 1;
                self.tops[a] = vertex;
                self.tops[b] = vertex;
                self.out[vertex] = smaller(self.out[a], self.out[b]);
                for ([_]Vertex{ a, b }) |side| {
                    const nodes = (self.waiting.fetchRemove(side) orelse continue).value;
                    if (self.out[side].term == self.out[vertex].term) {
                        for (nodes.items) |node| try self.waitOn(vertex, node);
                    } else try self.wake(nodes.items, join.age);
                }
            }
        }

        fn smaller(a: Smallest, b: Smallest) Smallest {
            const a_term = a.term orelse return b;
            const b_term = b.term orelse return a;
            if (a.size != b.size) return if (a.size < b.size) a else b;
            return if (a_term.node < b_term.node) a else b;
        }

        /// Try again the nodes that waited on a class whose term a join
        /// of this age changed. A node whose own class has a term by now
        /// has nothing to give it; one that finds a term gives its class
        /// its first, which may wake others in turn.
        fn wake(self: *Making, first: []const ENodeId, age: u32) error{OutOfMemory}!void {
            const alloc = self.history.eg.allocator;
            var pending: std.ArrayListUnmanaged(ENodeId) = .empty;
            try pending.appendSlice(alloc, first);
            while (pending.pop()) |node| {
                const top = topOf(self.tops, node);
                if (self.out[top].term != null) continue;
                switch (try self.smallestOf(node)) {
                    .found => |found| {
                        var given = found;
                        given.since = age + 1;
                        self.out[top] = given;
                        const woken = (self.waiting.fetchRemove(top) orelse continue).value;
                        try pending.appendSlice(alloc, woken.items);
                    },
                    .wait => |on| try self.waitOn(on, node),
                    .never => {},
                }
            }
        }

        fn smallestOf(self: *Making, node: ENodeId) error{OutOfMemory}!Attempt {
            const history = self.history;
            const eg = history.eg;
            const alloc = eg.allocator;
            const atoms = history.maskAtoms(self.mask);
            var children: []?*const Term = &.{};
            var size: usize = 1;
            switch (eg.nodes.items[node].born) {
                .leaf => |leaf| for (atoms) |atom| {
                    if (!eg.leafAvoids(leaf, atom)) return .never;
                },
                .bag => {
                    const members = try history.bagMembers(node);
                    for (members) |member| {
                        const top = topOf(self.tops, eg.class_node.items[member]);
                        if (self.out[top].term == null) return .{ .wait = top };
                    }
                    children = try alloc.alloc(?*const Term, members.len);
                    for (members, children) |member, *slot| {
                        const part = self.out[topOf(self.tops, eg.class_node.items[member])];
                        slot.* = part.term.?;
                        size +|= part.size;
                    }
                },
                .app => |app| {
                    // The class whose term keeps the node from having one.
                    var stuck: ?Vertex = null;
                    for (app.children, 0..) |child, idx| switch (child) {
                        .bound => |leaf| {
                            if (std.mem.indexOfScalar(LeafId, atoms, leaf) != null) return .never;
                        },
                        .class => |class| {
                            const top = topOf(self.tops, eg.class_node.items[class]);
                            const term = self.out[top].term orelse {
                                stuck = top;
                                break;
                            };
                            if (self.mask != as_built and !history.staysClear(app, idx, term)) {
                                stuck = top;
                                break;
                            }
                        },
                    };
                    if (stuck) |top| {
                        if (self.mask == as_built or !eg.congr_restrictions.contains(app.term_id)) {
                            return .{ .wait = top };
                        }
                        const shut = (try history.table(as_built))[node];
                        return if (termAvoids(eg, shut.term.?, atoms)) .{ .found = shut } else .{ .wait = top };
                    }
                    children = try alloc.alloc(?*const Term, app.children.len);
                    for (app.children, children) |child, *slot| switch (child) {
                        .bound => slot.* = null,
                        .class => |class| {
                            const part = self.out[topOf(self.tops, eg.class_node.items[class])];
                            slot.* = part.term.?;
                            size +|= part.size;
                        },
                    };
                },
            }
            const term = try alloc.create(Term);
            term.* = .{ .node = node, .children = children };
            return .{ .found = .{ .term = term, .size = size } };
        }
    };

    /// Whether `term` mentions none of the variables the head of `app`
    /// keeps argument `idx` apart from.
    fn staysClear(self: *const History, app: ENode.App, idx: usize, term: *const Term) bool {
        const restrictions = self.eg.congr_restrictions.get(app.term_id) orelse return true;
        for (restrictions) |restriction| {
            if (restriction.term_slot != idx) continue;
            const atom = switch (app.children[restriction.bound_slot]) {
                .bound => |leaf| leaf,
                .class => continue,
            };
            if (!termAvoids(self.eg, term, &.{atom})) return false;
        }
        return true;
    }

    /// The classes a bag node was built over, in the order of its members
    /// now (they re-sort as unions land, and terms follow them).
    pub fn bagMembers(self: *History, node: ENodeId) error{OutOfMemory}![]const EClassId {
        const stored = self.eg.nodes.items[node];
        const gop = try self.bags.getOrPut(self.eg.allocator, node);
        if (gop.found_existing) return gop.value_ptr.*;
        const born = try self.eg.allocator.dupe(EClassId, stored.born.bag.members);
        // `born[0..idx]` is in place.
        for (stored.node.bag.members, 0..) |member, idx| {
            for (born[idx..]) |*candidate| {
                if (self.eg.find(candidate.*) != self.eg.find(member)) continue;
                std.mem.swap(EClassId, candidate, &born[idx]);
                break;
            }
        }
        gop.value_ptr.* = born;
        return born;
    }

    /// The least bound under which every part of `term` is in the class
    /// the node above it was built over.
    pub fn holdsFrom(self: *History, term: *const Term) error{OutOfMemory}!u32 {
        if (self.held.get(term)) |known| return known;
        const born = self.eg.nodes.items[term.node].born;
        const members = if (born == .bag) try self.bagMembers(term.node) else &.{};
        var bound: u32 = 0;
        for (term.children, 0..) |maybe_part, idx| {
            const part = maybe_part orelse continue;
            const class = switch (born) {
                .app => |app| app.children[idx].class,
                .bag => members[idx],
                .leaf => unreachable,
            };
            const joined_from = self.joinedFrom(part.node, self.eg.class_node.items[class]);
            bound = @max(bound, joined_from orelse no_bound, try self.holdsFrom(part));
        }
        try self.held.put(self.eg.allocator, term, bound);
        return bound;
    }
};
