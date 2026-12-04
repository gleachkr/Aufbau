//! The bag indexes of the `conversion?` egraph: per bag head and class
//! root, the lowest bag node (`bag_node_index`, and `bag_in_class` for
//! classes without an atomic member), with bags whose expansion would
//! re-enter their own key dropped as cyclic (`bag_cyclic`); and the
//! sub-bag candidate lists the matcher claims sub-multisets from
//! (`subbag_lists`). `refresh` computes them from the whole graph;
//! `refreshIncremental` brings them forward from what changed since the
//! last refresh (the nodes added, the unions in `absorbed`, and the
//! `kinds_changed` / `bag_dirty_nodes` logs) to exactly the same result.
//!
//! Split out of `egraph.zig`: functions take the graph as `self`, and the
//! state lives on the `EGraph`.

const std = @import("std");

const eg_mod = @import("../egraph.zig");
const EGraph = eg_mod.EGraph;
const EClassId = eg_mod.EClassId;
const ENodeId = eg_mod.ENodeId;
const scan_cache = @import("scan_cache.zig");

/// Rebuild the splice index from scratch: lowest bag node id per
/// (head, class root). Run at each rebuild pass start so splicing
/// sees every union applied so far; between rebuilds the index only
/// grows through `add`, and staleness merely defers a splice.
///
/// Entries whose expansion re-enters their own class are dropped:
/// after an absorption- or idempotence-style union a class contains a
/// bag mentioning the class itself, and splicing through it would
/// grow member lists without bound (each pass re-expanding the
/// occurrence it atomicized last pass). A cyclic class is an atomic
/// member everywhere — bags over it are not fully canonical, which
/// costs some congruence merges in that corner but keeps every list
/// finite.
/// Keys the refresh adds to `bag_node_index` are appended to
/// `new_keys` (allocated from `scratch`) when given.
pub fn refresh(
    self: *EGraph,
    scratch: std.mem.Allocator,
    new_keys: ?*std.ArrayListUnmanaged(u64),
) !void {
    // Valid again only once the refresh completes.
    self.bagidx_valid = false;
    // A quiet fold scan read these indexes (splicing, sub-bag claims):
    // every key whose entry moves touches its class.
    var old_in_class = try self.bag_in_class.clone(scratch);
    var old_node_index = try self.bag_node_index.clone(scratch);
    defer touchIndexDiff(self, &old_in_class, &self.bag_in_class);
    defer touchIndexDiff(self, &old_node_index, &self.bag_node_index);
    self.bag_in_class.clearRetainingCapacity();
    // Classes holding an atomic representative (a leaf or a plain
    // application) are exempt from splicing. Once a cancellation
    // unions some `x + (-x)` bag into zero's class, splicing through
    // that class would replace every zero-valued member with
    // cancellation junk (`{zero, t}` canonicalizes to `{a, -a, t}`),
    // making the unit rules that normalize a cancelled sum away
    // (x+0 -> x) permanently unmatchable. The atomic member is the
    // productive canonical choice; the class's bag nodes stay
    // reachable through congruence and direct matching.
    var atomic_roots: std.AutoHashMapUnmanaged(EClassId, void) = .{};
    for (self.nodes.items) |stored| {
        switch (stored.node) {
            .bag => {},
            .leaf, .app => try atomic_roots.put(
                scratch,
                self.find(stored.class),
                {},
            ),
        }
    }
    self.bag_node_index.clearRetainingCapacity();
    for (self.nodes.items, 0..) |stored, idx| {
        const bag = switch (stored.node) {
            .bag => |bag| bag,
            else => continue,
        };
        const root = self.find(stored.class);
        const key = EGraph.bagKey(bag.term_id, root);
        const node_gop = try self.bag_node_index.getOrPut(
            self.allocator,
            key,
        );
        if (!node_gop.found_existing or node_gop.value_ptr.* > idx) {
            node_gop.value_ptr.* = @intCast(idx);
        }
        if (atomic_roots.contains(root)) continue;
        const gop = try self.bag_in_class.getOrPut(self.allocator, key);
        if (!gop.found_existing or gop.value_ptr.* > idx) {
            gop.value_ptr.* = @intCast(idx);
        }
    }
    self.bag_all.clearRetainingCapacity();
    try self.bag_all.ensureTotalCapacity(self.allocator, self.bag_node_index.count());
    for (self.bag_node_index.keys(), self.bag_node_index.values()) |key, node| {
        self.bag_all.putAssumeCapacity(key, node);
    }
    self.bag_cyclic.clearRetainingCapacity();
    const all_keys = try scratch.dupe(u64, self.bag_all.keys());
    const cyclic = try cyclicAmong(self, all_keys, scratch);
    for (all_keys, cyclic) |key, on_cycle| {
        if (!on_cycle) continue;
        _ = self.bag_in_class.swapRemove(key);
        _ = self.bag_node_index.swapRemove(key);
        try self.bag_cyclic.put(self.allocator, key, {});
    }
    self.ac_cyclic_dropped_total += self.bag_cyclic.count();
    for (0..self.nodes.items.len) |node_id| {
        try subbagReconsider(self, @intCast(node_id));
    }
    if (new_keys) |list| for (self.bag_node_index.keys()) |key| {
        if (!old_node_index.contains(key)) try list.append(scratch, key);
    };
    self.bagidx_valid = true;
    self.bagidx_mark = self.mark();
    self.kinds_changed.clearRetainingCapacity();
    self.bag_dirty_nodes.clearRetainingCapacity();
}

pub fn ringInsert(self: *EGraph, node: ENodeId, class: EClassId) !void {
    std.debug.assert(self.ring_next.items.len == node);
    try self.ring_next.append(self.allocator, node);
    const root = self.find(class);
    if (root >= self.class_node.items.len) return;
    const anchor = self.class_node.items[root];
    if (anchor == node) return;
    const next = self.ring_next.items;
    next[node] = next[anchor];
    next[anchor] = node;
}

/// The `subbag_lists` key a node belongs under now (see the field),
/// or null.
pub fn subbagKeyFor(self: *const EGraph, node_id: ENodeId) ?u64 {
    const stored = self.nodes.items[node_id];
    const bag = switch (stored.node) {
        .bag => |bag| bag,
        else => return null,
    };
    if (bag.members.len < 2) return null;
    const root = self.find(stored.class);
    const kinds = self.class_kinds.get(root) orelse return null;
    if (!kinds.atomic and !EGraph.classHasOtherHead(kinds, bag.term_id)) {
        return null;
    }
    var least = self.find(bag.members[0]);
    for (bag.members) |member| {
        const member_root = self.find(member);
        if (member_root == root) return null;
        if (member_root < least) least = member_root;
    }
    return EGraph.bagKey(bag.term_id, least);
}

/// Move a node to the sub-bag list it belongs under now; a list that
/// gains or loses a node wakes the scans that walked it for a head the
/// node's class holds.
pub fn subbagReconsider(self: *EGraph, node_id: ENodeId) !void {
    if (self.subbag_key_of.items.len <= node_id) {
        const old_len = self.subbag_key_of.items.len;
        try self.subbag_key_of.resize(self.allocator, self.nodes.items.len);
        @memset(self.subbag_key_of.items[old_len..], null);
    }
    const want = subbagKeyFor(self, node_id);
    const have = self.subbag_key_of.items[node_id];
    if (want == have) return;
    if (have) |key| {
        const list = self.subbag_lists.getPtr(key).?;
        const at = std.sort.lowerBound(ENodeId, list.items, node_id, orderId);
        std.debug.assert(list.items[at] == node_id);
        _ = list.orderedRemove(at);
        scan_cache.touchNodeLists(self, node_id, key);
    }
    if (want) |key| {
        const gop = try self.subbag_lists.getOrPut(self.allocator, key);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        const at = std.sort.lowerBound(ENodeId, gop.value_ptr.items, node_id, orderId);
        try gop.value_ptr.insert(self.allocator, at, node_id);
        scan_cache.touchNodeLists(self, node_id, key);
        const root = self.find(self.nodes.items[node_id].class);
        const keys = try self.class_list_keys.getOrPut(self.allocator, root);
        if (!keys.found_existing) keys.value_ptr.* = .empty;
        if (std.mem.indexOfScalar(u64, keys.value_ptr.items, key) == null) {
            try keys.value_ptr.append(self.allocator, key);
        }
    }
    self.subbag_key_of.items[node_id] = want;
}

fn orderId(a: ENodeId, b: ENodeId) std.math.Order {
    return std.math.order(a, b);
}

fn ringReconsider(self: *EGraph, root: EClassId) !void {
    const start = self.class_node.items[root];
    var node = start;
    while (true) {
        try subbagReconsider(self, node);
        node = self.ring_next.items[node];
        if (node == start) break;
    }
}

/// `refresh` brought forward from the change since the last
/// refresh: the same maps, sub-bag lists, cycle count, touches and new
/// keys. A key's entry can only move when the key is new or merged,
/// its lowest node or that node's member classes changed, its class
/// turned atomic, or its cycle status changed; and a cycle can only
/// appear or vanish through a changed key or a key cyclic before, so
/// the cycle check reruns on what those reach.
pub fn refreshIncremental(
    self: *EGraph,
    scratch: std.mem.Allocator,
    new_keys: ?*std.ArrayListUnmanaged(u64),
) !void {
    if (!self.bagidx_valid) return refresh(self, scratch, new_keys);
    self.bagidx_valid = false;
    var changed: std.AutoArrayHashMapUnmanaged(u64, void) = .{};
    var recompute: std.AutoArrayHashMapUnmanaged(u64, void) = .{};
    var classes: std.AutoArrayHashMapUnmanaged(EClassId, void) = .{};
    // Bag nodes whose keys contracted into one: the dropped node's
    // edges against the kept node's, tested once every union below
    // has moved its key (an edge's target key may move later in the
    // batch than its source).
    const Contraction = struct { head: u32, drop: ENodeId, keep: ENodeId };
    var contractions: std.ArrayListUnmanaged(Contraction) = .empty;
    for (self.absorbed.items[self.bagidx_mark.absorbed..]) |gone| {
        const into = self.find(gone);
        try classes.put(scratch, into, {});
        const kinds = self.class_kinds.get(into) orelse continue;
        for (kinds.heads.items) |head| {
            const old_key = EGraph.bagKey(head, gone);
            const new_key = EGraph.bagKey(head, into);
            try recompute.put(scratch, old_key, {});
            try recompute.put(scratch, new_key, {});
            const kv = self.bag_all.fetchSwapRemove(old_key) orelse continue;
            const gop = try self.bag_all.getOrPut(self.allocator, new_key);
            try changed.put(scratch, new_key, {});
            // The two keys contract into one, keeping the lower node's
            // edges: a cycle can break only if the other node had an
            // edge the kept one lacks.
            if (gop.found_existing) {
                const keep = @min(kv.value, gop.value_ptr.*);
                const drop = @max(kv.value, gop.value_ptr.*);
                try contractions.append(scratch, .{ .head = head, .drop = drop, .keep = keep });
                gop.value_ptr.* = keep;
            } else {
                gop.value_ptr.* = kv.value;
            }
            _ = self.bag_cyclic.swapRemove(old_key);
        }
    }
    // Set when a key lost an expansion edge: a cycle may have broken
    // anywhere it ran, so the cycle check reruns on every key.
    var edges_lost = false;
    for (contractions.items) |c| {
        if (!edgesCovered(self, c.head, c.drop, c.keep)) edges_lost = true;
    }
    for (self.kinds_changed.items) |raw| {
        const root = self.find(raw);
        try classes.put(scratch, root, {});
        const kinds = self.class_kinds.get(root) orelse continue;
        for (kinds.heads.items) |head| try recompute.put(scratch, EGraph.bagKey(head, root), {});
    }
    for (self.bagidx_mark.nodes..self.nodes.items.len) |node_id| {
        const stored = self.nodes.items[node_id];
        try subbagReconsider(self, @intCast(node_id));
        const bag = switch (stored.node) {
            .bag => |bag| bag,
            else => continue,
        };
        const key = EGraph.bagKey(bag.term_id, self.find(stored.class));
        const gop = try self.bag_all.getOrPut(self.allocator, key);
        if (!gop.found_existing or node_id < gop.value_ptr.*) {
            if (gop.found_existing and
                !edgesCovered(self, bag.term_id, gop.value_ptr.*, @intCast(node_id)))
            {
                edges_lost = true;
            }
            gop.value_ptr.* = @intCast(node_id);
            try changed.put(scratch, key, {});
        }
        try recompute.put(scratch, key, {});
    }
    for (self.bag_dirty_nodes.items) |node_id| {
        try subbagReconsider(self, node_id);
        const stored = self.nodes.items[node_id];
        const bag = switch (stored.node) {
            .bag => |bag| bag,
            else => continue,
        };
        const key = EGraph.bagKey(bag.term_id, self.find(stored.class));
        if (self.bag_all.get(key) == node_id) try changed.put(scratch, key, {});
    }
    for (classes.keys()) |root| try ringReconsider(self, root);

    // Cycle status. With no edge lost, every cycle that held still
    // holds, and a new one runs through a changed key — inside what the
    // changed keys reach AND what reaches them. The second set is found
    // backwards through the parent index (a key's predecessors are the
    // lowest bag nodes over its class), so the check stays local.
    if (edges_lost) {
        const all_keys = try scratch.dupe(u64, self.bag_all.keys());
        const cyclic = try cyclicAmong(self, all_keys, scratch);
        for (all_keys, cyclic) |key, on_cycle| {
            if (on_cycle == self.bag_cyclic.contains(key)) continue;
            if (on_cycle) try self.bag_cyclic.put(self.allocator, key, {}) else _ = self.bag_cyclic.swapRemove(key);
            try recompute.put(scratch, key, {});
        }
    } else if (changed.count() != 0) {
        var back: std.AutoArrayHashMapUnmanaged(u64, void) = .{};
        for (changed.keys()) |key| {
            if (self.bag_all.contains(key)) try back.put(scratch, key, {});
        }
        var at: usize = 0;
        while (at < back.count()) : (at += 1) {
            const key = back.keys()[at];
            const head: u32 = @intCast(key >> 32);
            const list = self.parent_index.get(@truncate(key)) orelse continue;
            for (list.items) |pred| {
                const node = self.nodes.items[pred].node;
                if (node != .bag or node.bag.term_id != head) continue;
                const pred_key = EGraph.bagKey(head, self.find(self.nodes.items[pred].class));
                if (self.bag_all.get(pred_key) != pred) continue;
                try back.put(scratch, pred_key, {});
            }
        }
        var span: std.AutoArrayHashMapUnmanaged(u64, void) = .{};
        for (changed.keys()) |key| {
            if (self.bag_all.contains(key)) try span.put(scratch, key, {});
        }
        at = 0;
        while (at < span.count()) : (at += 1) {
            const key = span.keys()[at];
            const node = self.bag_all.get(key).?;
            const head: u32 = @intCast(key >> 32);
            for (self.nodes.items[node].node.bag.members) |member| {
                const target = EGraph.bagKey(head, self.find(member));
                if (back.contains(target)) try span.put(scratch, target, {});
            }
        }
        const cyclic = try cyclicAmong(self, span.keys(), scratch);
        for (span.keys(), cyclic) |key, on_cycle| {
            if (!on_cycle or self.bag_cyclic.contains(key)) continue;
            try self.bag_cyclic.put(self.allocator, key, {});
            try recompute.put(scratch, key, {});
        }
    }

    for (recompute.keys()) |key| {
        const root: EClassId = @truncate(key);
        const want: ?ENodeId = if (self.bag_cyclic.contains(key))
            null
        else
            self.bag_all.get(key);
        const have = self.bag_node_index.get(key);
        if (want != have) {
            if (want) |node| try self.bag_node_index.put(self.allocator, key, node) else _ = self.bag_node_index.swapRemove(key);
            scan_cache.touch(self, root);
            if (have == null) if (new_keys) |list| {
                try list.append(scratch, key);
            };
        }
        const atomic = if (self.class_kinds.get(self.find(root))) |kinds| kinds.atomic else false;
        const want_in: ?ENodeId = if (atomic) null else want;
        const have_in = self.bag_in_class.get(key);
        if (want_in != have_in) {
            if (want_in) |node| try self.bag_in_class.put(self.allocator, key, node) else _ = self.bag_in_class.swapRemove(key);
            scan_cache.touch(self, root);
        }
    }
    self.ac_cyclic_dropped_total += self.bag_cyclic.count();
    self.bagidx_mark = self.mark();
    self.kinds_changed.clearRetainingCapacity();
    self.bag_dirty_nodes.clearRetainingCapacity();
    self.bagidx_valid = true;
}

/// Whether every expansion edge of bag node `drop` (to the same-head
/// key of a member's class) is also an edge of bag node `keep`.
fn edgesCovered(self: *const EGraph, head: u32, drop: ENodeId, keep: ENodeId) bool {
    const kept = self.nodes.items[keep].node.bag.members;
    outer: for (self.nodes.items[drop].node.bag.members) |member| {
        const root = self.find(member);
        if (!self.bag_all.contains(EGraph.bagKey(head, root))) continue;
        for (kept) |other| {
            if (self.find(other) == root) continue :outer;
        }
        return false;
    }
    return true;
}

/// Per key of `keys`, whether it lies on a cycle of the subgraph the
/// keys induce (edges from a bag key to the same-head keys of its
/// members' classes): Tarjan, a key cyclic when its component has
/// another key or the key is its own member.
fn cyclicAmong(self: *const EGraph, keys: []const u64, scratch: std.mem.Allocator) ![]bool {
    var index: std.AutoHashMapUnmanaged(u64, u32) = .{};
    for (keys, 0..) |key, i| try index.put(scratch, key, @intCast(i));
    const unvisited = std.math.maxInt(u32);
    const order = try scratch.alloc(u32, keys.len);
    @memset(order, unvisited);
    const low = try scratch.alloc(u32, keys.len);
    const on_stack = try scratch.alloc(bool, keys.len);
    @memset(on_stack, false);
    const cyclic = try scratch.alloc(bool, keys.len);
    @memset(cyclic, false);
    const Frame = struct { key: u32, next: u32 };
    var frames: std.ArrayListUnmanaged(Frame) = .empty;
    var component: std.ArrayListUnmanaged(u32) = .empty;
    var visited: u32 = 0;
    for (0..keys.len) |start| {
        if (order[start] != unvisited) continue;
        if (!self.bag_all.contains(keys[start])) continue;
        order[start] = visited;
        low[start] = visited;
        visited += 1;
        on_stack[start] = true;
        try component.append(scratch, @intCast(start));
        try frames.append(scratch, .{ .key = @intCast(start), .next = 0 });
        while (frames.items.len != 0) {
            const top = &frames.items[frames.items.len - 1];
            const v = top.key;
            const term_id: u32 = @intCast(keys[v] >> 32);
            const members = self.nodes.items[self.bag_all.get(keys[v]).?].node.bag.members;
            if (top.next < members.len) {
                const member = self.find(members[top.next]);
                top.next += 1;
                const target = EGraph.bagKey(term_id, member);
                const w = index.get(target) orelse continue;
                if (w == v) {
                    cyclic[v] = true;
                } else if (order[w] == unvisited) {
                    order[w] = visited;
                    low[w] = visited;
                    visited += 1;
                    on_stack[w] = true;
                    try component.append(scratch, w);
                    try frames.append(scratch, .{ .key = w, .next = 0 });
                } else if (on_stack[w]) {
                    low[v] = @min(low[v], order[w]);
                }
                continue;
            }
            _ = frames.pop();
            if (frames.items.len != 0) {
                const parent = frames.items[frames.items.len - 1].key;
                low[parent] = @min(low[parent], low[v]);
            }
            if (low[v] != order[v]) continue;
            const first = std.mem.lastIndexOfScalar(u32, component.items, v).?;
            const members_of = component.items[first..];
            for (members_of) |w| {
                on_stack[w] = false;
                if (members_of.len > 1) cyclic[w] = true;
            }
            component.shrinkRetainingCapacity(first);
        }
    }
    return cyclic;
}

fn touchIndexDiff(
    self: *EGraph,
    old: *const std.AutoArrayHashMapUnmanaged(u64, ENodeId),
    new: *const std.AutoArrayHashMapUnmanaged(u64, ENodeId),
) void {
    var it = old.iterator();
    while (it.next()) |entry| {
        if (new.get(entry.key_ptr.*) != entry.value_ptr.*) {
            scan_cache.touch(self, @truncate(entry.key_ptr.*));
        }
    }
    for (new.keys()) |key| {
        if (!old.contains(key)) scan_cache.touch(self, @truncate(key));
    }
}
