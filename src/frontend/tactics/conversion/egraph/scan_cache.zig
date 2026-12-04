//! Recorded node scans for the `conversion?` egraph's fold rounds and
//! general collect loop. A node scan that collected nothing is recorded
//! with the cost of each match call it made and with what it read (class
//! roots, and sub-bag candidate lists by pattern head). Until something
//! it read changes, the same scan would make the same calls with the same
//! outcome, so the next scan replays the recorded costs instead of
//! running (`Scan`). Changes reach the records through `touch` (a class
//! changed) and `touchList` (a candidate list changed), called from every
//! place the graph changes what a scan reads.
//!
//! Split out of `egraph.zig`: functions take the graph as `self` (or
//! `eg`), and the records live on the `EGraph` (`scans`).

const std = @import("std");

const eg_mod = @import("../egraph.zig");
const EGraph = eg_mod.EGraph;
const EClassId = eg_mod.EClassId;
const ENodeId = eg_mod.ENodeId;
const Child = eg_mod.Child;
const Rule = eg_mod.Rule;
const Match = EGraph.Match;
const MatchDedup = EGraph.MatchDedup;
const StoredNode = eg_mod.StoredNode;

/// One compute-rule match call of a quiet scan: the steps it spent
/// and the budget trips it counted, replayed when the node is skipped.
pub const QuietCall = struct { steps: usize, trips: usize };

/// The distinct classes one node's scan read: a class is listed once,
/// when its stamp is not yet the scan's.
pub const ReadSet = struct {
    list: std.ArrayListUnmanaged(EClassId) = .empty,
    /// Sub-bag candidate lists walked (keys, consecutive repeats dropped).
    lists: std.ArrayListUnmanaged(u64) = .empty,
    alloc: std.mem.Allocator,
    stamps: []u32,
    stamp: u32,
};

/// Recorded node scans of the fold rounds (`quiet`) and the general
/// collect loop (`quiet_collect`). A scan that collected nothing is
/// recorded with the calls it made; until a class it read is touched
/// (`touch`) or a sub-bag list it walked changes (`touchList`),
/// the next scan of that node makes the same calls with the same
/// outcome, so it replays their costs instead (`Scan`). Reads are
/// noted while a scan runs (`reads`: `noteRead`, `noteRoot`,
/// `noteChildRead`, `noteList`) and registered as watchers when the
/// scan is recorded.
pub const ScanCache = struct {
    /// Per node, the calls of its last fold scan when that scan
    /// collected nothing (null: rerun it).
    quiet: std.ArrayListUnmanaged(?[]const QuietCall) = .empty,
    /// As `quiet`, for the general collect loop's (non-compute) rules.
    quiet_collect: std.ArrayListUnmanaged(?[]const QuietCall) = .empty,
    /// Per class root, the recorded scans (of either loop) that read
    /// it; entries go stale when a record is dropped.
    watchers: std.AutoHashMapUnmanaged(
        EClassId,
        std.ArrayListUnmanaged(ENodeId),
    ) = .{},
    /// Per sub-bag list key, the recorded scans that walked that
    /// candidate list (the list, and every candidate class's root and
    /// kinds, as one dependency).
    list_watchers: std.AutoHashMapUnmanaged(
        u64,
        std.ArrayListUnmanaged(ENodeId),
    ) = .{},
    /// `buildClassIndex` touches the classes whose lists changed
    /// since this mark (`touchSince`).
    touch_mark: EGraph.Watermark = .{},
    /// A copy of the rule list the quiet records were made under, and
    /// the per-call budget; another list or budget drops them all.
    rules: []const Rule = &.{},
    match_budget: usize = 0,
    /// The classes the scan in progress read (null outside one).
    reads: ?*ReadSet = null,
    /// Per class root, the scan that last listed it (see `ReadSet`).
    read_stamps: std.ArrayListUnmanaged(u32) = .empty,
    read_stamp: u32 = 0,
    /// Set when the scan in progress dropped a solution whose effect
    /// this round already collected.
    iter_skipped: bool = false,
};

/// A class a quiet fold scan read changed: that scan must run again.
pub fn touch(self: *EGraph, root: EClassId) void {
    touchClassLists(self, root);
    const kv = self.scans.watchers.fetchRemove(root) orelse return;
    for (kv.value.items) |node| {
        if (node < self.scans.quiet.items.len) self.scans.quiet.items[node] = null;
        if (node < self.scans.quiet_collect.items.len) self.scans.quiet_collect.items[node] = null;
    }
}

/// The candidate-list token of sub-bag list `key` for pattern head
/// `head`: the candidates whose class holds that head (the only ones a
/// scan for that head looks past the kinds check). Collisions only
/// over-touch.
pub fn listToken(key: u64, head: u32) u64 {
    return (key *% 0x9E3779B97F4A7C15) ^ head;
}

/// A class's root, kinds or nodes changed: wake the scans that walked a
/// sub-bag list holding a node of the class, for each head the class
/// holds.
pub fn touchClassLists(self: *EGraph, root: EClassId) void {
    if (self.scans.list_watchers.count() == 0) return;
    const keys = self.class_list_keys.get(root) orelse return;
    const kinds = self.class_kinds.get(root) orelse return;
    for (keys.items) |key| {
        for (kinds.heads.items) |head| touchList(self, listToken(key, head));
    }
}

pub fn touchNodeLists(self: *EGraph, node_id: ENodeId, key: u64) void {
    const kinds = self.class_kinds.get(self.find(self.nodes.items[node_id].class)) orelse return;
    for (kinds.heads.items) |head| touchList(self, listToken(key, head));
}

pub fn touchList(self: *EGraph, key: u64) void {
    const kv = self.scans.list_watchers.fetchRemove(key) orelse return;
    for (kv.value.items) |node| {
        if (node < self.scans.quiet.items.len) self.scans.quiet.items[node] = null;
        if (node < self.scans.quiet_collect.items.len) self.scans.quiet_collect.items[node] = null;
    }
}

pub fn noteList(self: *const EGraph, key: u64) error{OutOfMemory}!void {
    const reads = self.scans.reads orelse return;
    const lists = reads.lists.items;
    if (lists.len != 0 and lists[lists.len - 1] == key) return;
    try reads.lists.append(reads.alloc, key);
}

/// Record that the fold scan in progress read `class`.
pub fn noteRead(self: *const EGraph, class: EClassId) error{OutOfMemory}!void {
    if (self.scans.reads == null) return;
    try noteRoot(self, self.find(class));
}

pub fn noteRoot(self: *const EGraph, root: EClassId) error{OutOfMemory}!void {
    const reads = self.scans.reads orelse return;
    if (root < reads.stamps.len) {
        if (reads.stamps[root] == reads.stamp) return;
        reads.stamps[root] = reads.stamp;
    }
    try reads.list.append(reads.alloc, root);
}

pub fn noteChildRead(self: *const EGraph, child: Child) error{OutOfMemory}!void {
    if (self.scans.reads == null) return;
    switch (child) {
        .class => |class| try noteRead(self, class),
        .bound => |leaf| if (self.leaf_classes.get(leaf)) |class| {
            try noteRead(self, class);
        },
    }
}

fn watch(self: *EGraph, root: EClassId, node: ENodeId) !void {
    const gop = try self.scans.watchers.getOrPut(self.allocator, root);
    if (!gop.found_existing) gop.value_ptr.* = .empty;
    const list = gop.value_ptr;
    if (list.items.len != 0 and list.items[list.items.len - 1] == node) return;
    try list.append(self.allocator, node);
}

/// Keep a scan that collected nothing, and watch every class it read
/// (its own class and operands included).
fn record(
    self: *EGraph,
    records: *std.ArrayListUnmanaged(?[]const QuietCall),
    node_id: ENodeId,
    calls: []const QuietCall,
    reads: []EClassId,
    lists: []const u64,
) !void {
    if (records.items.len < self.nodes.items.len) {
        const old_len = records.items.len;
        try records.resize(self.allocator, self.nodes.items.len);
        @memset(records.items[old_len..], null);
    }
    records.items[node_id] = try self.allocator.dupe(QuietCall, calls);
    const stored = self.nodes.items[node_id];
    try watch(self, self.find(stored.class), node_id);
    switch (stored.node) {
        .leaf => {},
        .app => |app| for (app.children) |child| switch (child) {
            .class => |c| try watch(self, self.find(c), node_id),
            .bound => {},
        },
        .bag => |bag| for (bag.members) |member| {
            try watch(self, self.find(member), node_id);
        },
    }
    for (reads) |root| try watch(self, root, node_id);
    for (lists) |key| {
        const gop = try self.scans.list_watchers.getOrPut(self.allocator, key);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        const watching = gop.value_ptr;
        if (watching.items.len != 0 and watching.items[watching.items.len - 1] == node_id) continue;
        try watching.append(self.allocator, node_id);
    }
}

/// A fresh read set for one node's scan, stamped past every earlier
/// scan's marks.
fn readSet(self: *EGraph, scratch: std.mem.Allocator) !ReadSet {
    const inc = &self.scans;
    const classes = self.parents.items.len;
    if (inc.read_stamps.items.len < classes) {
        const old_len = inc.read_stamps.items.len;
        try inc.read_stamps.resize(self.allocator, classes);
        @memset(inc.read_stamps.items[old_len..], 0);
    }
    if (inc.read_stamp == std.math.maxInt(u32)) {
        @memset(inc.read_stamps.items, 0);
        inc.read_stamp = 0;
    }
    inc.read_stamp += 1;
    return .{
        .alloc = scratch,
        .stamps = inc.read_stamps.items,
        .stamp = inc.read_stamp,
    };
}

/// One node's scan by the fold or the general collect loop, call by
/// call: a call the node's quiet record covers is replayed (its steps
/// and trips charged, nothing run), any other call runs for real, and
/// a scan that collected nothing is recorded for next time.
pub const Scan = struct {
    node_id: usize,
    stored: StoredNode,
    prior: ?[]const QuietCall,
    calls: std.ArrayListUnmanaged(QuietCall) = .empty,
    reads: ReadSet,
    alloc: std.mem.Allocator,
    /// Collected nothing so far (and may be recorded at all).
    quiet: bool,
    replayed_all: bool = true,
    replayed_any: bool = false,
    start_nodes: usize,

    /// Replay the next call from the record when it covers the call
    /// under `allotted`, charging `pool`; false when it must run.
    pub fn replay(scan: *Scan, eg: *EGraph, allotted: usize, pool: *usize) !bool {
        const call = replayable(scan.prior, scan.calls.items.len, allotted) orelse return false;
        pool.* -= call.steps;
        eg.ac_match_capped_total += call.trips;
        try scan.calls.append(scan.alloc, call);
        scan.replayed_any = true;
        return true;
    }

    /// Run the next call for real, appending to `matches`; charges
    /// `pool` and returns whether the call hit its budget (the trip
    /// is counted).
    pub fn run(
        scan: *Scan,
        eg: *EGraph,
        rule: Rule,
        rule_slot: usize,
        matches: *std.ArrayListUnmanaged(Match),
        dedup: *MatchDedup,
        match_scratch: std.mem.Allocator,
        allotted: usize,
        pool: *usize,
    ) !bool {
        scan.replayed_all = false;
        eg.ac_budget_remaining = allotted;
        eg.ac_budget_hit = false;
        const trips_before = eg.ac_match_capped_total;
        const matches_before = matches.items.len;
        const inc = &eg.scans;
        inc.iter_skipped = false;
        inc.reads = if (scan.quiet) &scan.reads else null;
        errdefer inc.reads = null;
        switch (scan.stored.node) {
            .leaf => unreachable,
            .app => try eg.matchRule(rule, @intCast(rule_slot), @intCast(scan.node_id), matches, dedup, match_scratch),
            .bag => try eg.matchRuleBag(rule, @intCast(rule_slot), @intCast(scan.node_id), matches, dedup, match_scratch),
        }
        inc.reads = null;
        const call = QuietCall{
            .steps = allotted - eg.ac_budget_remaining,
            .trips = eg.ac_match_capped_total - trips_before,
        };
        if (eg.ac_budget_hit or inc.iter_skipped or matches.items.len != matches_before) scan.quiet = false;
        try scan.calls.append(scan.alloc, call);
        pool.* -= call.steps;
        if (eg.ac_budget_hit) eg.ac_match_capped_total += 1;
        return eg.ac_budget_hit;
    }

    /// Record a scan that collected nothing. A partly replayed scan
    /// keeps the watchers its replayed calls registered before, so it
    /// is recorded again only if no call this time built a node
    /// (whose touches may have cleared them).
    pub fn finish(scan: *Scan, eg: *EGraph, records: *std.ArrayListUnmanaged(?[]const QuietCall)) !void {
        if (!scan.quiet or scan.calls.items.len == 0 or scan.replayed_all) return;
        if (scan.replayed_any and eg.nodes.items.len != scan.start_nodes) return;
        try record(
            eg,
            records,
            @intCast(scan.node_id),
            scan.calls.items,
            scan.reads.list.items,
            scan.reads.lists.items,
        );
    }
};

/// Start a scan of `node_id`; `recordable` is false for a node whose
/// scan is never recorded (it neither replays nor is recorded).
pub fn beginScan(
    self: *EGraph,
    records: *const std.ArrayListUnmanaged(?[]const QuietCall),
    node_id: usize,
    recordable: bool,
    alloc: std.mem.Allocator,
) !Scan {
    return .{
        .node_id = node_id,
        .stored = self.nodes.items[node_id],
        .prior = if (recordable) quietOf(records, node_id) else null,
        .reads = try readSet(self, alloc),
        .alloc = alloc,
        .quiet = recordable,
        .start_nodes = self.nodes.items.len,
    };
}

/// The recorded call to replay at position `at` of a node's scan: the
/// record's entry, when it has one and its steps fit strictly under
/// `allotted` (so the recorded run never reached its budget).
fn replayable(prior: ?[]const QuietCall, at: usize, allotted: usize) ?QuietCall {
    const calls = prior orelse return null;
    if (at >= calls.len) return null;
    return if (calls[at].steps < allotted) calls[at] else null;
}

fn quietOf(records: *const std.ArrayListUnmanaged(?[]const QuietCall), node_id: usize) ?[]const QuietCall {
    if (node_id >= records.items.len) return null;
    return records.items[node_id];
}

/// Round start: the classes whose `class_index` list the coming build
/// changes (grown by a node, or joined by a union) are touched.
pub fn touchSince(self: *EGraph) void {
    const inc = &self.scans;
    for (self.absorbed.items[inc.touch_mark.absorbed..]) |gone| {
        touch(self, self.find(gone));
    }
    for (self.nodes.items[inc.touch_mark.nodes..]) |stored| {
        touch(self, self.find(stored.class));
    }
    inc.touch_mark = self.mark();
}
