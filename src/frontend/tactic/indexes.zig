//! Indexes a tactic keeps between its calls: for each key, the members of a
//! growing list that have it, the latest first. The list is a theory's
//! rules or the facts of a proof; what the keys are is the tactic's choice.
//! Each member is given its key once, when a call first needs the index.
//!
//! The facts of a proof can also be taken back (`shrink`), and a proof
//! forks for a tactic call: a fork's indexes hold only the facts it adds,
//! and what a call in the fork learns of the others goes to its `base`,
//! where the next call finds it.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ExprId = @import("../expr.zig").ExprId;

pub const Key = union(enum) {
    text: []const u8,
    number: i64,
    /// Of the proof's theorem, and no newer than the fact it is a key of,
    /// so that it means the same as long as the fact is there.
    term: ExprId,

    const Context = struct {
        pub fn hash(_: Context, key: Key) u64 {
            var hasher = std.hash.Wyhash.init(@backingInt(key));
            switch (key) {
                .text => |text| hasher.update(text),
                inline .number, .term => |value| hasher.update(std.mem.asBytes(&value)),
            }
            return hasher.final();
        }
        pub fn eql(_: Context, a: Key, b: Key) bool {
            return switch (a) {
                .text => |text| b == .text and std.mem.eql(u8, text, b.text),
                .number => |number| b == .number and number == b.number,
                .term => |term| b == .term and term == b.term,
            };
        }
    };
};

pub const Indexes = struct {
    allocator: Allocator,
    base: ?*Indexes = null,
    /// How many members the base has. This one's come after them.
    first: usize = 0,
    list: std.ArrayListUnmanaged(Index) = .empty,

    const Index = struct {
        /// The members before this one have been given their keys.
        seen: usize,
        entries: std.ArrayListUnmanaged(Entry) = .empty,
        /// The last entry of each key, whose text the map owns.
        latest: std.HashMapUnmanaged(Key, usize, Key.Context, 80) = .empty,
    };

    const Entry = struct {
        member: usize,
        key: Key,
        /// The entry before this one with its key.
        before: ?usize,
    };

    pub fn deinit(self: *Indexes) void {
        for (self.list.items) |*index| {
            var keys = index.latest.keyIterator();
            while (keys.next()) |key| self.release(key.*);
            index.latest.deinit(self.allocator);
            index.entries.deinit(self.allocator);
        }
        self.list.deinit(self.allocator);
        self.* = undefined;
    }

    /// How many members have been given their keys in index `which`.
    pub fn seen(self: *Indexes, which: usize) Allocator.Error!usize {
        if (self.base) |base| {
            const there = try base.seen(which);
            if (there < self.first) return there;
        }
        return (try self.at(which)).seen;
    }

    /// Give the next member, the one at `seen`, its key; null leaves it out.
    pub fn add(self: *Indexes, which: usize, key: ?Key) Allocator.Error!void {
        if (self.base) |base| {
            if (try base.seen(which) < self.first) return base.add(which, key);
        }
        const index = try self.at(which);
        if (key) |given| {
            try index.entries.ensureUnusedCapacity(self.allocator, 1);
            const slot = try index.latest.getOrPut(self.allocator, given);
            if (!slot.found_existing and given == .text) {
                errdefer index.latest.removeByPtr(slot.key_ptr);
                slot.key_ptr.* = .{ .text = try self.allocator.dupe(u8, given.text) };
            }
            index.entries.appendAssumeCapacity(.{
                .member = index.seen,
                .key = slot.key_ptr.*,
                .before = if (slot.found_existing) slot.value_ptr.* else null,
            });
            slot.value_ptr.* = index.entries.items.len - 1;
        }
        index.seen += 1;
    }

    /// Forget the members from `count` on, none of which is the base's.
    pub fn shrink(self: *Indexes, count: usize) void {
        for (self.list.items) |*index| {
            if (index.seen <= count) continue;
            index.seen = count;
            while (index.entries.getLastOrNull()) |entry| {
                if (entry.member < count) break;
                _ = index.entries.pop();
                if (entry.before) |before| {
                    index.latest.getPtr(entry.key).?.* = before;
                } else {
                    _ = index.latest.remove(entry.key);
                    self.release(entry.key);
                }
            }
        }
    }

    /// The members with `key` in index `which`, the latest first. `key` and
    /// the indexes must not change while it is in use.
    pub fn find(self: *Indexes, which: usize, key: Key) Members {
        return .{ .indexes = self, .which = which, .key = key, .entry = self.latestOf(which, key) };
    }

    pub const Members = struct {
        indexes: *Indexes,
        which: usize,
        key: Key,
        entry: ?usize,

        pub fn next(self: *Members) ?usize {
            while (true) {
                if (self.entry) |place| {
                    const entry = self.indexes.list.items[self.which].entries.items[place];
                    self.entry = entry.before;
                    return entry.member;
                }
                self.indexes = self.indexes.base orelse return null;
                self.entry = self.indexes.latestOf(self.which, self.key);
            }
        }
    };

    fn latestOf(self: *const Indexes, which: usize, key: Key) ?usize {
        if (which >= self.list.items.len) return null;
        return self.list.items[which].latest.get(key);
    }

    fn at(self: *Indexes, which: usize) Allocator.Error!*Index {
        while (self.list.items.len <= which) {
            try self.list.append(self.allocator, .{ .seen = self.first });
        }
        return &self.list.items[which];
    }

    fn release(self: *Indexes, key: Key) void {
        if (key == .text) self.allocator.free(key.text);
    }
};

fn expectMembers(indexes: *Indexes, key: Key, expected: []const usize) !void {
    var members = indexes.find(0, key);
    for (expected) |member| try std.testing.expectEqual(member, members.next());
    try std.testing.expectEqual(null, members.next());
}

test "an index lists the latest first, and forgets what is taken back" {
    var indexes: Indexes = .{ .allocator = std.testing.allocator };
    defer indexes.deinit();
    for ([_]?Key{ .{ .text = "a" }, .{ .term = 1 }, null, .{ .text = "a" }, .{ .number = 1 } }) |key| {
        try indexes.add(0, key);
    }
    try std.testing.expectEqual(5, try indexes.seen(0));
    try expectMembers(&indexes, .{ .text = "a" }, &.{ 3, 0 });
    try expectMembers(&indexes, .{ .term = 1 }, &.{1});
    try expectMembers(&indexes, .{ .number = 1 }, &.{4});
    indexes.shrink(3);
    try std.testing.expectEqual(3, try indexes.seen(0));
    try expectMembers(&indexes, .{ .text = "a" }, &.{0});
    indexes.shrink(0);
    try expectMembers(&indexes, .{ .text = "a" }, &.{});
}

test "a fork fills in its base first and adds to itself" {
    var base: Indexes = .{ .allocator = std.testing.allocator };
    defer base.deinit();
    try base.add(0, .{ .text = "a" });
    var fork: Indexes = .{ .allocator = std.testing.allocator, .base = &base, .first = 2 };
    defer fork.deinit();
    try std.testing.expectEqual(1, try fork.seen(0));
    for (0..2) |_| try fork.add(0, .{ .text = "a" });
    try std.testing.expectEqual(3, try fork.seen(0));
    try std.testing.expectEqual(2, try base.seen(0));
    try expectMembers(&fork, .{ .text = "a" }, &.{ 2, 1, 0 });
    try expectMembers(&base, .{ .text = "a" }, &.{ 1, 0 });
}
