const std = @import("std");

/// A hash map whose key is an id or a `packed struct` of ids and flags, of at
/// most 128 bits. Such a key is hashed and compared as one integer; the
/// default context puts it through Wyhash, a struct field by field, which
/// costs several times the probe itself.
pub fn PackedKeyMap(comptime Key: type, comptime Value: type) type {
    const Bits = @Int(.unsigned, @bitSizeOf(Key));
    const Context = struct {
        pub fn hash(_: @This(), key: Key) u64 {
            const bits: u128 = @as(Bits, @bitCast(key));
            const low: u64 = @truncate(bits);
            if (@bitSizeOf(Key) <= 64) return std.hash.int(low);
            const high: u64 = @truncate(bits >> 64);
            return std.hash.int(low ^ std.hash.int(high));
        }

        pub fn eql(_: @This(), a: Key, b: Key) bool {
            return a == b;
        }
    };
    return std.HashMapUnmanaged(Key, Value, Context, std.hash_map.default_max_load_percentage);
}

pub fn cloneMap(
    allocator: std.mem.Allocator,
    map: anytype,
) !@TypeOf(map) {
    var clone: @TypeOf(map) = .{};
    errdefer clone.deinit(allocator);

    var it = map.iterator();
    while (it.next()) |entry| {
        try clone.put(allocator, entry.key_ptr.*, entry.value_ptr.*);
    }
    return clone;
}

pub fn cloneManagedMap(
    allocator: std.mem.Allocator,
    src: anytype,
) !@TypeOf(src.*) {
    var clone = @TypeOf(src.*).init(allocator);
    errdefer clone.deinit();

    var it = src.iterator();
    while (it.next()) |entry| {
        try clone.put(entry.key_ptr.*, entry.value_ptr.*);
    }
    return clone;
}

/// Like `cloneManagedMap` for a map whose values are `ArrayListUnmanaged`s:
/// each list is copied, so appends to either map's lists never reach the
/// other's. (`cloneManagedMap` would copy the list headers by value and
/// leave both maps sharing one backing buffer.)
pub fn cloneManagedListMap(
    allocator: std.mem.Allocator,
    src: anytype,
) !@TypeOf(src.*) {
    var clone = @TypeOf(src.*).init(allocator);
    errdefer clone.deinit();

    var it = src.iterator();
    while (it.next()) |entry| {
        try clone.put(entry.key_ptr.*, try entry.value_ptr.clone(allocator));
    }
    return clone;
}
