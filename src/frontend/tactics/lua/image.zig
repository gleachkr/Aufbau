//! Memory that can be set back to what it was: a Lua state is made in it
//! once, and every run starts from that state, as if it were new.
//!
//! What a state holds is full of addresses, so a run does not get a copy of
//! it but the memory itself, with the bytes put back. Only one run at a time
//! can have it. The state can be kept at several points while it is made, and
//! a run starts from any of them.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const ReclaimingAllocator = @import("../../reclaiming_allocator.zig").ReclaimingAllocator;

pub const Image = struct {
    /// Has the memory that is put back. Nothing is given back to it.
    keeper: Allocator,
    blocks: std.ArrayListUnmanaged(Block) = .empty,
    /// Gives the memory out. Its own bookkeeping is put back too.
    memory: ReclaimingAllocator,
    /// What a run asks for beyond the blocks is from here; null while the
    /// state is made.
    work: ?Allocator = null,

    const Block = struct {
        live: []align(alignment.toByteUnits()) u8,
        /// While the state is made: it was freed, and can be given out again.
        free: bool = false,
    };

    /// The memory as it was at one point.
    pub const Kept = struct {
        blocks: []const KeptBlock,
        memory: ReclaimingAllocator,
    };
    const KeptBlock = struct { live: []u8, bytes: []const u8 };
    const alignment: Alignment = .@"16";

    /// `self` is not to move from here on.
    pub fn init(self: *Image, keeper: Allocator) void {
        self.* = .{ .keeper = keeper, .memory = undefined };
        self.memory = .init(.{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } });
    }

    pub fn allocator(self: *Image) Allocator {
        return self.memory.allocator();
    }

    /// What is there now, for `restore`.
    pub fn keep(self: *Image) Allocator.Error!Kept {
        var blocks: std.ArrayListUnmanaged(KeptBlock) = .empty;
        for (self.blocks.items) |block| {
            if (block.free) continue;
            try blocks.append(self.keeper, .{ .live = block.live, .bytes = try self.keeper.dupe(u8, block.live) });
        }
        return .{ .blocks = blocks.items, .memory = self.memory };
    }

    /// Start a run from `kept`, whose further memory is from `work` and goes
    /// with it. No more of the state is made after that.
    pub fn restore(self: *Image, kept: Kept, work: Allocator) void {
        for (kept.blocks) |block| @memcpy(block.live, block.bytes);
        self.memory = kept.memory;
        self.work = work;
    }

    fn blockAt(self: *Image, memory: []u8) ?*Block {
        for (self.blocks.items) |*block| if (block.live.ptr == memory.ptr) return block;
        return null;
    }

    fn alloc(ctx: *anyopaque, len: usize, wanted: Alignment, ret_addr: usize) ?[*]u8 {
        const self: *Image = @ptrCast(@alignCast(ctx));
        if (self.work) |work| return work.rawAlloc(len, wanted, ret_addr);
        std.debug.assert(wanted.compare(.lte, alignment));
        for (self.blocks.items) |*block| {
            if (!block.free or block.live.len < len) continue;
            block.free = false;
            return block.live.ptr;
        }
        const live = self.keeper.alignedAlloc(u8, alignment, len) catch return null;
        self.blocks.append(self.keeper, .{ .live = live }) catch return null;
        return live.ptr;
    }

    fn free(ctx: *anyopaque, memory: []u8, wanted: Alignment, ret_addr: usize) void {
        const self: *Image = @ptrCast(@alignCast(ctx));
        if (self.blockAt(memory)) |block| {
            // A run leaves it for the next one.
            block.free = self.work == null;
        } else self.work.?.rawFree(memory, wanted, ret_addr);
    }

    fn resize(ctx: *anyopaque, memory: []u8, wanted: Alignment, len: usize, ret_addr: usize) bool {
        const self: *Image = @ptrCast(@alignCast(ctx));
        if (self.blockAt(memory) != null) return false;
        return self.work.?.rawResize(memory, wanted, len, ret_addr);
    }

    fn remap(ctx: *anyopaque, memory: []u8, wanted: Alignment, len: usize, ret_addr: usize) ?[*]u8 {
        const self: *Image = @ptrCast(@alignCast(ctx));
        if (self.blockAt(memory) != null) return null;
        return self.work.?.rawRemap(memory, wanted, len, ret_addr);
    }
};

test Image {
    var keeper = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer keeper.deinit();
    var image: Image = undefined;
    image.init(keeper.allocator());
    const a = image.allocator();

    const sizes = [_]usize{ 1, 100, 5000, 100_000, 300_000 };
    var made: [sizes.len][]u8 = undefined;
    for (sizes, &made, 0..) |size, *memory, n| {
        // What was freed is used again, large blocks too.
        const before = image.blocks.items.len;
        a.free(try a.alloc(u8, size));
        const after = image.blocks.items.len;
        memory.* = try a.alloc(u8, size);
        try std.testing.expectEqual(after, image.blocks.items.len);
        try std.testing.expect(after <= before + 2);
        @memset(memory.*, @intCast(n + 1));
    }
    const kept = try image.keep();
    // More is made of it after that, in the memory it had among others.
    a.free(made[1]);
    @memset(try a.alloc(u8, 100), 0xdd);
    @memset(made[2], 0xee);
    const later = try a.alloc(u8, 200_000);
    @memset(later, 0x77);
    const kept_later = try image.keep();

    for (0..3) |_| {
        {
            var work = std.heap.ArenaAllocator.init(std.testing.allocator);
            defer work.deinit();
            image.restore(kept_later, work.allocator());
            for (made[2]) |each| try std.testing.expectEqual(0xee, each);
            for (later) |each| try std.testing.expectEqual(0x77, each);
            @memset(later, 0);
        }
        var work = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer work.deinit();
        image.restore(kept, work.allocator());
        for (made, sizes, 1..) |memory, size, byte| {
            try std.testing.expectEqual(size, memory.len);
            for (memory) |each| try std.testing.expectEqual(@as(u8, @intCast(byte)), each);
        }
        // A run may free, change and grow what was there.
        for (made, 0..) |memory, n| {
            @memset(memory, 0xaa);
            if (n % 2 == 0) a.free(memory) else @memset(try a.realloc(memory, 3 * memory.len), 0xbb);
        }
        for (sizes) |size| @memset(try a.alloc(u8, size), 0xcc);
    }
}
