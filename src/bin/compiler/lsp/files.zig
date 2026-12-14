//! Where the server reads the files no editor has open: the disk for the
//! native server, the page for the browser's (`lsp_wasm.zig`), which has no
//! disk. Each file has a stamp that changes when its contents do: its mtime
//! on disk, the version the host gives it otherwise. A text read before is
//! read again only when its stamp has changed.

const std = @import("std");

pub const Files = union(enum) {
    disk: std.Io,
    host: Host,

    /// Files a host holds and hands over on request.
    pub const Host = struct {
        context: ?*anyopaque,
        /// The stamp of the file at `path`, null when there is none.
        stampFn: *const fn (context: ?*anyopaque, path: []const u8) ?i128,
        /// The contents of the file at `path`, allocated from `allocator`.
        readFn: *const fn (
            context: ?*anyopaque,
            allocator: std.mem.Allocator,
            path: []const u8,
        ) ReadError![]u8,
    };

    pub const ReadError = error{ FileNotFound, OutOfMemory };

    pub const Contents = struct {
        text: []u8,
        stamp: i128,
    };

    /// The stamp of the file at `path`, null when there is none.
    pub fn stamp(self: Files, path: []const u8) ?i128 {
        return switch (self) {
            .disk => |io| {
                const stat = std.Io.Dir.cwd().statFile(io, path, .{}) catch return null;
                return stat.mtime.nanoseconds;
            },
            .host => |host| host.stampFn(host.context, path),
        };
    }

    /// The contents of the file at `path`, allocated from `allocator`, with
    /// the stamp they were read at.
    pub fn read(self: Files, allocator: std.mem.Allocator, path: []const u8) !Contents {
        return switch (self) {
            .disk => |io| readDisk(io, allocator, path),
            .host => |host| .{
                .stamp = host.stampFn(host.context, path) orelse return error.FileNotFound,
                .text = try host.readFn(host.context, allocator, path),
            },
        };
    }

    fn readDisk(io: std.Io, allocator: std.mem.Allocator, path: []const u8) !Contents {
        const file = try std.Io.Dir.cwd().openFile(io, path, .{});
        defer file.close(io);
        const stat = try file.stat(io);
        var buffer: [4096]u8 = undefined;
        var reader = file.reader(io, &buffer);
        // The extra byte is for the read that finds the end.
        var text = try std.ArrayList(u8).initCapacity(allocator, @intCast(stat.size + 1));
        errdefer text.deinit(allocator);
        reader.interface.appendRemaining(allocator, &text, .unlimited) catch |err| switch (err) {
            error.ReadFailed => return reader.err.?,
            else => |e| return e,
        };
        return .{ .text = try text.toOwnedSlice(allocator), .stamp = stat.mtime.nanoseconds };
    }
};
