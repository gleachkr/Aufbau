const std = @import("std");
const lsp = @import("lsp");
const mm0 = @import("mm0");
const compiler_lsp = @import("./lsp.zig");

const host = @import("./wasm_host.zig");
const allocator = host.allocator;
const ptrToConstSlice = host.ptrToConstSlice;

// The host's `alloc`, `free` and `set_locale` are this module's exports too.
comptime {
    _ = &host.alloc;
    _ = &host.free;
    _ = &host.set_locale;
}

/// Hand the host one message the server wrote, as it is written: a check
/// that runs long reports its progress while it runs.
extern "env" fn lsp_write(ptr: [*]const u8, len: u32) void;

/// The host's monotonic clock, in milliseconds (`performance.now()`).
extern "env" fn lsp_clock_ms() f64;

/// The version the host gives the file at `path`, negative when it has none.
extern "env" fn lsp_file_version(path_ptr: [*]const u8, path_len: u32) f64;

/// Copy the start of the file at `path` into `dest`; returns the file's
/// whole length, negative when the host has no such file.
extern "env" fn lsp_file_read(
    path_ptr: [*]const u8,
    path_len: u32,
    dest_ptr: [*]u8,
    dest_len: u32,
) i32;

var lsp_handler: compiler_lsp.Handler = undefined;
var lsp_handler_initialized = false;
var browser_transport: BrowserTransport = .{};

/// Handle one message, handing what the server writes to `lsp_write`.
/// Returns 0 when the message could not be handled; the host has then
/// been handed a JSON-RPC error.
pub export fn process_lsp_message(message_ptr: u32, message_len: u32) u32 {
    if (!lsp_handler_initialized) {
        lsp_handler = compiler_lsp.Handler.init(
            allocator,
            browser_io,
            &browser_transport.transport,
            .serial,
        );
        lsp_handler.files = .{ .host = host_files };
        lsp_handler_initialized = true;
    }

    browser_transport.input = ptrToConstSlice(message_ptr, message_len);
    browser_transport.consumed = false;
    lsp.basic_server.run(
        browser_io,
        allocator,
        &browser_transport.transport,
        &lsp_handler,
        showFailure,
    ) catch |err| switch (err) {
        error.EndOfStream => {},
        else => {
            writeLspError(err);
            return 0;
        },
    };
    return 1;
}

pub export fn reset_lsp_server() void {
    browser_transport = .{};
    if (lsp_handler_initialized) {
        lsp_handler.deinit();
        lsp_handler_initialized = false;
    }
}

/// The browser host does no I/O of its own: messages arrive and leave
/// through `BrowserTransport`, and the handler's disk reads get
/// FileNotFound from `std.Io.failing`. Its clock is the host's, which
/// times a check's progress.
const browser_io: std.Io = .{ .userdata = null, .vtable = &browser_vtable };

const browser_vtable: std.Io.VTable = vtable: {
    var vtable = std.Io.failing.vtable.*;
    vtable.now = browserNow;
    break :vtable vtable;
};

fn browserNow(_: ?*anyopaque, _: std.Io.Clock) std.Io.Timestamp {
    return .{ .nanoseconds = @intFromFloat(lsp_clock_ms() * std.time.ns_per_ms) };
}

/// The files the page holds (`LspServer.setFiles`), which stand for the
/// disk: imports and includes no editor has open are read from them.
const host_files: compiler_lsp.Files.Host = .{
    .context = null,
    .stampFn = hostFileStamp,
    .readFn = hostFileRead,
};

fn hostFileStamp(_: ?*anyopaque, path: []const u8) ?i128 {
    const version = lsp_file_version(path.ptr, @intCast(path.len));
    if (version < 0) return null;
    return @intFromFloat(version);
}

fn hostFileRead(
    _: ?*anyopaque,
    text_allocator: std.mem.Allocator,
    path: []const u8,
) compiler_lsp.Files.ReadError![]u8 {
    var empty: [0]u8 = .{};
    const len = lsp_file_read(path.ptr, @intCast(path.len), &empty, 0);
    if (len < 0) return error.FileNotFound;
    const text = try text_allocator.alloc(u8, @intCast(len));
    _ = lsp_file_read(path.ptr, @intCast(path.len), text.ptr, @intCast(text.len));
    return text;
}

/// Freestanding has no working directory for `std.Io.Dir.cwd()` to name; the
/// handler's reads go through `browser_io`, which never looks at the handle.
pub fn std_options_cwd() std.Io.Dir {
    return .{ .handle = {} };
}

const BrowserTransport = struct {
    transport: lsp.Transport = .{ .vtable = &vtable },
    input: []const u8 = &.{},
    consumed: bool = true,

    const vtable: lsp.Transport.VTable = .{
        .readJsonMessage = readJsonMessage,
        .writeJsonMessage = writeJsonMessage,
    };

    fn readJsonMessage(
        transport: *lsp.Transport,
        io: std.Io,
        arena: std.mem.Allocator,
    ) lsp.Transport.ReadError![]u8 {
        _ = io;
        const self: *BrowserTransport = @fieldParentPtr(
            "transport",
            transport,
        );
        if (self.consumed) return error.EndOfStream;
        self.consumed = true;
        return try arena.dupe(u8, self.input);
    }

    fn writeJsonMessage(
        _: *lsp.Transport,
        _: std.Io,
        json_message: []const u8,
    ) lsp.Transport.WriteError!void {
        lsp_write(json_message.ptr, @intCast(json_message.len));
    }
};

/// Tell the user that a message could not be handled (`window/showMessage`),
/// where the native server writes to its log. A notification has no answer
/// to carry the error, so a failed `didOpen` would otherwise go unseen and
/// show up later as a missing file. It is formatted into fixed buffers, as
/// running out of memory is the commonest failure.
fn showFailure(comptime format: []const u8, args: anytype) void {
    var text_buffer: [256]u8 = undefined;
    const text = std.fmt.bufPrint(&text_buffer, format, args) catch return;
    var buffer: [512]u8 = undefined;
    var out: std.Io.Writer = .fixed(&buffer);
    std.json.Stringify.value(.{
        .jsonrpc = "2.0",
        .method = "window/showMessage",
        .params = .{ .type = 1, .message = text },
    }, .{}, &out) catch return;
    lsp_write(&buffer, @intCast(out.end));
}

/// Hand the host a JSON-RPC error naming `err`. One that cannot be
/// formatted leaves the host nothing, which it reports itself.
fn writeLspError(err: anyerror) void {
    var buffer: [256]u8 = undefined;
    var out: std.Io.Writer = .fixed(&buffer);
    std.json.Stringify.value(.{
        .jsonrpc = "2.0",
        .@"error" = .{ .code = -32603, .message = @errorName(err) },
    }, .{}, &out) catch return;
    lsp_write(&buffer, @intCast(out.end));
}
