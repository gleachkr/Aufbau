//! Build tool: copy a wasm module without its `.debug_*` sections, which are
//! three quarters of an optimized build and which a browser would download.
//! `strip` on the module would drop the function names of stack traces too.
//!
//! Usage: strip_wasm IN OUT

const std = @import("std");

pub fn main(init: std.process.Init) !void {
    const gpa = init.arena.allocator();
    const args = try init.minimal.args.toSlice(gpa);
    const cwd = std.Io.Dir.cwd();
    const module = try cwd.readFileAlloc(init.io, args[1], gpa, .unlimited);
    try cwd.writeFile(init.io, .{ .sub_path = args[2], .data = try stripped(gpa, module) });
}

fn stripped(gpa: std.mem.Allocator, module: []const u8) ![]const u8 {
    const header_len = 8;
    if (!std.mem.startsWith(u8, module, "\x00asm")) return error.NotAWasmModule;
    var reader: std.Io.Reader = .fixed(module);
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(gpa, try reader.take(header_len));
    while (reader.seek < module.len) {
        const start = reader.seek;
        const id = try reader.takeByte();
        const body = try reader.take(try reader.takeLeb128(u32));
        if (id == 0 and try isDebug(body)) continue;
        try out.appendSlice(gpa, module[start..reader.seek]);
    }
    return out.items;
}

/// Whether a custom section is one of DWARF's, by its name.
fn isDebug(body: []const u8) !bool {
    var reader: std.Io.Reader = .fixed(body);
    const name = try reader.take(try reader.takeLeb128(u32));
    return std.mem.startsWith(u8, name, ".debug_");
}
