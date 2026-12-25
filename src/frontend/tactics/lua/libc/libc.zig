//! The C library Lua is linked with in the browser, where there is none:
//! what its core and its `base` and `table` libraries call, no more. The
//! root of the static library `build.zig` makes for wasm; the headers beside
//! it declare what is here and in `libc.c`.
//!
//! Lua gets its memory through the allocator it is given
//! (`../host.zig`), so `realloc` and `free` are never called. The build
//! renames them, since the wasm modules export a `free` of their own to
//! JavaScript.

const std = @import("std");

const Text = [*:0]const u8;

comptime {
    // Only in the library: the tests link the system's.
    if (!@import("builtin").is_test) {
        hide("abort", &abort);
        hide("abs", &abs);
        hide("isalnum", &isalnum);
        hide("isdigit", &isdigit);
        hide("tolower", &tolower);
        hide("toupper", &toupper);
        hide("localeconv", &localeconv);
        hide("frexp", &frexp);
        hide("ldexp", &ldexp);
        hide("pow", &pow);
        hide("strtod", &strtod);
        hide("memchr", &memchr);
        hide("strchr", &strchr);
        hide("strcmp", &strcmp);
        hide("strcoll", &strcmp);
        hide("strcpy", &strcpy);
        hide("strerror", &strerror);
        hide("strncmp", &strncmp);
        hide("strpbrk", &strpbrk);
        hide("strspn", &strspn);
        hide("strstr", &strstr);
        hide("clock", &clock);
        hide("time", &time);
        hide("lua_c_free", &unusedFree);
        hide("lua_c_realloc", &unusedRealloc);
        hide("aufbau_format_float", &formatFloat);
        hide("aufbau_format_int", &formatInt);
        hide("aufbau_format_pointer", &formatPointer);
        hide("errno", &errno);
    }
}

/// Seen by the linker, but no export of the module.
fn hide(comptime name: []const u8, comptime symbol: anytype) void {
    @export(symbol, .{ .name = name, .visibility = .hidden });
}

var errno: c_int = 0;

fn abort() callconv(.c) noreturn {
    @trap();
}

fn unusedFree(_: ?*anyopaque) callconv(.c) void {
    @trap();
}

fn unusedRealloc(_: ?*anyopaque, _: usize) callconv(.c) ?*anyopaque {
    @trap();
}

fn abs(x: c_int) callconv(.c) c_int {
    return if (x < 0) -x else x;
}

fn byte(c: c_int) u8 {
    return @truncate(@as(c_uint, @bitCast(c)));
}

fn isalnum(c: c_int) callconv(.c) c_int {
    return @intFromBool(std.ascii.isAlphanumeric(byte(c)));
}

fn isdigit(c: c_int) callconv(.c) c_int {
    return @intFromBool(std.ascii.isDigit(byte(c)));
}

fn tolower(c: c_int) callconv(.c) c_int {
    return std.ascii.toLower(byte(c));
}

fn toupper(c: c_int) callconv(.c) c_int {
    return std.ascii.toUpper(byte(c));
}

const Locale = extern struct { decimal_point: Text };
var locale: Locale = .{ .decimal_point = "." };

fn localeconv() callconv(.c) *Locale {
    return &locale;
}

/// No clock: what a script does depends on nothing but its input.
fn clock() callconv(.c) c_long {
    return 0;
}

fn time(_: ?*anyopaque) callconv(.c) c_long {
    return 0;
}

fn frexp(x: f64, exponent: *c_int) callconv(.c) f64 {
    const parts = std.math.frexp(x);
    exponent.* = parts.exponent;
    return parts.significand;
}

fn ldexp(x: f64, exponent: c_int) callconv(.c) f64 {
    return std.math.ldexp(x, exponent);
}

fn pow(x: f64, y: f64) callconv(.c) f64 {
    return std.math.pow(f64, x, y);
}

fn strtod(text: Text, end: *Text) callconv(.c) f64 {
    const all = std.mem.trimStart(u8, std.mem.span(text), &std.ascii.whitespace);
    var len = std.mem.indexOfNone(u8, all, "0123456789abcdefxpABCDEFXP.+-") orelse all.len;
    while (len != 0) : (len -= 1) {
        const value = std.fmt.parseFloat(f64, all[0..len]) catch continue;
        end.* = @ptrCast(all.ptr + len);
        return value;
    }
    end.* = text;
    return 0;
}

fn memchr(s: [*]const u8, c: c_int, len: usize) callconv(.c) ?[*]const u8 {
    return s + (std.mem.indexOfScalar(u8, s[0..len], byte(c)) orelse return null);
}

fn strchr(s: Text, c: c_int) callconv(.c) ?Text {
    const text = std.mem.span(s);
    if (byte(c) == 0) return s + text.len;
    return s + (std.mem.indexOfScalar(u8, text, byte(c)) orelse return null);
}

fn order(a: []const u8, b: []const u8) c_int {
    return switch (std.mem.order(u8, a, b)) {
        .lt => -1,
        .eq => 0,
        .gt => 1,
    };
}

fn strcmp(a: Text, b: Text) callconv(.c) c_int {
    return order(std.mem.span(a), std.mem.span(b));
}

fn strncmp(a: [*]const u8, b: [*]const u8, len: usize) callconv(.c) c_int {
    return order(upTo(a, len), upTo(b, len));
}

fn upTo(s: [*]const u8, len: usize) []const u8 {
    return s[0 .. std.mem.indexOfScalar(u8, s[0..len], 0) orelse len];
}

fn strcpy(to: [*]u8, from: Text) callconv(.c) [*]u8 {
    const text = std.mem.span(from);
    @memcpy(to[0 .. text.len + 1], from[0 .. text.len + 1]);
    return to;
}

fn strerror(_: c_int) callconv(.c) Text {
    return "error";
}

fn strpbrk(s: Text, set: Text) callconv(.c) ?Text {
    return s + (std.mem.indexOfAny(u8, std.mem.span(s), std.mem.span(set)) orelse return null);
}

fn strspn(s: Text, set: Text) callconv(.c) usize {
    const text = std.mem.span(s);
    return std.mem.indexOfNone(u8, text, std.mem.span(set)) orelse text.len;
}

fn strstr(s: Text, part: Text) callconv(.c) ?Text {
    return s + (std.mem.indexOf(u8, std.mem.span(s), std.mem.span(part)) orelse return null);
}

fn print(to: [*]u8, len: usize, comptime format: []const u8, args: anytype) c_int {
    const text = std.fmt.bufPrint(to[0 .. len - 1], format, args) catch @trap();
    to[text.len] = 0;
    return @intCast(text.len);
}

fn formatInt(to: [*]u8, len: usize, value: c_longlong) callconv(.c) c_int {
    return print(to, len, "{d}", .{value});
}

fn formatPointer(to: [*]u8, len: usize, value: usize) callconv(.c) c_int {
    return print(to, len, "0x{x}", .{value});
}

/// `value` as C's "%.14g" writes it. Not to the last digit: C rounds the
/// value, and this its shortest decimal form, so that one of fifteen digits
/// that ends in 5 may differ (`pow` may too, in its last bit). Integers,
/// which are what tactics count with, are exact in the browser as elsewhere.
fn formatFloat(to: [*]u8, len: usize, value: f64) callconv(.c) c_int {
    var scratch: [64]u8 = undefined;
    if (std.math.isNan(value)) return print(to, len, "{s}", .{if (std.math.signbit(value)) "-nan" else "nan"});
    if (std.math.isInf(value)) return print(to, len, "{s}", .{if (value < 0) "-inf" else "inf"});
    if (value == 0) return print(to, len, "{s}", .{if (std.math.signbit(value)) "-0" else "0"});

    // Fourteen digits, `d.ddddddddddddd`, and the exponent they round to.
    const text = std.fmt.bufPrint(&scratch, "{e:.13}", .{@abs(value)}) catch @trap();
    const e = std.mem.indexOfScalar(u8, text, 'e').?;
    const exponent = std.fmt.parseInt(i32, text[e + 1 ..], 10) catch @trap();
    var digits: [14]u8 = undefined;
    digits[0] = text[0];
    @memcpy(digits[1..], text[2..e]);
    const kept = std.mem.trimEnd(u8, &digits, "0");

    const sign: []const u8 = if (value < 0) "-" else "";
    if (exponent < -4 or exponent >= 14) {
        const point: []const u8 = if (kept.len > 1) "." else "";
        const mark: []const u8 = if (exponent < 0) "-" else "+";
        return print(to, len, "{s}{c}{s}{s}e{s}{d:0>2}", .{ sign, kept[0], point, kept[1..], mark, @abs(exponent) });
    }
    if (exponent < 0) {
        const zeros = "000"[0..@intCast(-exponent - 1)];
        return print(to, len, "{s}0.{s}{s}", .{ sign, zeros, kept });
    }
    const whole: usize = @intCast(exponent + 1);
    if (kept.len <= whole) return print(to, len, "{s}{s}", .{ sign, digits[0..whole] });
    return print(to, len, "{s}{s}.{s}", .{ sign, kept[0..whole], kept[whole..] });
}

test strtod {
    for ([_]struct { Text, f64, usize }{
        .{ "1.5", 1.5, 3 }, .{ "  1.5x", 1.5, 5 }, .{ "\n-2e3 ", -2000, 5 }, .{ " x", 0, 0 },
    }) |case| {
        var end: Text = undefined;
        try std.testing.expectEqual(case[1], strtod(case[0], &end));
        try std.testing.expectEqual(case[2], end - case[0]);
    }
}

test formatFloat {
    for ([_]struct { f64, []const u8 }{
        .{ 0.1, "0.1" },                    .{ 0.1 + 0.2, "0.3" },
        .{ -2.5, "-2.5" },                  .{ 100, "100" },
        .{ 1e14, "1e+14" },                 .{ 12345678901234, "12345678901234" },
        .{ 0.0001, "0.0001" },              .{ 1.25e-5, "1.25e-05" },
        .{ 1.0 / 3.0, "0.33333333333333" }, .{ 1e300, "1e+300" },
    }) |case| {
        var buf: [64]u8 = undefined;
        const len: usize = @intCast(formatFloat(&buf, buf.len, case[0]));
        try std.testing.expectEqualStrings(case[1], buf[0..len]);
    }
}
