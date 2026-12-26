//! The part of Lua's C API (5.4) the provider uses. Lua is linked by
//! `build.zig` (`linkLua`).
//!
//! Most functions here may raise a Lua error, which jumps over the Zig
//! frames between them and the protected call (`lua_pcallk`): no `defer` or
//! `errdefer` in those frames runs.

pub const State = opaque {};
pub const Function = *const fn (*State) callconv(.c) c_int;
pub const Hook = *const fn (*State, *anyopaque) callconv(.c) void;
/// Allocates (`from` null), moves or frees (`len` 0) a block. On an
/// allocation `old_len` is no length but the `Type` of what is made, or 0.
pub const Alloc = *const fn (
    ctx: ?*anyopaque,
    from: ?*anyopaque,
    old_len: usize,
    len: usize,
) callconv(.c) ?*anyopaque;

pub const Type = enum(c_int) {
    none = -1,
    nil,
    boolean,
    light_userdata,
    number,
    string,
    table,
    function,
    userdata,
    thread,
    _,
};

/// `lua_Debug`: about a call on the stack.
pub const Debug = extern struct {
    event: c_int,
    /// What the function goes by where it is called, null when that is not
    /// known, and what kind of name it is (`local`, `global`, ..).
    name: ?[*:0]const u8,
    name_what: [*:0]const u8,
    what: [*:0]const u8,
    /// The chunk's name, with a `=` in front.
    source: [*:0]const u8,
    source_len: usize,
    /// Where the call has come to; -1 in a function that is not a script's.
    line: c_int,
    line_defined: c_int,
    last_line_defined: c_int,
    upvalues: u8,
    params: u8,
    is_vararg: u8,
    /// Not 0 when its caller gave its own place on the stack away: `return
    /// f(x)`.
    is_tail_call: u8,
    first_transferred: c_ushort,
    transferred: c_ushort,
    short_source: [60]u8,
    call: ?*anyopaque,
};

pub const ok = 0;
pub const error_memory = 4;
pub const mask_count = 1 << 3;
pub const registry = -1_000_000 - 1000;

pub extern fn lua_newstate(Alloc, ?*anyopaque) ?*State;
pub extern fn lua_setallocf(*State, Alloc, ?*anyopaque) void;
pub extern fn lua_sethook(*State, ?Hook, mask: c_int, count: c_int) void;
pub extern fn lua_callk(*State, args: c_int, results: c_int, ctx: isize, k: ?*anyopaque) void;
pub extern fn lua_pcallk(
    *State,
    args: c_int,
    results: c_int,
    handler: c_int,
    ctx: isize,
    k: ?*anyopaque,
) c_int;
pub extern fn lua_error(*State) c_int;
/// 0 when there is no such level.
pub extern fn lua_getstack(*State, level: c_int, *Debug) c_int;
/// Fill in the fields the letters of `what` stand for.
pub extern fn lua_getinfo(*State, what: [*:0]const u8, *Debug) c_int;

pub extern fn lua_gettop(*State) c_int;
pub extern fn lua_settop(*State, c_int) void;
pub extern fn lua_checkstack(*State, c_int) c_int;
pub extern fn lua_pushvalue(*State, c_int) void;
pub extern fn lua_rotate(*State, c_int, c_int) void;
pub extern fn lua_concat(*State, c_int) void;

pub extern fn lua_type(*State, c_int) Type;
pub extern fn lua_typename(*State, Type) [*:0]const u8;
pub extern fn lua_toboolean(*State, c_int) c_int;
pub extern fn lua_isinteger(*State, c_int) c_int;
pub extern fn lua_tointegerx(*State, c_int, ?*c_int) i64;
pub extern fn lua_tolstring(*State, c_int, *usize) ?[*]const u8;
pub extern fn lua_touserdata(*State, c_int) ?*anyopaque;
pub extern fn lua_tocfunction(*State, c_int) ?Function;
pub extern fn lua_rawlen(*State, c_int) u64;

pub extern fn lua_pushnil(*State) void;
pub extern fn lua_pushboolean(*State, c_int) void;
pub extern fn lua_pushinteger(*State, i64) void;
pub extern fn lua_pushlstring(*State, [*]const u8, usize) ?[*]const u8;
pub extern fn lua_pushlightuserdata(*State, ?*anyopaque) void;
pub extern fn lua_pushcclosure(*State, Function, upvalues: c_int) void;

pub extern fn lua_createtable(*State, array: c_int, hash: c_int) void;
pub extern fn lua_setmetatable(*State, c_int) c_int;
pub extern fn lua_getglobal(*State, [*:0]const u8) Type;
pub extern fn lua_setglobal(*State, [*:0]const u8) void;
pub extern fn lua_getfield(*State, c_int, [*:0]const u8) Type;
pub extern fn lua_setfield(*State, c_int, [*:0]const u8) void;
pub extern fn lua_rawget(*State, c_int) Type;
pub extern fn lua_rawset(*State, c_int) void;
pub extern fn lua_rawgeti(*State, c_int, i64) Type;
pub extern fn lua_rawseti(*State, c_int, i64) void;
pub extern fn lua_next(*State, c_int) c_int;

pub extern fn luaL_loadbufferx(
    *State,
    [*]const u8,
    usize,
    name: [*:0]const u8,
    mode: ?[*:0]const u8,
) c_int;
pub extern fn luaL_requiref(*State, [*:0]const u8, Function, global: c_int) void;
pub extern fn luaL_getmetafield(*State, c_int, [*:0]const u8) Type;
pub extern fn luaL_tolstring(*State, c_int, ?*usize) ?[*]const u8;
pub extern fn luaL_where(*State, level: c_int) void;
pub extern fn luaopen_base(*State) c_int;
pub extern fn luaopen_table(*State) c_int;

/// The index of the running function's `n`th upvalue, from 1.
pub fn upvalue(n: c_int) c_int {
    return registry - n;
}

/// The pointer-sized cell Lua keeps in front of a state for its host.
pub fn extra(l: *State) *?*anyopaque {
    return @ptrFromInt(@intFromPtr(l) - @sizeOf(?*anyopaque));
}

/// Move the value on top of the stack to `at`.
pub fn lua_insert(l: *State, at: c_int) void {
    lua_rotate(l, at, 1);
}

pub fn pop(l: *State, n: c_int) void {
    lua_settop(l, -n - 1);
}

pub fn pushString(l: *State, text: []const u8) void {
    _ = lua_pushlstring(l, text.ptr, text.len);
}

/// The string at `at`, which lives while it is on the stack. Null for any
/// other value, a number included.
pub fn string(l: *State, at: c_int) ?[]const u8 {
    if (lua_type(l, at) != .string) return null;
    var len: usize = 0;
    const text = lua_tolstring(l, at, &len).?;
    return text[0..len];
}

/// What a script's author calls the type of the value at `at`: a light
/// userdata is a term.
pub fn typeName(l: *State, at: c_int) []const u8 {
    const of = lua_type(l, at);
    return if (of == .light_userdata) "term" else @import("std").mem.span(lua_typename(l, of));
}
