//! One run of Lua: a state, the functions a script is given in it, and the
//! limits on what it does.
//!
//! In a script a term is a light userdata that holds the term's id, with
//! one metatable for all of them: comparing two terms, or using one as the
//! key of a table, costs nothing, and `t.head`, `t[i]`, `#t` read it. The
//! terms an index's function gets of a rule are marked (`rule_bit`): they
//! are of a theorem of their own.
//!
//! A proof is a table: the premises at 1, 2, .., the variables under their
//! names, and at 0 what it is, the name of the rule or, for a citation, its
//! place in `Host.cited`.
//!
//! A function for scripts is written as `fn (*Host) !c_int`, which works on
//! the Lua stack and returns how many values on top of it are its results.
//! `wrapped` makes it one Lua can call. It turns an error into Lua's, which
//! ends the run: scripts have no `pcall`.

const std = @import("std");
const c = @import("./c.zig");
const State = c.State;
const tactic = @import("../../tactic/api.zig");
const Refs = @import("../../tactic/refs.zig");
const indexes_mod = @import("../../tactic/indexes.zig");
const Indexes = indexes_mod.Indexes;
const ProofScript = @import("../../proof_script.zig");
const Ref = ProofScript.Ref;
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const TermDecl = @import("../../env.zig").TermDecl;
const RuleDecl = @import("../../env.zig").RuleDecl;
const SurfaceExpr = @import("../../surface_expr.zig");
const ViewTrace = @import("../../view_trace.zig");
const Diag = @import("../../diag.zig");
const Holes = @import("../../compiler/holes.zig");
const OpenTerms = @import("../../compiler/inference/open_terms.zig");
const Vars = @import("../../compiler/vars.zig");
const MathReader = @import("../../math_reader.zig").MathReader;
const Debug = @import("../../debug.zig");
const text_util = @import("../../text_util.zig");

/// A script file, compiled.
pub const Chunk = struct {
    /// The file's name, for messages.
    label: []const u8,
    code: []const u8,
};

/// The bytes a run may hold in Lua.
pub const max_memory = 128 * 1024 * 1024;
/// Lua instructions between two charges for them.
const work_interval = 1000;
/// What a call of a host function costs, in instructions.
const call_cost = 50;
/// The Lua instructions the function of an index may take for one rule or
/// fact. They are no call's work: which call they fall to is chance.
const index_work = 1_000_000;
/// The stack slots every host function may use without asking.
const stack_reserve = 20;
/// Set in the light userdata of a rule's term.
const rule_bit: usize = 1 << (@bitSizeOf(usize) - 1);
/// Longer strings Lua makes anew each time, and shorter ones only when it
/// has not met them since it last collected its garbage.
const max_short_string = 40;
/// What Lua puts in front of a string's bytes, and after them.
const string_overhead = 8 + 2 * @sizeOf(usize) + 1;
/// How much of what a tactic printed is shown: the end of it.
const max_shown_output = 2000;
/// How much of a term or of a text the host's messages show.
const max_shown_term = 400;
/// The bytes a string may take for the work of an instruction.
const bytes_per_work = 16;

const Error = error{
    /// The script is at fault: `Host.message` says how.
    Script,
    /// The run is to end: `Host.end` says why.
    Ended,
};

/// The indexes scripts keep of a theory's rules, as a provider state. A
/// copy starts empty: it is filled in again when a call asks.
pub const RuleIndexes = struct {
    indexes: ?Indexes = null,

    pub const state_spec = tactic.stateSpec(RuleIndexes);

    pub fn clone(_: *const RuleIndexes, _: std.mem.Allocator) std.mem.Allocator.Error!RuleIndexes {
        return .{};
    }

    fn of(states: *const tactic.States) *Indexes {
        const self = states.get(RuleIndexes).?;
        if (self.indexes == null) self.indexes = .{ .allocator = states.allocator };
        return &self.indexes.?;
    }
};

/// What an index is of.
const Indexed = enum { rules, facts };

pub const Host = struct {
    /// Everything the run makes, the Lua state included, which is not
    /// closed: it goes with the allocator's owner.
    work: std.mem.Allocator,
    /// Null while the scripts are loaded, when there is no theory.
    site: ?*tactic.Site = null,
    /// Lua instructions the run may still take.
    work_left: u64,
    /// Bytes the run may still hold in Lua. A recursion without end meets
    /// Lua's own limit first, whose error names its line.
    memory_left: usize = max_memory,
    /// Lua was refused memory because no work was left to fill it.
    starved: bool = false,
    /// An error ends the run: making its message is no more of its work.
    raised: bool = false,

    /// While the scripts are loaded: the tactics there are without them.
    taken: ?*const tactic.Registry = null,

    /// The chunks that are run, by which `placeOf` knows a place.
    chunks: usize = 0,
    /// The chunk that runs, or ran last, outside a tactic.
    running: usize = 0,
    /// The tactics the scripts defined, by name.
    defined: std.ArrayListUnmanaged([]const u8) = .empty,
    /// What `call` proved the goal with, and the lines in front of it.
    result: ?Ref = null,
    lines: std.ArrayListUnmanaged(tactic.NewLine) = .empty,
    /// What the tactic printed, or the end of it: `output`.
    printed: std.ArrayListUnmanaged(u8) = .empty,

    lua: *State = undefined,
    message: []const u8 = "",
    end: ?End = null,
    /// An error of the host itself.
    fault: ?anyerror = null,
    /// The citations the script holds as proofs.
    cited: std.ArrayListUnmanaged(Ref) = .empty,
    labels: ?ProofScript.FreshLabels = null,
    /// How variables are written, for the first `named` of the theorem's
    /// dummies.
    names: ?ViewTrace.DiagNames = null,
    named: usize = 0,
    /// The chunks have run, and with them every `rule_index`, `fact_index`.
    in_tactic: bool = false,
    /// How many indexes of each kind the scripts have made so far. As they
    /// run alike in every call, an index is known by its place among them.
    index_counts: std.EnumArray(Indexed, usize) = .initFill(0),
    /// Set while an index's function runs: what to go back to.
    indexing: ?struct { theorem: *TheoremContext, work_left: u64, names: ?ViewTrace.DiagNames, named: usize } = null,
    /// The index is one of rules: `site.theorem` is the rule's own.
    of_rule: bool = false,
    /// The lookups the script goes through.
    lookups: std.ArrayListUnmanaged(Indexes.Members) = .empty,

    pub const End = union(enum) {
        done,
        /// The tactic returned nothing.
        miss,
        /// `fail`, with its message.
        failed: []const u8,
        /// The script has an error.
        broken: Place,
        stopped: enum { work, memory },
    };

    /// Lua's message and where in the scripts it is from: both null, or
    /// neither.
    pub const Place = struct {
        chunk: ?usize = null,
        line: ?usize = null,
        message: []const u8,
    };

    /// Compile `chunks`, whose code is their source, and run them for the
    /// names of the tactics they define.
    pub fn load(self: *Host, chunks: []Chunk) !End {
        try self.open(chunks.len);
        const l = self.lua;
        for (chunks, 0..) |*chunk, index| {
            self.running = index;
            // Lua starts a message with the name of the chunk and the line.
            // The name is the chunk's index, which `placed` reads back; a
            // file's name Lua might shorten.
            var name: [24]u8 = undefined;
            const shown = std.fmt.bufPrintSentinel(&name, "={d}", .{index}, 0) catch unreachable;
            if (c.luaL_loadbufferx(l, chunk.code.ptr, chunk.code.len, shown.ptr, "t") != c.ok) {
                return .{ .broken = try self.placed(c.string(l, -1).?) };
            }
            var code: Dump = .{ .allocator = self.work };
            if (c.lua_dump(l, Dump.write, &code, 0) != 0) return error.OutOfMemory;
            chunk.code = code.bytes.items;
            c.lua_settop(l, 0);
        }
        return try self.protected(chunks, null);
    }

    /// Run the tactic `name` of `chunks`, which `load` compiled.
    pub fn call(self: *Host, chunks: []const Chunk, name: []const u8) !End {
        try self.open(chunks.len);
        return try self.protected(chunks, name);
    }

    fn open(self: *Host, chunks: usize) !void {
        self.chunks = chunks;
        self.lua = c.lua_newstate(allocate, self) orelse return error.OutOfMemory;
        c.extra(self.lua).* = self;
        c.lua_sethook(self.lua, countWork, c.mask_count, work_interval);
    }

    /// All of a run that can raise an error, under one protected call.
    fn protected(self: *Host, chunks: []const Chunk, name: ?[]const u8) !End {
        const l = self.lua;
        var program: Program = .{ .chunks = chunks, .tactic = name };
        c.lua_pushcclosure(l, explain, 0);
        c.lua_pushcclosure(l, wrapped(Program.run), 0);
        c.lua_pushlightuserdata(l, &program);
        const status = c.lua_pcallk(l, 1, 0, 1, 0, null);
        if (status == c.ok) return self.end orelse .done;
        if (self.fault) |err| return err;
        if (self.end) |end| return end;
        if (status == c.error_memory) return self.outOfMemory();
        return .{ .broken = try self.placed(c.string(l, -1).?) };
    }

    fn outOfMemory(self: *const Host) End {
        return .{ .stopped = if (self.starved) .work else .memory };
    }

    fn placed(self: *Host, text: []const u8) !Place {
        const message = try self.work.dupe(u8, text);
        return self.placeOf(message) orelse .{ .message = message };
    }

    /// `text`, Lua's message, with the place it starts with taken apart:
    /// `1:12: ..` is of line 12 of the second chunk. Null when it has none.
    fn placeOf(self: *const Host, text: []const u8) ?Place {
        var parts = std.mem.splitScalar(u8, text, ':');
        const chunk = std.fmt.parseInt(usize, parts.first(), 10) catch return null;
        const line = std.fmt.parseInt(usize, parts.next() orelse "", 10) catch return null;
        // A script can raise any text.
        if (chunk >= self.chunks or line == 0) return null;
        return .{ .chunk = chunk, .line = line, .message = std.mem.trimStart(u8, parts.rest(), " ") };
    }

    /// What the tactic printed, or as much of its end as is shown.
    pub fn output(self: *const Host) []const u8 {
        const all = self.printed.items;
        if (all.len <= max_shown_output) return all;
        const end = all[all.len - max_shown_output ..];
        // From the start of a line, if one starts there.
        return if (std.mem.findScalar(u8, end[0 .. end.len - 1], '\n')) |at| end[at + 1 ..] else end;
    }

    /// The theory a tactic runs in.
    fn theory(self: *Host) !*tactic.Site {
        return self.site orelse self.wrong("the theory can be used only inside a tactic", .{});
    }

    /// The theory, for what makes terms or depends on the call: an entry of
    /// an index is to be the same whichever call makes it.
    fn callSite(self: *Host) !*tactic.Site {
        if (self.indexing != null) return self.onlyGiven();
        return try self.theory();
    }

    fn onlyGiven(self: *Host) anyerror {
        return self.wrong("the function of an index can only read what it is given", .{});
    }

    fn wrong(self: *Host, comptime format: []const u8, args: anytype) anyerror {
        self.message = try std.fmt.allocPrint(self.work, format, args);
        return Error.Script;
    }

    fn finish(self: *Host, end: End) Error {
        self.end = end;
        return Error.Ended;
    }

    fn spend(self: *Host, amount: u64) !void {
        if (amount > self.work_left) {
            if (self.indexing != null) return self.indexOverspent();
            return self.finish(.{ .stopped = .work });
        }
        self.work_left -= amount;
    }

    fn indexOverspent(self: *Host) anyerror {
        return self.wrong("the function of an index does too much work", .{});
    }

    /// Room for `count` more values than `stack_reserve`.
    fn reserve(self: *Host, count: usize) !void {
        const slots = std.math.cast(c_int, count + stack_reserve) orelse return error.OutOfMemory;
        if (c.lua_checkstack(self.lua, slots) == 0) return self.wrong("stack overflow", .{});
    }

    /// `show`, cut short: a long term would bury the message it is in.
    fn brief(self: *Host, expr: ExprId) ![]const u8 {
        return text_util.shortened(self.work, try self.show(expr), max_shown_term);
    }

    /// `expr` for the user.
    fn show(self: *Host, expr: ExprId) ![]const u8 {
        const site = try self.theory();
        return try ViewTrace.formatExprNamed(self.work, site.theorem, site.context.env, try self.diagNames(), expr);
    }

    /// `expr` as a proof writes it; null when it has a hole or a variable
    /// with no name, or is too long.
    fn source(self: *Host, expr: ExprId) !?[]const u8 {
        const site = try self.theory();
        const text = try ViewTrace.formatExprSource(self.work, site.theorem, site.context.env, try self.diagNames(), expr);
        try self.spend(if (text) |written| written.len else 0);
        return text;
    }

    fn diagNames(self: *Host) !*const ViewTrace.DiagNames {
        const site = try self.theory();
        const dummies = site.theorem.theorem_dummies.items.len;
        if (self.names == null or self.named != dummies) {
            self.names = try .build(self.work, site.theorem, site.context.parser, site.theorem_vars);
            self.named = dummies;
        }
        return &self.names.?;
    }

    fn sortOf(self: *Host, expr: ExprId) ![]const u8 {
        const site = try self.theory();
        return try SurfaceExpr.exprIdSortName(site.theorem, site.context.env, expr);
    }

    /// The value at `at` as the key of an index; null when it is nil or
    /// false. A string is Lua's, and there while the value is.
    fn keyAt(self: *Host, at: c_int) !?indexes_mod.Key {
        const l = self.lua;
        switch (c.lua_type(l, at)) {
            .nil => return null,
            .boolean => if (c.lua_toboolean(l, at) == 0) return null,
            .string => return .{ .text = c.string(l, at).? },
            .light_userdata => return .{ .term = try self.termAt(at, "") },
            .number => if (c.lua_isinteger(l, at) != 0) return .{ .number = c.lua_tointegerx(l, at, null) },
            else => {},
        }
        return self.wrong("a {s} is no key of an index", .{c.typeName(l, at)});
    }

    /// Call the function of an index under the `count` arguments on top of
    /// the stack, which are terms of `theorem`, the rule's own if `of_rule`.
    /// The key is left on the stack.
    fn keyBy(self: *Host, theorem: *TheoremContext, count: usize) !?indexes_mod.Key {
        const site = self.site.?;
        self.indexing = .{
            .theorem = site.theorem,
            .work_left = self.work_left,
            .names = self.names,
            .named = self.named,
        };
        self.work_left = index_work;
        if (self.of_rule) {
            site.theorem = theorem;
            self.names = .{ .parser = site.context.parser };
            self.named = 0;
        }
        const function = c.lua_gettop(self.lua) - @as(c_int, @intCast(count));
        c.lua_pushcclosure(self.lua, explain, 0);
        c.lua_insert(self.lua, function);
        const status = c.lua_pcallk(self.lua, @intCast(count), 1, function, 0, null);
        const key: anyerror!?indexes_mod.Key = if (status == c.ok) self.keyAt(-1) else null;
        const outside = self.indexing.?;
        self.indexing = null;
        self.work_left = outside.work_left;
        if (self.of_rule) {
            site.theorem = outside.theorem;
            self.names = outside.names;
            self.named = outside.named;
            self.of_rule = false;
        }
        if (status == c.error_memory) {
            if (self.starved) return self.indexOverspent();
            return self.finish(self.outOfMemory());
        }
        // The error goes on as it was.
        if (status != c.ok) _ = c.lua_error(self.lua);
        return key;
    }

    fn pushCited(self: *Host, ref: Ref) !void {
        try self.cited.append(self.work, ref);
        c.lua_createtable(self.lua, 0, 1);
        c.lua_pushinteger(self.lua, @intCast(self.cited.items.len - 1));
        c.lua_rawseti(self.lua, -2, 0);
    }

    fn termAt(self: *Host, at: c_int, what: []const u8) !ExprId {
        if (c.lua_type(self.lua, at) != .light_userdata) {
            return self.wrong("{s} is a {s}, not a term", .{ what, c.typeName(self.lua, at) });
        }
        const bits = @intFromPtr(c.lua_touserdata(self.lua, at).?);
        const id = (bits & ~rule_bit) - 1;
        const of_rule = bits & rule_bit != 0;
        if (of_rule and !self.of_rule) {
            return self.wrong("a term of a rule can be used only by the index's function that is given it", .{});
        }
        // What the function kept of another rule may name none of this one's.
        if (of_rule != self.of_rule or id >= self.site.?.theorem.interner.count()) return self.onlyGiven();
        return @intCast(id);
    }

    fn pushTerm(self: *Host, expr: ExprId) void {
        // A null pointer is no address a pointer type can hold.
        const bits = @as(usize, expr) + 1;
        c.lua_pushlightuserdata(self.lua, @ptrFromInt(if (self.of_rule) bits | rule_bit else bits));
    }

    /// Refuse the key at `at` if its place in a table is chance.
    fn orderedKey(self: *Host, at: c_int) !void {
        switch (c.lua_type(self.lua, at)) {
            .table, .function => return self.wrong(
                "the pairs of a table with a {s} as a key have no fixed order",
                .{c.typeName(self.lua, at)},
            ),
            else => {},
        }
    }

    fn textAt(self: *Host, at: c_int, what: []const u8) ![]const u8 {
        return c.string(self.lua, at) orelse
            self.wrong("{s} is a {s}, not a string", .{ what, c.typeName(self.lua, at) });
    }

    /// Whether the value on top of the stack is a proof.
    fn isProof(self: *Host) bool {
        const l = self.lua;
        if (c.lua_type(l, -1) != .table) return false;
        defer c.pop(l, 1);
        return c.lua_rawgeti(l, -1, 0) != .nil;
    }

    /// The proof on top of the stack, `depth` applications into another.
    fn proof(self: *Host, depth: usize) !Ref {
        const l = self.lua;
        if (!self.isProof()) return self.wrong("a {s} is no proof", .{c.typeName(l, -1)});
        if (depth == ProofScript.max_inline_depth) return self.wrong(
            "the proof nests more than {d} steps; give some a line of their own with have",
            .{ProofScript.max_inline_depth},
        );
        try self.spend(call_cost);
        try self.reserve(0);
        const table = c.lua_gettop(l);
        // A script can write any value there itself.
        _ = c.lua_rawgeti(l, table, 0);
        if (c.lua_isinteger(l, -1) != 0) {
            const place = std.math.cast(usize, c.lua_tointegerx(l, -1, null)) orelse self.cited.items.len;
            if (place >= self.cited.items.len) return self.wrong("this is no proof", .{});
            c.lua_settop(l, table);
            return self.cited.items[place];
        }
        const name = try self.work.dupe(u8, c.string(l, -1) orelse
            return self.wrong("this is no proof", .{}));
        c.lua_settop(l, table);

        const refs = try self.work.alloc(Ref, @intCast(c.lua_rawlen(l, table)));
        for (refs, 1..) |*ref, place| {
            _ = c.lua_rawgeti(l, table, @intCast(place));
            ref.* = try self.proof(depth + 1);
            c.lua_settop(l, table);
        }
        var bindings: std.ArrayListUnmanaged(ProofScript.ArgBinding) = .empty;
        var search_params: std.ArrayListUnmanaged(ProofScript.SearchParam) = .empty;
        c.lua_pushnil(l);
        while (c.lua_next(l, table) != 0) : (c.lua_settop(l, table + 1)) {
            const key = c.string(l, -2) orelse continue;
            const variable = try self.work.dupe(u8, key);
            if (c.lua_isinteger(l, -1) != 0) {
                try search_params.append(self.work, .{
                    .name = variable,
                    .name_span = no_span,
                    .value = std.math.cast(u64, c.lua_tointegerx(l, -1, null)) orelse
                        return self.wrong("{s} of {s} is negative", .{ variable, name }),
                    .value_span = no_span,
                    .span = no_span,
                });
                continue;
            }
            const value = try self.termAt(-1, variable);
            // What the script does not know, the checker is to find.
            if ((try self.theory()).theorem.containsPlaceholder(value)) continue;
            try bindings.append(self.work, .{
                .name = variable,
                .name_span = no_span,
                .formula = .{
                    .text = try self.source(value) orelse return self.wrong(
                        "{s} of {s} cannot be written: it is too long or has a variable with no name",
                        .{ variable, name },
                    ),
                    .span = no_span,
                },
                .span = no_span,
            });
        }
        c.lua_settop(l, table);
        return .{ .application = .{
            .rule_name = name,
            .rule_span = no_span,
            .arg_bindings = bindings.items,
            .search_params = search_params.items,
            .refs = refs,
            .span = no_span,
        } };
    }
};

const no_span: ProofScript.Span = .{ .start = 0, .end = 0 };

/// What one protected call runs: the chunks, then a tactic they define.
const Program = struct {
    chunks: []const Chunk,
    tactic: ?[]const u8,

    fn run(self: *Host) !c_int {
        const l = self.lua;
        const program: *const Program = @ptrCast(@alignCast(c.lua_touserdata(l, 1).?));
        try setUp(self);
        for (program.chunks, 0..) |chunk, index| {
            self.running = index;
            // Compiled code has its chunk's name in it.
            if (c.luaL_loadbufferx(l, chunk.code.ptr, chunk.code.len, "", "b") != c.ok) {
                return c.lua_error(l);
            }
            c.lua_callk(l, 0, 0, 0, null);
        }
        self.in_tactic = true;
        const name = program.tactic orelse return 0;
        const site = try self.theory();

        const goal = try goalOf(site) orelse return self.finish(.{
            .failed = "the line does not say what its goal is",
        });
        _ = c.lua_getfield(l, c.registry, tactics_key);
        c.pushString(l, name);
        if (c.lua_rawget(l, -2) != .function) {
            return self.wrong("the script defines {s} only without a theory", .{name});
        }
        self.pushTerm(goal);
        const refs = site.marker.refs;
        try self.reserve(refs.len);
        c.lua_createtable(l, @intCast(refs.len), 0);
        for (refs, 1..) |ref, place| {
            try self.pushCited(ref);
            c.lua_rawseti(l, -2, @intCast(place));
        }
        c.lua_setglobal(l, "cited");
        for (refs) |ref| switch (ref) {
            // A proof whose statement is not known before it is checked.
            .application => c.lua_pushboolean(l, 0),
            .hyp, .line => self.pushTerm(Refs.sourceRefExpr(site.context, site.theorem, ref) catch |err|
                return self.finish(.{ .failed = Diag.errorSummary(err) })),
        };
        c.lua_callk(l, @intCast(1 + refs.len), 1, 0, null);
        if (c.lua_type(l, -1) == .nil) return self.finish(.miss);
        if (!self.isProof()) return self.wrong("{s} returned a {s}, not a proof", .{ name, c.typeName(l, -1) });
        const found = try self.proof(0);
        if (site.path.len == 0 and found != .application) {
            return self.wrong("{s} proved a line with a citation; a line needs a rule", .{name});
        }
        self.result = found;
        return 0;
    }

    fn goalOf(site: *tactic.Site) !?ExprId {
        if (site.path.len != 0) return if (site.inline_expectation) |slot| slot.query else null;
        return switch (site.line_goal) {
            .concrete => |expr| expr,
            .holey => |surface| try Holes.internWithLineHoles(site.theorem, site.context.env, surface),
            else => null,
        };
    }
};

/// The registry's table of the tactics defined so far, by name.
const tactics_key = "aufbau.tactics";

fn setUp(self: *Host) !void {
    const l = self.lua;
    c.luaL_requiref(l, "_G", c.luaopen_base, 1);
    c.luaL_requiref(l, "table", c.luaopen_table, 1);
    c.pop(l, 2);
    // Left out of the base library: what reads files and compiles code, what
    // writes to the terminal (`print` is the host's), what shows the garbage
    // collector at work, and what goes on after an error, a spent limit among
    // them. `setMetatable` and `charged` see to the rest of what it has.
    inline for (.{ "collectgarbage", "dofile", "load", "loadfile", "pcall", "warn", "xpcall" }) |name| {
        c.lua_pushnil(l);
        c.lua_setglobal(l, name);
    }
    inline for (.{
        .{ "fact_index", makeIndex(.facts) },
        .{ "fail", fail },
        .{ "given", given },
        .{ "have", have },
        .{ "match", match },
        .{ "next", next },
        .{ "pairs", pairs },
        .{ "parse", parse },
        .{ "print", print },
        .{ "rule_index", makeIndex(.rules) },
        .{ "tactic", define },
        .{ "tostring", toText },
        .{ "unfold", unfold },
    }) |entry| {
        c.lua_pushcclosure(l, wrapped(entry[1]), 0);
        c.lua_setglobal(l, entry[0]);
    }
    _ = c.lua_getglobal(l, "setmetatable");
    c.lua_pushcclosure(l, wrapped(setMetatable), 1);
    c.lua_setglobal(l, "setmetatable");
    _ = c.lua_getglobal(l, "table");
    inline for (@typeInfo(TableFunction).@"enum".field_names) |name| {
        _ = c.lua_getfield(l, -1, name);
        c.lua_pushcclosure(l, wrapped(charged(@field(TableFunction, name))), 1);
        c.lua_setfield(l, -2, name);
    }
    c.pop(l, 1);
    inline for (.{ .{ "call", tacticNamed }, .{ "rule", ruleNamed }, .{ "term", termNamed } }) |entry| {
        c.lua_createtable(l, 0, 0);
        c.lua_createtable(l, 0, 2);
        c.lua_pushcclosure(l, wrapped(entry[1]), 0);
        c.lua_setfield(l, -2, "__index");
        lock(l);
        _ = c.lua_setmetatable(l, -2);
        c.lua_setglobal(l, entry[0]);
    }
    c.lua_createtable(l, 0, 0);
    c.lua_setfield(l, c.registry, tactics_key);

    // The metatable of every light userdata, that is, of every term.
    c.lua_pushlightuserdata(l, null);
    c.lua_createtable(l, 0, 4);
    inline for (.{ .{ "__index", termIndex }, .{ "__len", termLen }, .{ "__tostring", termText } }) |entry| {
        c.lua_pushcclosure(l, wrapped(entry[1]), 0);
        c.lua_setfield(l, -2, entry[0]);
    }
    lock(l);
    _ = c.lua_setmetatable(l, -2);
    c.pop(l, 1);
}

/// Keep the metatable on top of the stack from scripts.
fn lock(l: *State) void {
    c.lua_pushboolean(l, 0);
    c.lua_setfield(l, -2, "__metatable");
}

fn hostOf(l: *State) *Host {
    return @ptrCast(@alignCast(c.extra(l).*.?));
}

/// `f` as a function Lua can call.
fn wrapped(comptime f: anytype) c.Function {
    return struct {
        fn run(l: *State) callconv(.c) c_int {
            const self = hostOf(l);
            return attempt(self) catch |err| raise(self, err);
        }
        fn attempt(self: *Host) !c_int {
            try self.reserve(0);
            try self.spend(call_cost);
            return try f(self);
        }
    }.run;
}

/// Raise `err` in Lua; `explain` says where. No Zig frame between here and
/// the protected call may have anything left to do.
fn raise(self: *Host, err: anyerror) c_int {
    const l = self.lua;
    self.raised = true;
    switch (err) {
        Error.Script => c.pushString(l, self.message),
        Error.Ended => c.lua_pushnil(l),
        else => {
            self.fault = err;
            c.lua_pushnil(l);
        },
    }
    return c.lua_error(l);
}

/// The message handler of every protected call, which runs where the error
/// was raised: the error as a message that starts with a place. An error
/// raised in a function that is not the script's own has none, nor has one
/// raised with no level; it gets the line the script had come to.
fn explain(l: *State) callconv(.c) c_int {
    const self = hostOf(l);
    // It ends the run, whoever raised it.
    self.raised = true;
    if (self.end != null or self.fault != null) return 1;
    const message = explained(self) catch |err| {
        self.fault = err;
        return 1;
    };
    c.lua_settop(l, 0);
    if (self.placeOf(message) == null) {
        var call: c.Debug = undefined;
        var level: c_int = 1;
        while (c.lua_getstack(l, level, &call) != 0) : (level += 1) {
            c.luaL_where(l, level);
            if (c.string(l, 1).?.len != 0) break;
            c.lua_settop(l, 0);
        }
    }
    c.pushString(l, message);
    c.lua_concat(l, c.lua_gettop(l));
    return 1;
}

/// The error at 1 as a message.
fn explained(self: *Host) ![]const u8 {
    const l = self.lua;
    const message = c.string(l, 1) orelse
        return try std.fmt.allocPrint(self.work, "an error that is a {s}, not a message", .{c.typeName(l, 1)});
    // Lua's name for the type of terms, of which scripts have no other value.
    return try std.mem.replaceOwned(u8, self.work, message, "userdata value", "term value");
}

fn countWork(l: *State, _: *anyopaque) callconv(.c) void {
    const self = hostOf(l);
    self.spend(work_interval) catch |err| {
        _ = raise(self, err);
    };
}

/// Lua's allocator: the run's own, up to the memory limit. At the limit Lua
/// collects its garbage and asks again, so what counts is what a script
/// still holds.
///
/// A string is charged for by its length, as one instruction can make it.
/// Nothing else is: the sizes of other things, and whether a short string is
/// there already, are not the same on every machine, and a limit has to be.
fn allocate(ctx: ?*anyopaque, from: ?*anyopaque, old_len: usize, len: usize) callconv(.c) ?*anyopaque {
    const self: *Host = @ptrCast(@alignCast(ctx.?));
    const alignment = 16;
    const old: []align(alignment) u8 = if (from) |ptr|
        @as([*]align(alignment) u8, @ptrCast(@alignCast(ptr)))[0..old_len]
    else
        &.{};
    if (len > old.len and len - old.len > self.memory_left) return null;
    const written = if (from == null and old_len == @backingInt(c.Type.string)) len - string_overhead else 0;
    const work = if (written > max_short_string and !self.raised) written / bytes_per_work else 0;
    if (work > self.work_left) {
        self.starved = true;
        return null;
    }
    const new = self.work.realloc(old, len) catch return null;
    self.work_left -= work;
    self.memory_left = self.memory_left + old.len - len;
    return if (len == 0) null else new.ptr;
}

/// Collects a chunk's compiled code.
const Dump = struct {
    allocator: std.mem.Allocator,
    bytes: std.ArrayListUnmanaged(u8) = .empty,

    fn write(_: *State, from: [*]const u8, len: usize, ctx: ?*anyopaque) callconv(.c) c_int {
        const self: *Dump = @ptrCast(@alignCast(ctx.?));
        self.bytes.appendSlice(self.allocator, from[0..len]) catch return 1;
        return 0;
    }
};

// ---- terms ----

/// `t[i]`, `t.head`, `t.sort`, `t.kind`
fn termIndex(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.theory();
    const expr = try self.termAt(1, "this");
    const node = site.theorem.interner.node(expr).*;
    if (c.lua_isinteger(l, 2) != 0) {
        const place = std.math.cast(usize, c.lua_tointegerx(l, 2, null)) orelse return 0;
        if (node != .app or place == 0 or place > node.app.args.len) return 0;
        self.pushTerm(node.app.args[place - 1]);
        return 1;
    }
    const Field = enum { head, sort, kind };
    const key = try self.textAt(2, "the field of a term");
    switch (std.meta.stringToEnum(Field, key) orelse
        return self.wrong("a term has no field {s}", .{key})) {
        .head => {
            if (node != .app) return 0;
            c.pushString(l, site.context.env.terms.items[node.app.term_id].name);
        },
        .sort => c.pushString(l, try self.sortOf(expr)),
        .kind => c.pushString(l, switch (node) {
            .app => "app",
            .variable => "var",
            .placeholder => "hole",
        }),
    }
    return 1;
}

fn termLen(self: *Host) !c_int {
    const node = (try self.theory()).theorem.interner.node(try self.termAt(1, "this")).*;
    c.lua_pushinteger(self.lua, if (node == .app) @intCast(node.app.args.len) else 0);
    return 1;
}

fn termText(self: *Host) !c_int {
    const text = try self.show(try self.termAt(1, "this"));
    try self.spend(text.len);
    c.pushString(self.lua, text);
    return 1;
}

/// `term.add`: the function that builds an `add`, or nil when the theory
/// has no such term.
fn termNamed(self: *Host) !c_int {
    const name = try self.textAt(2, "the name of a term");
    if (self.in_tactic and !self.site.?.context.env.term_names.contains(name)) return 0;
    c.lua_pushvalue(self.lua, 2);
    return keepNamed(self, build);
}

/// `apply` as the function for the name on top of the stack, stored in the
/// table at 1 that was asked for it, so that it is made once.
///
/// Outside the tactics every name has one, for a script to keep, and it is
/// not stored. What the theory has differs from call to call, and the
/// chunks are to do the same in each (`index_counts`).
fn keepNamed(self: *Host, comptime apply: anytype) c_int {
    const l = self.lua;
    c.lua_pushcclosure(l, wrapped(apply), 1);
    if (!self.in_tactic) return 1;
    c.lua_pushvalue(l, 2);
    c.lua_pushvalue(l, -2);
    c.lua_rawset(l, 1);
    return 1;
}

fn build(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.callSite();
    const name = c.string(l, c.upvalue(1)).?;
    const id = site.context.env.term_names.get(name) orelse
        return self.wrong("there is no term {s} here", .{name});
    const decl: *const TermDecl = &site.context.env.terms.items[id];
    const count: usize = @intCast(c.lua_gettop(l));
    if (count != decl.args.len) {
        return self.wrong("arguments of {s}: {d} given, {d} needed", .{ decl.name, count, decl.args.len });
    }
    const args = try site.theorem.allocator.alloc(ExprId, count);
    for (args, decl.args, 1..) |*arg, info, place| {
        const at: c_int = @intCast(place);
        if (c.lua_type(l, at) != .light_userdata) {
            return self.wrong("argument {d} of {s} is a {s}, not a term", .{ place, decl.name, c.typeName(l, at) });
        }
        arg.* = try self.termAt(at, "");
        const sort = try self.sortOf(arg.*);
        if (!std.mem.eql(u8, sort, info.sort_name)) return self.wrong(
            "argument {d} of {s} is of sort {s}, not {s}: {s}",
            .{ place, decl.name, sort, info.sort_name, try self.brief(arg.*) },
        );
        if (info.bound and site.theorem.interner.node(arg.*).* == .app) return self.wrong(
            "argument {d} of {s} is to be a variable: {s}",
            .{ place, decl.name, try self.brief(arg.*) },
        );
    }
    self.pushTerm(try site.theorem.interner.internAppOwned(id, args));
    return 1;
}

/// `parse "a + b"`
fn parse(self: *Host) !c_int {
    const text = try self.work.dupe(u8, try self.textAt(1, "the text to parse"));
    try pushParsed(self, text);
    return 1;
}

fn pushParsed(self: *Host, text: []const u8) !void {
    const site = try self.callSite();
    try self.spend(text.len);
    const expr = parsed(site, self.work, text) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return self.wrong("cannot read $ {s} $: {s}", .{
            try text_util.shortened(self.work, text, max_shown_term),
            Diag.errorSummary(err),
        }),
    };
    self.pushTerm(expr);
}

fn parsed(site: *tactic.Site, allocator: std.mem.Allocator, text: []const u8) !ExprId {
    const vars = &site.walk.theorem_vars;
    var reader: MathReader = .init(allocator);
    try Vars.readMath(site.context.parser, site.theorem, vars, site.context.sort_vars, &reader, text);
    return try site.theorem.internParsedExpr(try site.context.parser.parseMathText(text, vars));
}

/// `given "inv"`: what the call binds with `(inv := $ .. $)`, or nil.
fn given(self: *Host) !c_int {
    const site = try self.callSite();
    const name = try self.textAt(1, "the name of an argument");
    for (site.marker.arg_bindings) |binding| {
        if (!std.mem.eql(u8, binding.name, name)) continue;
        const expr = parsed(site, self.work, binding.formula.text) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return self.finish(.{ .failed = try std.fmt.allocPrint(
                self.work,
                "cannot read {s}: {s}",
                .{ name, Diag.errorSummary(err) },
            ) }),
        };
        self.pushTerm(expr);
        return 1;
    }
    return 0;
}

/// `unfold(t, hidden..)`: the body of the definition at the head of `t`,
/// and the variables it hides, those given or else holes. Nothing when the
/// head is no definition.
fn unfold(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.callSite();
    const node = site.theorem.interner.node(try self.termAt(1, "what to unfold")).*;
    if (node != .app) return 0;
    const decl: *const TermDecl = &site.context.env.terms.items[node.app.term_id];
    const body = decl.body orelse return 0;
    const hidden = decl.dummy_args.len;
    const passed: usize = @intCast(c.lua_gettop(l) - 1);
    if (passed != 0 and passed != hidden) return self.wrong(
        "hidden variables of {s}: {d} given, {d} needed",
        .{ decl.name, passed, hidden },
    );
    try self.reserve(hidden);
    const binders = try std.mem.concat(self.work, ExprId, &.{
        node.app.args,
        try self.work.alloc(ExprId, hidden),
    });
    const variables = binders[node.app.args.len..];
    for (variables, decl.dummy_args, 2..) |*variable, info, at| {
        if (passed == 0) {
            variable.* = try site.theorem.addDepFreePlaceholderResolved(info.sort_name);
            continue;
        }
        variable.* = try self.termAt(@intCast(at), "a hidden variable");
        const sort = try self.sortOf(variable.*);
        if (!std.mem.eql(u8, sort, info.sort_name)) return self.wrong(
            "{s} hides a variable of sort {s}, not {s}",
            .{ decl.name, info.sort_name, sort },
        );
    }
    self.pushTerm(try site.theorem.instantiateTemplate(body, binders));
    for (variables) |variable| self.pushTerm(variable);
    return @intCast(1 + hidden);
}

// ---- proofs ----

fn ruleAt(self: *Host, name: []const u8) !*const RuleDecl {
    const env = (try self.theory()).context.env;
    return &env.rules.items[
        env.getRuleId(name) orelse
            return self.wrong("there is no rule {s} here", .{name})
    ];
}

/// `rule.mp`: the function that applies the rule, or nil when the theory
/// has no such rule here.
fn ruleNamed(self: *Host) !c_int {
    const name = try self.textAt(2, "the name of a rule");
    if (self.in_tactic and self.site.?.context.env.getRuleId(name) == null) return 0;
    c.lua_pushvalue(self.lua, 2);
    return keepNamed(self, applyRule);
}

/// `call.auto`: the function that proves something with the tactic `auto`,
/// which runs when the proof is checked.
fn tacticNamed(self: *Host) !c_int {
    const l = self.lua;
    const name = try self.textAt(2, "the name of a tactic");
    c.pushString(l, try std.mem.concat(self.work, u8, &.{ name, "!" }));
    return keepNamed(self, applyTactic);
}

/// `rule.mp { p, q, a = t }`: `p` and `q` prove the premises, and the
/// variable `a` is `t`. Those left out the checker finds.
fn applyRule(self: *Host) !c_int {
    const l = self.lua;
    const name = c.string(l, c.upvalue(1)).?;
    const rule = try ruleAt(self, name);
    const count = try takeProofTable(self, name);
    if (count != rule.hyps.len) {
        return self.wrong("premises of {s}: {d} given, {d} needed", .{ name, count, rule.hyps.len });
    }
    c.lua_pushnil(l);
    while (c.lua_next(l, 1) != 0) : (c.pop(l, 1)) {
        const key = c.string(l, -2) orelse continue;
        const place = for (rule.arg_names, 0..) |arg, place| {
            if (std.mem.eql(u8, arg orelse continue, key)) break place;
        } else return self.wrong("{s} has no variable {s}", .{ name, key });
        const sort = try self.sortOf(try self.termAt(-1, key));
        const wanted = rule.args[place].sort_name;
        if (!std.mem.eql(u8, sort, wanted)) {
            return self.wrong("{s} of {s} is of sort {s}, not {s}", .{ key, name, wanted, sort });
        }
    }
    return try markProof(self);
}

/// `call.auto { p, a = t, depth = 3 }`: as in `auto! (a := $ t $, depth: 3) [p]`.
fn applyTactic(self: *Host) !c_int {
    const l = self.lua;
    const name = c.string(l, c.upvalue(1)).?;
    _ = try takeProofTable(self, name);
    c.lua_pushnil(l);
    while (c.lua_next(l, 1) != 0) : (c.pop(l, 1)) {
        const key = c.string(l, -2) orelse continue;
        if (c.lua_isinteger(l, -1) == 0) _ = try self.termAt(-1, key);
    }
    return try markProof(self);
}

/// The table a rule or a tactic is applied to, alone on the stack; how many
/// proofs it lists.
fn takeProofTable(self: *Host, name: []const u8) !usize {
    const l = self.lua;
    if (c.lua_gettop(l) == 0) c.lua_createtable(l, 0, 1);
    c.lua_settop(l, 1);
    if (c.lua_type(l, 1) != .table) {
        return self.wrong("{s} takes a table, not a {s}", .{ name, c.typeName(l, 1) });
    }
    if (self.isProof()) return self.wrong("{s} got one proof; write {s} {{ p }}", .{ name, name });
    const count: usize = @intCast(c.lua_rawlen(l, 1));
    try self.spend(count);
    for (1..count + 1) |place| {
        _ = c.lua_rawgeti(l, 1, @intCast(place));
        if (!self.isProof()) return self.wrong("premise {d} of {s} is no proof", .{ place, name });
        c.pop(l, 1);
    }
    return count;
}

/// Make the table at 1 a proof by the rule or tactic the function was made
/// for, and return it.
fn markProof(self: *Host) !c_int {
    c.lua_pushvalue(self.lua, c.upvalue(1));
    c.lua_rawseti(self.lua, 1, 0);
    return 1;
}

/// `have(statement, p)`: `p` on a line of its own, and the citation of that
/// line.
fn have(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.callSite();
    const assertion = try self.termAt(1, "what to prove");
    c.lua_settop(l, 2);
    const by = switch (try self.proof(0)) {
        .application => |app| app,
        .hyp, .line => return self.wrong("this is proved already: a line needs a rule", .{}),
    };
    if (try self.source(assertion) == null) return self.wrong(
        "a line cannot state this: it is too long, or has a hole or a variable with no name: {s}",
        .{try self.brief(assertion)},
    );
    if (self.labels == null) self.labels = .{ .base = site.line.label, .used = try site.walk.blockLabels() };
    const label = try self.labels.?.next(self.work);
    try self.lines.append(self.work, .{ .label = label, .assertion = assertion, .by = by });
    try self.pushCited(.{ .line = .{ .label = label, .span = no_span } });
    return 1;
}

/// `match("mp", goal, 1, fact, ..)`: what the rule needs when it is to prove
/// `goal`, if one is given, and `fact` is its first premise: a table of its
/// premises, false for one that is not determined, with the variables that
/// are under their names. Nothing when the rule does not fit. Both are
/// compared as they are written.
fn match(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.callSite();
    const name = try self.textAt(1, "the name of a rule");
    const rule = try ruleAt(self, name);
    const values = try self.work.alloc(?ExprId, rule.args.len);
    @memset(values, null);
    const top = c.lua_gettop(l);
    if (top >= 2 and c.lua_type(l, 2) != .nil) {
        if (!site.theorem.matchTemplate(rule.concl, try self.termAt(2, "the goal"), values)) return 0;
    }
    var at: c_int = 3;
    while (at <= top) : (at += 2) {
        const place = std.math.cast(usize, c.lua_tointegerx(l, at, null)) orelse 0;
        if (place == 0 or place > rule.hyps.len) {
            return self.wrong("{s} has no such premise: it has {d}", .{ name, rule.hyps.len });
        }
        if (at == top) return self.wrong("premise {d} of {s} is given no fact", .{ place, name });
        if (!site.theorem.matchTemplate(rule.hyps[place - 1], try self.termAt(at + 1, "a fact"), values)) return 0;
    }
    c.lua_createtable(l, @intCast(rule.hyps.len), @intCast(values.len));
    for (rule.hyps, 1..) |hyp, place| {
        if (try OpenTerms.instantiateTemplateConcrete(site.theorem, hyp, values)) |premise| {
            self.pushTerm(premise);
        } else c.lua_pushboolean(l, 0);
        c.lua_rawseti(l, -2, @intCast(place));
    }
    for (values, rule.arg_names) |value, variable| {
        c.pushString(l, variable orelse continue);
        self.pushTerm(value orelse {
            c.pop(l, 1);
            continue;
        });
        c.lua_rawset(l, -3);
    }
    return 1;
}

// ---- indexes ----

/// `rule_index(function(name, conclusion, premise..) .. end)` and
/// `fact_index(function(statement) .. end)`: a function that looks up the
/// rules, or the facts, whose key is its argument. The function given says
/// what the key of one is, or nil to leave it out.
fn makeIndex(comptime of: Indexed) fn (*Host) anyerror!c_int {
    return struct {
        fn make(self: *Host) !c_int {
            const l = self.lua;
            if (self.in_tactic) return self.wrong("an index is made outside the tactics", .{});
            if (c.lua_type(l, 1) != .function) {
                return self.wrong("an index takes a function, not a {s}", .{c.typeName(l, 1)});
            }
            const count = self.index_counts.getPtr(of);
            c.lua_settop(l, 1);
            c.lua_pushinteger(l, @intCast(count.*));
            count.* += 1;
            c.lua_pushvalue(l, 1);
            c.lua_pushcclosure(l, wrapped(lookUp), 2);
            return 1;
        }

        /// `for statement, proof in facts(key) do`, `for name in rules(key)
        /// do`: the latest first.
        fn lookUp(self: *Host) !c_int {
            const l = self.lua;
            const site = try self.callSite();
            c.lua_settop(l, 1);
            const key = try self.keyAt(1) orelse
                return self.wrong("an index is asked for {s}", .{c.typeName(l, 1)});
            const which: usize = @intCast(c.lua_tointegerx(l, c.upvalue(1), null));
            const indexes = switch (of) {
                .rules => RuleIndexes.of(site.context.provider_states),
                .facts => &site.walk.fact_indexes,
            };
            const count = switch (of) {
                .rules => site.context.available_rule_count,
                .facts => site.walk.factCount(),
            };
            var member = try indexes.seen(which);
            while (member < count) : (member += 1) {
                c.lua_pushvalue(l, c.upvalue(2));
                try indexes.add(which, switch (of) {
                    .rules => try ruleKey(self, site, member),
                    .facts => try factKey(self, site, member),
                });
                c.lua_settop(l, 1);
            }
            try self.lookups.append(self.work, indexes.find(which, key));
            c.lua_pushinteger(l, @intCast(self.lookups.items.len - 1));
            // The text of the key lives as long as the function has it.
            c.lua_pushvalue(l, 1);
            c.lua_pushcclosure(l, wrapped(nextFound), 2);
            return 1;
        }

        fn nextFound(self: *Host) !c_int {
            const l = self.lua;
            const site = try self.theory();
            const place: usize = @intCast(c.lua_tointegerx(l, c.upvalue(1), null));
            const member = self.lookups.items[place].next() orelse return 0;
            switch (of) {
                .rules => {
                    c.pushString(l, site.context.env.rules.items[member].name);
                    return 1;
                },
                .facts => {
                    const fact = site.walk.fact(member);
                    self.pushTerm(fact.statement);
                    try self.pushCited(fact.ref);
                    return 2;
                },
            }
        }
    }.make;
}

/// The key the function on top of the stack gives the rule `id`. Its
/// variables are holes, in a theorem of its own, so that they are the same
/// terms in every call.
fn ruleKey(self: *Host, site: *tactic.Site, id: usize) !?indexes_mod.Key {
    const l = self.lua;
    const rule: *const RuleDecl = &site.context.env.rules.items[id];
    const theorem = try self.work.create(TheoremContext);
    theorem.* = .init(self.work);
    const binders = try self.work.alloc(ExprId, rule.args.len);
    for (binders, rule.args) |*binder, arg| {
        binder.* = try theorem.addDepFreePlaceholderResolved(arg.sort_name);
    }
    try self.reserve(rule.hyps.len);
    self.of_rule = true;
    c.pushString(l, rule.name);
    self.pushTerm(try theorem.instantiateTemplate(rule.concl, binders));
    for (rule.hyps) |hyp| self.pushTerm(try theorem.instantiateTemplate(hyp, binders));
    const key = try self.keyBy(theorem, 2 + rule.hyps.len) orelse return null;
    if (key == .term) return self.wrong("the key of a rule is a string or an integer, not a term", .{});
    theorem.deinit();
    return key;
}

fn factKey(self: *Host, site: *tactic.Site, place: usize) !?indexes_mod.Key {
    const statement = site.walk.fact(place).statement;
    self.pushTerm(statement);
    const key = try self.keyBy(site.theorem, 1) orelse return null;
    // Terms are numbered from their parts up.
    if (key == .term and key.term > statement) {
        return self.wrong("a term that is the key of a fact is to be a part of it", .{});
    }
    return key;
}

// ---- the run ----

/// `tactic("rw", function(goal, ..) .. end)`
fn define(self: *Host) !c_int {
    const l = self.lua;
    const name = try self.work.dupe(u8, try self.textAt(1, "the name of a tactic"));
    if (!isName(name)) return self.wrong("{s} cannot name a tactic", .{name});
    if (c.lua_type(l, 2) != .function) {
        return self.wrong("the tactic {s} is a {s}, not a function", .{ name, c.typeName(l, 2) });
    }
    for (self.defined.items) |other| {
        if (std.mem.eql(u8, name, other)) return self.wrong("the tactic {s} is defined twice", .{name});
    }
    if (self.taken) |registry| {
        const marker = try std.mem.concat(self.work, u8, &.{ name, "?" });
        if (registry.find(marker) != null) return self.wrong("there is already a tactic {s}", .{name});
    }
    try self.defined.append(self.work, name);
    _ = c.lua_getfield(l, c.registry, tactics_key);
    c.lua_pushvalue(l, 1);
    c.lua_pushvalue(l, 2);
    c.lua_rawset(l, -3);
    return 0;
}

/// Whether a proof can call a tactic `name`.
fn isName(name: []const u8) bool {
    if (name.len == 0 or std.ascii.isDigit(name[0])) return false;
    for (name) |char| if (!std.ascii.isAlphanumeric(char) and char != '_') return false;
    return !std.mem.eql(u8, name, "sorry") and !std.mem.eql(u8, name, "_");
}

/// `fail "why"`: end the tactic without a proof.
fn fail(self: *Host) !c_int {
    return self.finish(.{ .failed = try self.work.dupe(u8, try self.textAt(1, "the reason")) });
}

/// `print(..)`: for the author of a tactic. What it printed is shown when it
/// finds no proof, and all of it by `--debug tactics`.
fn print(self: *Host) !c_int {
    const l = self.lua;
    if (self.indexing != null) return self.onlyGiven();
    if (!self.in_tactic) return self.wrong("print is for tactics", .{});
    const count = c.lua_gettop(l);
    const start = self.printed.items.len;
    var at: c_int = 1;
    while (at <= count) : (at += 1) {
        if (at != 1) try self.printed.append(self.work, '\t');
        pushText(l, at);
        const text = c.string(l, -1).?;
        try self.spend(text.len);
        try self.printed.appendSlice(self.work, text);
        c.pop(l, 1);
    }
    Debug.traceTactics(self.site.?.compiler.debug, "{s} {s}", .{ self.site.?.marker.rule_name, self.printed.items[start..] });
    try self.printed.append(self.work, '\n');
    if (self.printed.items.len > 100 * max_shown_output) {
        self.printed.replaceRangeAssumeCapacity(0, self.printed.items.len - max_shown_output, "");
    }
    return 0;
}

/// Lua's `next`, but for the one thing it would do differently in another
/// run: a table or a function as a key is ordered by its address.
fn next(self: *Host) !c_int {
    const l = self.lua;
    if (c.lua_type(l, 1) != .table) return self.wrong("a {s} has no pairs", .{c.typeName(l, 1)});
    c.lua_settop(l, 2);
    if (c.lua_next(l, 1) == 0) {
        c.lua_pushnil(l);
        return 1;
    }
    try self.orderedKey(-2);
    return 2;
}

/// Lua's `pairs`. The keys are looked at first (`next`): a loop that ends
/// early would come to the wrong one in some runs only.
fn pairs(self: *Host) !c_int {
    const l = self.lua;
    if (c.lua_type(l, 1) != .table) return self.wrong("a {s} has no pairs", .{c.typeName(l, 1)});
    c.lua_settop(l, 1);
    c.lua_pushnil(l);
    var count: usize = 0;
    while (c.lua_next(l, 1) != 0) : (count += 1) {
        try self.orderedKey(-2);
        c.pop(l, 1);
    }
    try self.spend(count);
    c.lua_pushcclosure(l, wrapped(next), 0);
    c.lua_pushvalue(l, 1);
    c.lua_pushnil(l);
    return 3;
}

/// Lua's `setmetatable`, but for what shows when garbage is collected
/// (`__mode`), what runs then, where no limit holds and errors are lost
/// (`__gc`), and what runs after an error (`__close`).
fn setMetatable(self: *Host) !c_int {
    const l = self.lua;
    if (c.lua_type(l, 2) == .table) inline for (.{ "__gc", "__mode", "__close" }) |field| {
        c.pushString(l, field);
        if (c.lua_rawget(l, 2) != .nil) return self.wrong("a metatable cannot have " ++ field ++ " here", .{});
        c.pop(l, 1);
    };
    return stock(l);
}

/// Run the function the running one stands in for, its upvalue, in its
/// place: in its errors too, it is the one the script called.
fn stock(l: *State) c_int {
    return c.lua_tocfunction(l, c.upvalue(1)).?(l);
}

/// The functions of Lua's table library that go through a table without
/// running a Lua instruction.
const TableFunction = enum { concat, insert, move, remove, sort, unpack };

/// `of` of Lua's table library, charged for the places it goes through.
fn charged(comptime of: TableFunction) fn (*Host) anyerror!c_int {
    return struct {
        fn run(self: *Host) !c_int {
            const l = self.lua;
            if (c.lua_type(l, 1) == .table and c.luaL_getmetafield(l, 1, "__len") != .nil) {
                return self.wrong("table." ++ @tagName(of) ++ " takes no table with a __len", .{});
            }
            const len: i64 = @intCast(c.lua_rawlen(l, 1));
            const places = switch (of) {
                .concat => placesIn(integerAt(l, 3) orelse 1, integerAt(l, 4) orelse len),
                .insert => if (c.lua_gettop(l) == 3) placesIn(integerAt(l, 2) orelse len, len) else 1,
                .move => placesIn(integerAt(l, 2) orelse 1, integerAt(l, 3) orelse 0),
                .remove => placesIn(integerAt(l, 2) orelse len, len),
                .sort => @as(u64, @intCast(len)) * std.math.log2_int_ceil(u64, @intCast(@max(len, 2))),
                // Lua refuses at once what its stack cannot hold.
                .unpack => @min(placesIn(integerAt(l, 2) orelse 1, integerAt(l, 3) orelse len), 1_000_000),
            };
            try self.spend(places);
            return stock(l);
        }
    }.run;
}

/// The argument at `at` when it is an integer. What else is wrong with it,
/// Lua's own function says.
fn integerAt(l: *State, at: c_int) ?i64 {
    var is_integer: c_int = 0;
    const value = c.lua_tointegerx(l, at, &is_integer);
    return if (is_integer != 0) value else null;
}

fn placesIn(first: i64, last: i64) u64 {
    return if (last < first) 0 else @as(u64, @bitCast(last -% first)) +| 1;
}

fn toText(self: *Host) !c_int {
    pushText(self.lua, 1);
    return 1;
}

/// Push the text of the value at `at`, as Lua's `tostring` gives it but for
/// the address it would show of a table or a function.
fn pushText(l: *State, at: c_int) void {
    switch (c.lua_type(l, at)) {
        .table, .function => {
            if (c.luaL_getmetafield(l, at, "__tostring") == .nil) return c.pushString(l, c.typeName(l, at));
            c.pop(l, 1);
        },
        else => {},
    }
    _ = c.luaL_tolstring(l, at, null);
}
