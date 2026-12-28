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
const land = @import("../../tactic/source/land.zig");
const types = @import("../../tactic/types.zig");
const indexes_mod = @import("../../tactic/indexes.zig");
const Indexes = indexes_mod.Indexes;
const ProofScript = @import("../../proof_script.zig");
const Ref = ProofScript.Ref;
const expr_mod = @import("../../expr.zig");
const ExprId = expr_mod.ExprId;
const TheoremContext = expr_mod.TheoremContext;
const BindingValidation = @import("../../binding_validation.zig");
const FreshSelect = @import("../../compiler/fresh_select.zig");
const TemplateExpr = @import("../../rules.zig").TemplateExpr;
const TermDecl = @import("../../env.zig").TermDecl;
const RuleDecl = @import("../../env.zig").RuleDecl;
const Metadata = @import("../../compiler/metadata.zig");
const SurfaceExpr = @import("../../surface_expr.zig");
const ViewTrace = @import("../../view_trace.zig");
const pretty_print = @import("../../pretty_print.zig");
const Diag = @import("../../diag.zig");
const Holes = @import("../../compiler/holes.zig");
const OpenTerms = @import("../../compiler/inference/open_terms.zig");
const Vars = @import("../../compiler/vars.zig");
const MathReader = @import("../../math_reader.zig").MathReader;
const Debug = @import("../../debug.zig");
const text_util = @import("../../text_util.zig");
const Script = @import("../../imports.zig").Script;
const Image = @import("./image.zig").Image;

/// Lua as it is when the scripts have run and no tactic has: what every call
/// starts from. A script reaches the theory only inside a tactic, so that
/// this is the same in all of them.
pub const Prepared = struct {
    image: Image,
    lua: *State,
    /// By script, what there was when it had run. A call starts from the
    /// last script its proof has, so that no script changes what the
    /// tactics do in the theories its own imports.
    stages: []Stage,
    /// The memory of the call that runs in it, if one does. One that this
    /// call starts needs another state, `inner`, which goes with that memory.
    running: ?std.mem.Allocator = null,
    inner: ?*Prepared = null,

    const Stage = struct {
        kept: Image.Kept,
        memory_left: usize,
        /// How many tactics there were.
        defined: usize,
    };
};

/// The bytes a run may hold in Lua.
pub const max_memory = 128 * 1024 * 1024;
/// Of the calls an error came out of, how many are shown.
const max_shown_calls = 10;
/// Lua instructions between two charges for them.
const work_interval = 1000;
/// What a call of a host function costs, in instructions.
const call_cost = 50;
/// What `replace` costs for each part of the term, in instructions.
const replace_cost = 10;
/// The Lua instructions the function of an index may take for one rule or
/// fact. They are no call's work: which call they fall to is chance.
const index_work = 1_000_000;
/// What a Lua instruction is in the ticks a work budget counts, for a run
/// that is part of a check some tactic asked for.
const ticks_per_work = 5;
/// The stack slots every host function may use without asking.
const stack_reserve = 20;
/// Set in the light userdata of a rule's term. The same bit on every machine,
/// as Lua puts the keys of a table in order by the low 32.
const rule_bit: usize = 1 << 31;
/// How deep a script may nest one rule application in another. A native
/// build can check more, but not a browser (`check_stack_guard_bytes`), and
/// what a tactic finds is to be the same in both.
const max_proof_depth = 200;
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
    /// How many scripts there were for the calls it was filled in for. With
    /// another one an index's function may do something else.
    scripts: usize = 0,

    pub const state_spec = tactic.stateSpec(RuleIndexes);

    pub fn clone(_: *const RuleIndexes, _: std.mem.Allocator) std.mem.Allocator.Error!RuleIndexes {
        return .{};
    }

    fn of(states: *const tactic.States, scripts: usize) *Indexes {
        const self = states.get(RuleIndexes).?;
        if (self.scripts != scripts) {
            if (self.indexes) |*indexes| indexes.deinit();
            self.indexes = null;
            self.scripts = scripts;
        }
        if (self.indexes == null) self.indexes = .{ .allocator = states.allocator };
        return &self.indexes.?;
    }
};

/// What an index is of.
const Indexed = enum { rules, facts };

pub const Host = struct {
    /// Everything the run makes but what Lua holds (`lua_memory`).
    work: std.mem.Allocator,
    /// What the run returns is not to be in it: the next one has it again.
    lua_memory: std.mem.Allocator = undefined,
    /// Null while the scripts are loaded, when there is no theory.
    site: ?*tactic.Site = null,
    /// Lua instructions the run may still take.
    work_left: u64,
    /// What the checks `try` asks for may cost, in ticks, with all they
    /// run. A run that is part of such a check spends of that one's.
    tries_limit: u64 = 0,
    tries: ?types.GlobalBudget = null,
    /// Bytes the run may still hold in Lua. A recursion without end meets
    /// Lua's own limit first, whose error names its line.
    memory_left: usize = max_memory,
    /// Lua was refused memory because no work was left to fill it.
    starved: bool = false,
    /// An error ends the run: making its message is no more of its work.
    raised: bool = false,

    /// While the scripts are loaded: what there is without them.
    taken: ?*const tactic.Registry = null,

    /// The chunks that are run, by which `placeOf` knows a place.
    chunks: usize = 0,
    /// The chunk that runs, or ran last, outside a tactic.
    running: usize = 0,
    /// The tactics the scripts defined, by name.
    defined: std.ArrayListUnmanaged([]const u8) = .empty,
    /// While the scripts are loaded: the annotations they declared that
    /// nothing else reads, with their `@`.
    declared: std.ArrayListUnmanaged([]const u8) = .empty,
    /// What `call` proved the goal with, and the lines in front of it.
    result: ?Ref = null,
    lines: std.ArrayListUnmanaged(tactic.NewLine) = .empty,
    /// How many of the lines have been checked and stand in the walk.
    standing: usize = 0,
    /// How many facts the proof had when the tactic was called.
    facts: usize = 0,
    /// What the tactic printed, or the end of it: `output`.
    printed: std.ArrayListUnmanaged(u8) = .empty,

    lua: *State = undefined,
    message: []const u8 = "",
    /// The calls the error that ends the run came out of, the last first.
    calls: std.ArrayListUnmanaged(Call) = .empty,
    /// There were more than `max_shown_calls`.
    more_calls: bool = false,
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
    /// While the scripts are loaded: how many indexes of each kind they have
    /// made so far. An index is known by its place among them.
    index_counts: std.EnumArray(Indexed, usize) = .initFill(0),
    /// Set while an index's function runs: what to go back to.
    indexing: ?struct { theorem: *TheoremContext, work_left: u64, names: ?ViewTrace.DiagNames, named: usize } = null,
    /// The rule whose key is made, when the index is one of rules:
    /// `site.theorem` is the rule's own.
    of_rule: ?*const RuleDecl = null,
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
        stopped: enum { work, memory, tries },
    };

    /// Lua's message and where in the scripts it is from: both null, or
    /// neither.
    pub const Place = struct {
        chunk: ?usize = null,
        line: ?usize = null,
        message: []const u8,
    };

    /// A call of a script's function that an error came out of.
    const Call = struct {
        /// The function's name where it is called, if it has one there.
        name: ?[]const u8,
        defined: Line,
        /// Where it was called. After a tail call that is not on the stack
        /// any more, and this is where the last call before it was made.
        from: Line,
        tail: bool,

        fn same(self: Call, other: Call) bool {
            return std.meta.eql(self.defined, other.defined) and std.meta.eql(self.from, other.from) and
                self.tail == other.tail;
        }
    };
    const Line = struct { chunk: usize, line: usize };

    /// Compile `scripts` and run them, for the names of the tactics they
    /// define and for `prepared`, whose memory is from `keeper`.
    pub fn load(self: *Host, scripts: []const Script, keeper: std.mem.Allocator, prepared: *Prepared) !End {
        prepared.image.init(keeper);
        prepared.stages = try keeper.alloc(Prepared.Stage, scripts.len);
        self.chunks = scripts.len;
        self.lua_memory = prepared.image.allocator();
        const l = c.lua_newstate(allocate, self) orelse return error.OutOfMemory;
        self.lua = l;
        c.extra(l).* = self;
        c.lua_sethook(l, countWork, c.mask_count, work_interval);
        const start = try self.protected(setUp);
        if (start != .done) return start;
        c.lua_settop(l, 0);
        for (scripts, prepared.stages, 0..) |script, *stage, index| {
            self.running = index;
            // Lua starts a message with the name of the chunk and the line.
            // The name is the chunk's index, which `placed` reads back; a
            // file's name Lua might shorten.
            var name: [24]u8 = undefined;
            const shown = std.fmt.bufPrintSentinel(&name, "={d}", .{index}, 0) catch unreachable;
            if (c.luaL_loadbufferx(l, script.text.ptr, script.text.len, shown.ptr, "t") != c.ok) {
                return .{ .broken = try self.placed(c.string(l, -1).?) };
            }
            const end = try self.protected(runChunk);
            if (end != .done) return end;
            c.lua_settop(l, 0);
            stage.* = .{
                .kept = try prepared.image.keep(),
                .memory_left = self.memory_left,
                .defined = self.defined.items.len,
            };
        }
        prepared.lua = l;
        prepared.running = null;
        prepared.inner = null;
        return .done;
    }

    /// Run the tactic the site's marker names in `prepared`, which no other
    /// run has, as the first `scripts` of its scripts left it.
    pub fn call(self: *Host, prepared: *Prepared, scripts: usize) !End {
        prepared.running = self.work;
        defer {
            prepared.running = null;
            prepared.inner = null;
        }
        const stage = &prepared.stages[scripts - 1];
        prepared.image.restore(stage.kept, self.work);
        self.chunks = scripts;
        self.memory_left = stage.memory_left;
        self.lua_memory = prepared.image.allocator();
        self.lua = prepared.lua;
        c.extra(self.lua).* = self;
        c.lua_setallocf(self.lua, allocate, self);
        const walk = self.site.?.walk;
        self.facts = walk.factCount();
        const start = walk.mark();
        defer if (self.standing != 0) walk.rewind(start);
        return try self.protected(runTactic);
    }

    /// Call `f` with what is on the stack. All of a run that can raise an
    /// error is under this one protected call.
    fn protected(self: *Host, comptime f: anytype) !End {
        const l = self.lua;
        const count = c.lua_gettop(l);
        c.lua_pushcclosure(l, explain, 0);
        c.lua_insert(l, 1);
        c.lua_pushcclosure(l, wrapped(f), 0);
        c.lua_insert(l, 2);
        const status = c.lua_pcallk(l, count, 0, 1, 0, null);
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

    /// `message`, of an error in the scripts `files`, with the calls that led
    /// to it, a line for each.
    pub fn withCalls(self: *const Host, message: []const u8, files: []const Script) ![]const u8 {
        var out: std.ArrayListUnmanaged(u8) = .empty;
        try out.appendSlice(self.work, message);
        const calls = self.calls.items;
        var at: usize = 0;
        while (at < calls.len) {
            const each = calls[at];
            // A function that calls itself is shown once.
            const first = at;
            while (at < calls.len and calls[at].same(each)) at += 1;
            if (each.name) |name|
                try out.print(self.work, "\n    in {s}, ", .{name})
            else
                try out.print(self.work, "\n    in the function at {s}:{d}, ", .{ files[each.defined.chunk].label, each.defined.line });
            try out.print(self.work, "{s} {s}:{d}", .{
                if (each.tail) "reached from" else "called at",
                files[each.from.chunk].label,
                each.from.line,
            });
            if (at - first > 1) try out.print(self.work, " ({d} times)", .{at - first});
        }
        if (self.more_calls) try out.appendSlice(self.work, "\n    ..");
        return out.items;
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
        if (self.indexing != null) return;
        const budget = (self.site orelse return).compiler.work_budget orelse return;
        expr_mod.work_ticks_core +%= amount * ticks_per_work;
        budget.check() catch return self.finish(.{ .stopped = .tries });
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
        const text = try ViewTrace.formatExprSource(self.work, site.theorem, site.context.env, try self.diagNames(), expr, .fail);
        try self.spend(if (text) |written| written.len else 0);
        return text;
    }

    /// Why `source` gives no text for `expr`, to follow its description.
    fn whyNoSource(self: *Host, expr: ExprId) ![]const u8 {
        const site = try self.theory();
        if (site.theorem.containsPlaceholder(expr)) return "it has a hole";
        const Limit = pretty_print.Limit;
        const start = try ViewTrace.formatExprSource(self.work, site.theorem, site.context.env, try self.diagNames(), expr, .truncate) orelse
            return "it has a variable with no name";
        try self.spend(start.len);
        // Cut at its length, or complete but for what is too deep.
        if (start.len >= Limit.default_max_len) return std.fmt.comptimePrint("it is longer than {d} bytes", .{Limit.default_max_len});
        return std.fmt.comptimePrint("it is nested more than {d} deep", .{Limit.default_max_depth});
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
        if (self.of_rule != null) {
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
        if (self.of_rule != null) {
            site.theorem = outside.theorem;
            self.names = outside.names;
            self.named = outside.named;
            self.of_rule = null;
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
        if (of_rule and self.of_rule == null) {
            return self.wrong("a term of a rule can be used only by the index's function that is given it", .{});
        }
        // What the function kept of another rule may name none of this one's.
        if (of_rule != (self.of_rule != null) or id >= self.site.?.theorem.interner.count()) return self.onlyGiven();
        return @intCast(id);
    }

    /// Set the variables of `rule` that have a value, by name, in the table
    /// on top of the stack.
    fn nameVariables(self: *Host, rule: *const RuleDecl, values: []const ?ExprId) void {
        for (values, rule.arg_names) |value, name| {
            const known = value orelse continue;
            c.pushString(self.lua, name orelse continue);
            self.pushTerm(known);
            c.lua_rawset(self.lua, -3);
        }
    }

    fn pushTerm(self: *Host, expr: ExprId) void {
        // A null pointer is no address a pointer type can hold.
        const bits = @as(usize, expr) + 1;
        c.lua_pushlightuserdata(self.lua, @ptrFromInt(if (self.of_rule != null) bits | rule_bit else bits));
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

    /// A copy of a string of Lua's, which counts as work, as it takes memory
    /// that Lua knows nothing of.
    fn copyOf(self: *Host, text: []const u8) ![]const u8 {
        try self.spend(text.len / bytes_per_work);
        return try self.work.dupe(u8, text);
    }

    /// The place of the tactic's own line that `ref` cites, if it does.
    fn ownLine(self: *const Host, ref: Ref) ?usize {
        if (ref != .line) return null;
        var place = self.lines.items.len;
        while (place > 0) {
            place -= 1;
            if (std.mem.eql(u8, self.lines.items[place].label, ref.line.label)) return place;
        }
        return null;
    }

    /// What justifies the tactic's own line that `ref` cites, for the line
    /// the tactic is to prove. The last line goes: nothing else cites it.
    fn takeLine(self: *Host, ref: Ref) ?ProofScript.RuleApplication {
        const place = self.ownLine(ref) orelse return null;
        const by = self.lines.items[place].by;
        if (place + 1 == self.lines.items.len) _ = self.lines.pop();
        return by;
    }

    /// Null when the citation at 2 states `assertion`; otherwise what is
    /// wrong.
    fn whyOther(self: *Host, assertion: ExprId) !?[]const u8 {
        const site = try self.callSite();
        const ref = try self.proof(0);
        const stated = if (self.ownLine(ref)) |place|
            self.lines.items[place].assertion
        else
            try Refs.sourceRefExpr(site.context, site.theorem, ref);
        if (stated == assertion) return null;
        return try std.fmt.allocPrint(self.work, "the fact cited is {s}, not {s}", .{
            try self.brief(stated),
            try self.brief(assertion),
        });
    }

    fn unstatable(self: *Host, assertion: ExprId) ![]const u8 {
        return try std.fmt.allocPrint(
            self.work,
            "a line cannot state this, as {s}: {s}",
            .{ try self.whyNoSource(assertion), try self.brief(assertion) },
        );
    }

    /// The results of a function that found nothing: nil and `why`.
    fn refuse(self: *Host, why: []const u8) !c_int {
        try self.spend(why.len);
        c.lua_pushnil(self.lua);
        c.pushString(self.lua, why);
        return 2;
    }

    /// End the run when its tries, or those it is part of, may cost no more.
    fn checkTries(self: *Host) !void {
        self.site.?.compiler.work_budget.?.check() catch return self.finish(.{ .stopped = .tries });
    }

    /// The integer at `at`, or `default`, as a place in a text of `len`
    /// bytes, from 1.
    fn placeAt(self: *Host, at: c_int, default: i64, len: usize) !i64 {
        const place = switch (c.lua_type(self.lua, at)) {
            .none, .nil => default,
            else => integerAt(self.lua, at) orelse
                return self.wrong("a place in a text is an integer, not a {s}", .{c.typeName(self.lua, at)}),
        };
        return if (place < 0) place +| 1 +| @as(i64, @intCast(len)) else place;
    }

    fn freshLabel(self: *Host) ![]const u8 {
        const site = try self.callSite();
        if (self.labels == null) self.labels = .{ .base = site.line.label, .used = try site.walk.blockLabels() };
        return try self.labels.?.next(self.work);
    }

    /// Put `new`, whose statement reads `statement`, after the lines that
    /// stand, if it checks, in place of the next `replaced` lines: with the
    /// proofs its calls found in theirs, so that no call runs again.
    /// Otherwise why it does not.
    fn stand(self: *Host, new: tactic.NewLine, statement: []const u8, replaced: usize) !?[]const u8 {
        var ran: std.ArrayListUnmanaged(tactic.NewLine) = .empty;
        if (try land.check(self.site.?, new, statement, &ran)) |why| return why;
        // The labels of what the calls found are none a proof can write.
        var labels: std.StringHashMapUnmanaged([]const u8) = .empty;
        for (ran.items) |*line| {
            line.by = try self.relabelled(line.by, &labels);
            if (std.mem.eql(u8, line.label, new.label)) continue;
            const label = try self.freshLabel();
            try labels.put(self.work, line.label, label);
            line.label = label;
        }
        try self.lines.replaceRange(self.work, self.standing, replaced, ran.items);
        self.standing += ran.items.len;
        return null;
    }

    /// `app` with the lines it cites by their new `labels`.
    fn relabelled(
        self: *Host,
        app: ProofScript.RuleApplication,
        labels: *const std.StringHashMapUnmanaged([]const u8),
    ) !ProofScript.RuleApplication {
        if (labels.count() == 0) return app;
        var out = app;
        const refs = try self.work.dupe(Ref, app.refs);
        for (refs) |*ref| switch (ref.*) {
            .hyp => {},
            .line => |*line| line.label = labels.get(line.label) orelse line.label,
            .application => |*child| child.* = try self.relabelled(child.*, labels),
        };
        out.refs = refs;
        return out;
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
        if (depth == max_proof_depth) return self.wrong(
            "the proof nests more than {d} steps; give some a line of their own with have",
            .{max_proof_depth},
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
        const name = try self.copyOf(c.string(l, -1) orelse return self.wrong("this is no proof", .{}));
        c.lua_settop(l, table);

        // Lua's length says little of a table with gaps: the first ends this.
        var refs: std.ArrayListUnmanaged(Ref) = .empty;
        const length = c.lua_rawlen(l, table);
        var place: u64 = 1;
        while (place <= length) : (place += 1) {
            _ = c.lua_rawgeti(l, table, @intCast(place));
            try refs.append(self.work, try self.proof(depth + 1));
            c.lua_settop(l, table);
        }
        var bindings: std.ArrayListUnmanaged(ProofScript.ArgBinding) = .empty;
        var search_params: std.ArrayListUnmanaged(ProofScript.SearchParam) = .empty;
        c.lua_pushnil(l);
        while (c.lua_next(l, table) != 0) : (c.lua_settop(l, table + 1)) {
            const key = c.string(l, -2) orelse continue;
            const variable = try self.copyOf(key);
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
                        "{s} of {s} cannot be written, as {s}: {s}",
                        .{ variable, name, try self.whyNoSource(value), try self.brief(value) },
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
            .refs = refs.items,
            .span = no_span,
        } };
    }

    /// What the call binds with `(inv := $ .. $)`, by name.
    fn pushGiven(self: *Host, site: *tactic.Site) !void {
        const l = self.lua;
        const bindings = site.marker.arg_bindings;
        c.lua_createtable(l, 0, @intCast(bindings.len));
        for (bindings) |binding| {
            c.pushString(l, binding.name);
            self.pushTerm(parsed(site, self.work, binding.formula.text) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => return self.finish(.{ .failed = try std.fmt.allocPrint(
                    self.work,
                    "cannot read {s}: {s}",
                    .{ binding.name, Diag.errorSummary(err) },
                ) }),
            });
            c.lua_rawset(l, -3);
        }
    }
};

const no_span: ProofScript.Span = .{ .start = 0, .end = 0 };

/// Run a script, whose compiled chunk is the argument.
fn runChunk(self: *Host) !c_int {
    c.lua_callk(self.lua, 0, 0, 0, null);
    return 0;
}

fn runTactic(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.theory();
    const marker = site.marker.rule_name;
    const name = marker[0 .. marker.len - 1];
    const goal = try goalOf(site) orelse return self.finish(.{
        .failed = "the line does not say what its goal is",
    });
    _ = c.lua_getfield(l, c.registry, tactics_key);
    c.pushString(l, name);
    _ = c.lua_rawget(l, -2);
    self.pushTerm(goal);
    try self.pushGiven(site);
    c.lua_setglobal(l, "given");
    const refs = site.marker.refs;
    try self.reserve(refs.len);
    c.lua_createtable(l, @intCast(refs.len), 0);
    for (refs, 1..) |ref, place| {
        try self.pushCited(ref);
        c.lua_rawseti(l, -2, @intCast(place));
    }
    c.lua_setglobal(l, "cited");
    for (refs) |ref| switch (ref) {
        // Its statement is not known before it is checked.
        .application => |app| c.pushString(l, app.rule_name),
        .hyp, .line => self.pushTerm(Refs.sourceRefExpr(site.context, site.theorem, ref) catch |err|
            return self.finish(.{ .failed = Diag.errorSummary(err) })),
    };
    c.lua_callk(l, @intCast(1 + refs.len), 1, 0, null);
    if (c.lua_type(l, -1) == .nil) return self.finish(.miss);
    if (!self.isProof()) return self.wrong("{s} returned a {s}, not a proof", .{ name, c.typeName(l, -1) });
    const found = try self.proof(0);
    self.result = if (site.path.len != 0 or found == .application) found else .{
        .application = self.takeLine(found) orelse
            return self.wrong("{s} proved a line with a citation; a line needs a rule", .{name}),
    };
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

/// The registry's table of the tactics defined so far, by name.
const tactics_key = "aufbau.tactics";

/// Make what a script finds: the libraries and the host's functions.
fn setUp(self: *Host) !c_int {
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
        .{ "annotation", annotation },
        .{ "annotations", declareAnnotations },
        .{ "fact_index", makeIndex(.facts) },
        .{ "depends", depends },
        .{ "fail", fail },
        .{ "fresh", fresh },
        .{ "have", have },
        .{ "hole", hole },
        .{ "match", match },
        .{ "next", next },
        .{ "pairs", pairs },
        .{ "parse", parse },
        .{ "print", print },
        .{ "replace", replace },
        .{ "rule_index", makeIndex(.rules) },
        .{ "statement", statementOf },
        .{ "tactic", define },
        .{ "tostring", toText },
        .{ "try", tryProof },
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

    // `s:sub(1, 3)` finds them too, by the metatable of every string.
    c.lua_createtable(l, 0, 4);
    inline for (.{ .{ "byte", byteOf }, .{ "format", formatted }, .{ "len", lengthOf }, .{ "sub", subOf } }) |entry| {
        c.lua_pushcclosure(l, wrapped(entry[1]), 0);
        c.lua_setfield(l, -2, entry[0]);
    }
    c.pushString(l, "");
    c.lua_createtable(l, 0, 2);
    c.lua_pushvalue(l, -3);
    c.lua_setfield(l, -2, "__index");
    lock(l);
    _ = c.lua_setmetatable(l, -2);
    c.pop(l, 1);
    c.lua_setglobal(l, "string");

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
    return 0;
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
    // The error of an index's function comes here twice, first from there.
    if (self.calls.items.len == 0) recordCalls(self) catch |err| {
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

/// Note the calls of the scripts' functions that are under way, for
/// `withCalls`, but for the first: that is the host's.
fn recordCalls(self: *Host) !void {
    const l = self.lua;
    var call: c.Debug = undefined;
    var inner: ?Host.Call = null;
    var level: c_int = 1;
    while (c.lua_getstack(l, level, &call) != 0) : (level += 1) {
        _ = c.lua_getinfo(l, "nSlt", &call);
        if (call.line <= 0) continue;
        const chunk = std.fmt.parseInt(usize, std.mem.span(call.source)[1..], 10) catch unreachable;
        const here: Host.Line = .{ .chunk = chunk, .line = @intCast(call.line) };
        if (inner) |*known| {
            if (self.calls.items.len == max_shown_calls) {
                self.more_calls = true;
                return;
            }
            known.from = here;
            try self.calls.append(self.work, known.*);
        }
        // A metamethod has the name of its event, which is not the script's.
        const named = !std.mem.eql(u8, std.mem.span(call.name_what), "metamethod");
        inner = .{
            .name = if (call.name) |name| if (named) try self.work.dupe(u8, std.mem.span(name)) else null else null,
            .defined = .{ .chunk = chunk, .line = @intCast(call.line_defined) },
            .from = undefined,
            .tail = call.is_tail_call != 0,
        };
    }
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

/// Lua's allocator: `lua_memory`, up to the memory limit. At the limit Lua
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
    const new = self.lua_memory.realloc(old, len) catch return null;
    self.work_left -= work;
    self.memory_left = self.memory_left + old.len - len;
    return if (len == 0) null else new.ptr;
}

// ---- terms ----

/// Whether `expr` is a variable a term can bind.
fn isBound(site: *const tactic.Site, expr: ExprId) !bool {
    if (site.theorem.interner.node(expr).* != .variable) return false;
    return (try site.theorem.currentLeafInfo(expr)).?.bound;
}

/// Whether `expr` can stand where a bound variable is needed: one, or a
/// hole.
fn canBind(site: *const tactic.Site, expr: ExprId) !bool {
    return site.theorem.interner.node(expr).* == .placeholder or try isBound(site, expr);
}

/// `t[i]`, `t.head`, `t.sort`, `t.kind`, `t.bound`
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
    const Field = enum { head, sort, kind, bound };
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
        .bound => c.lua_pushboolean(l, @intFromBool(try isBound(site, expr))),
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
    const name = try nameAsked(self, "the name of a term");
    if (self.site) |site| if (!site.context.env.term_names.contains(name)) return 0;
    c.lua_pushvalue(self.lua, 2);
    return keepNamed(self, build);
}

/// The name a table of functions is asked for. It is read whole, so a long
/// one is work.
fn nameAsked(self: *Host, what: []const u8) ![]const u8 {
    const name = try self.textAt(2, what);
    try self.spend(name.len / bytes_per_work);
    return name;
}

/// `apply` as the function for the name on top of the stack, stored in the
/// table at 1 that was asked for it, so that it is made once.
///
/// Outside the tactics every name has one, for a script to keep, and it is
/// not stored: a tactic is to get nil for what the theory does not have.
fn keepNamed(self: *Host, comptime apply: anytype) c_int {
    const l = self.lua;
    c.lua_pushcclosure(l, wrapped(apply), 1);
    if (self.site == null) return 1;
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
        if (info.bound and !try canBind(site, arg.*)) return self.wrong(
            "argument {d} of {s} is to be a bound variable: {s}",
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
    // Only the interned term outlives this, and a script may parse for ever.
    var arena: std.heap.ArenaAllocator = .init(allocator);
    defer arena.deinit();
    const parser = site.context.parser;
    const parser_allocator = parser.swapAllocator(arena.allocator());
    defer _ = parser.swapAllocator(parser_allocator);

    const vars = &site.walk.theorem_vars;
    var reader: MathReader = .init(arena.allocator());
    try Vars.readMath(parser, site.theorem, vars, site.context.sort_vars, &reader, text);
    return try site.theorem.internParsedExpr(try parser.parseMathText(text, vars));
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
        if (!try canBind(site, variable.*)) return self.wrong(
            "{s} hides a bound variable, which this is not: {s}",
            .{ decl.name, try self.brief(variable.*) },
        );
    }
    self.pushTerm(try site.theorem.instantiateTemplate(body, binders));
    for (variables) |variable| self.pushTerm(variable);
    return @intCast(1 + hidden);
}

/// `hole "nat"`: a term not known yet, another each time.
fn hole(self: *Host) !c_int {
    const site = try self.callSite();
    self.pushTerm(try site.theorem.addDepFreePlaceholderResolved(try sortAt(self, 1)));
    return 1;
}

/// The name at `at` of a sort of the theory, as the theory has it.
fn sortAt(self: *Host, at: c_int) ![]const u8 {
    const name = try self.textAt(at, "the name of a sort");
    return (try self.theory()).context.env.sort_names.getKey(name) orelse
        self.wrong("there is no sort {s} here", .{name});
}

/// `depends(t, x)`: whether `t` may mention the bound variable `x`, as the
/// checker has it: also where `t` binds it.
fn depends(self: *Host) !c_int {
    const site = try self.callSite();
    const in = try self.termAt(1, "what may depend");
    const on = try self.termAt(2, "what it may depend on");
    if (!try isBound(site, on)) return self.wrong("this is no bound variable: {s}", .{try self.brief(on)});
    const both = try depsOf(site, in) & try depsOf(site, on);
    c.lua_pushboolean(self.lua, @intFromBool(both != 0));
    return 1;
}

fn depsOf(site: *const tactic.Site, expr: ExprId) !u55 {
    const theorem = site.theorem;
    // With the parts known `exprInfo` need not go down into them.
    const parts = try partsFirst(theorem, expr, &theorem.expr_deps_cache);
    defer theorem.allocator.free(parts);
    for (parts) |part| _ = try BindingValidation.exprInfo(site.context.env, theorem, part);
    return (try BindingValidation.exprInfo(site.context.env, site.theorem, expr)).deps;
}

/// The applications in `expr` that are no keys of `known`, each after its
/// parts. A script can make terms that are deeper than the stack.
fn partsFirst(theorem: *const TheoremContext, expr: ExprId, known: anytype) ![]ExprId {
    var found: std.AutoArrayHashMapUnmanaged(ExprId, void) = .empty;
    defer found.deinit(theorem.allocator);
    if (isPart(theorem, expr, known)) try found.put(theorem.allocator, expr, {});
    var at: usize = 0;
    while (at < found.count()) : (at += 1) {
        for (theorem.interner.node(found.keys()[at]).app.args) |arg| {
            if (isPart(theorem, arg, known)) try found.put(theorem.allocator, arg, {});
        }
    }
    const parts = try theorem.allocator.dupe(ExprId, found.keys());
    // Terms are numbered from their parts up.
    std.mem.sortUnstable(ExprId, parts, {}, std.sort.asc(ExprId));
    return parts;
}

fn isPart(theorem: *const TheoremContext, expr: ExprId, known: anytype) bool {
    return theorem.interner.node(expr).* == .app and !known.contains(expr);
}

/// `fresh("nat", t, ..)`: a variable of the sort's `@vars` that none of the
/// terms may mention; nil when there is none left.
fn fresh(self: *Host) !c_int {
    const site = try self.callSite();
    const sort = try sortAt(self, 1);
    var used: u55 = 0;
    var at: c_int = 2;
    while (at <= c.lua_gettop(self.lua)) : (at += 1) used |= try depsOf(site, try self.termAt(at, "what to avoid"));
    const chosen = FreshSelect.chooseFreshBinding(
        site.context.parser,
        site.theorem,
        &site.walk.theorem_vars,
        site.context.sort_vars,
        sort,
        used,
        0,
    ) catch |err| switch (err) {
        error.FreshNoAvailableVar, error.DependencySlotExhausted => return 0,
        else => return err,
    };
    self.pushTerm(chosen.expr_id);
    return 1;
}

/// `replace(t, a, b)`: `t` with `b` in place of each `a`. Where `t` binds a
/// variable that `a` mentions, what looks like `a` is not, and stays. Nil
/// when it binds one that `b` mentions around an `a`.
fn replace(self: *Host) !c_int {
    const site = try self.callSite();
    const in = try self.termAt(1, "what to replace in");
    const from = try self.termAt(2, "what to replace");
    const to = try self.termAt(3, "what to put there");
    const sort = try self.sortOf(from);
    if (!std.mem.eql(u8, sort, try self.sortOf(to))) {
        return self.wrong("a term of sort {s} cannot be replaced with one of sort {s}", .{ sort, try self.sortOf(to) });
    }
    const from_deps = try depsOf(site, from);
    const to_deps = try depsOf(site, to);
    // Null: it would capture.
    var done: std.AutoHashMapUnmanaged(ExprId, ?ExprId) = .empty;
    try done.put(self.work, from, to);
    const theorem = site.theorem;
    for (try partsFirst(theorem, in, &done)) |part| {
        try self.spend(replace_cost);
        const app = theorem.interner.node(part).app;
        const decl: *const TermDecl = &site.context.env.terms.items[app.term_id];
        const args = try theorem.allocator.dupe(ExprId, app.args);
        const result: ?ExprId = for (args, app.args, decl.args) |*new, old, info| {
            if (info.bound) continue;
            var bound: u55 = 0;
            for (app.args, decl.args) |variable, binder| {
                if (binder.bound and binder.deps & info.deps != 0) bound |= try depsOf(site, variable);
            }
            if (bound & from_deps != 0) continue;
            new.* = if (done.get(old)) |known| known orelse break null else old;
            if (new.* != old and bound & to_deps != 0) break null;
        } else try theorem.interner.internAppOwned(app.term_id, args);
        try done.put(self.work, part, result);
    }
    self.pushTerm(if (done.get(in)) |known| known orelse return 0 else in);
    return 1;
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
    const name = try nameAsked(self, "the name of a rule");
    if (self.site) |site| if (site.context.env.getRuleId(name) == null) return 0;
    c.lua_pushvalue(self.lua, 2);
    return keepNamed(self, applyRule);
}

/// `call.auto`: the function that proves something with the tactic `auto`,
/// which runs when the proof is checked, or nil when there is no such
/// tactic.
fn tacticNamed(self: *Host) !c_int {
    const l = self.lua;
    const name = try nameAsked(self, "the name of a tactic");
    if (self.site) |site| if (!std.mem.eql(u8, name, "sorry")) {
        const marker = try std.mem.concat(self.work, u8, &.{ name, "?" });
        if (site.context.provider_states.registry.findAt(marker, site.block.span.start) == null) return 0;
    };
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
    try variablesAt(self, 1, rule, null);
    return try markProof(self);
}

/// Read what the table at `at` gives for variables of `rule`, by name, into
/// `values`, when they are wanted.
fn variablesAt(self: *Host, at: c_int, rule: *const RuleDecl, values: ?[]?ExprId) !void {
    const l = self.lua;
    const site = try self.theory();
    c.lua_pushnil(l);
    while (c.lua_next(l, at) != 0) : (c.pop(l, 1)) {
        const key = c.string(l, -2) orelse continue;
        const place = for (rule.arg_names, 0..) |arg, place| {
            if (std.mem.eql(u8, arg orelse continue, key)) break place;
        } else return self.wrong("{s} has no variable {s}", .{ rule.name, key });
        const value = try self.termAt(-1, key);
        const sort = try self.sortOf(value);
        const wanted = rule.args[place];
        if (!std.mem.eql(u8, sort, wanted.sort_name)) {
            return self.wrong("{s} of {s} is of sort {s}, not {s}", .{ key, rule.name, wanted.sort_name, sort });
        }
        if (wanted.bound and !try canBind(site, value)) return self.wrong(
            "{s} of {s} is to be a bound variable: {s}",
            .{ key, rule.name, try self.brief(value) },
        );
        if (values) |out| out[place] = value;
    }
}

/// `statement("mp", { a = t })`: what the rule concludes, and a table of its
/// premises with its variables under their names, those not given as holes.
fn statementOf(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.callSite();
    const rule = try ruleAt(self, try self.textAt(1, "the name of a rule"));
    const values = try self.work.alloc(?ExprId, rule.args.len);
    @memset(values, null);
    switch (c.lua_type(l, 2)) {
        .none, .nil => {},
        .table => try variablesAt(self, 2, rule, values),
        else => return self.wrong("the variables of {s} are to be a table, not a {s}", .{ rule.name, c.typeName(l, 2) }),
    }
    const binders = try self.work.alloc(ExprId, rule.args.len);
    for (binders, values, rule.args) |*binder, *value, arg| {
        if (value.* == null) value.* = try site.theorem.addDepFreePlaceholderResolved(arg.sort_name);
        binder.* = value.*.?;
    }
    self.pushTerm(try site.theorem.instantiateTemplate(rule.concl, binders));
    c.lua_createtable(l, @intCast(rule.hyps.len), @intCast(values.len));
    for (rule.hyps, 1..) |hyp, place| {
        self.pushTerm(try site.theorem.instantiateTemplate(hyp, binders));
        c.lua_rawseti(l, -2, @intCast(place));
    }
    self.nameVariables(rule, values);
    return 2;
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
/// line, or `p` itself when it is one that states this. The line is checked
/// with the proof, or by the next `try`, and has to hold.
fn have(self: *Host) !c_int {
    _ = try self.callSite();
    const assertion = try self.termAt(1, "what to prove");
    c.lua_settop(self.lua, 2);
    const by = switch (try self.proof(0)) {
        .application => |app| app,
        .hyp, .line => return if (try self.whyOther(assertion)) |why| self.wrong("{s}", .{why}) else 1,
    };
    if (try self.source(assertion) == null) return self.wrong("{s}", .{try self.unstatable(assertion)});
    const label = try self.freshLabel();
    try self.lines.append(self.work, .{ .label = label, .assertion = assertion, .by = by });
    try self.pushCited(.{ .line = .{ .label = label, .span = no_span } });
    return 1;
}

/// `try(statement, p)`: as `have`, for a line that need not hold. It is
/// checked at once, its tactic calls run; when it does not hold, nil and the
/// checker's reason.
fn tryProof(self: *Host) !c_int {
    const site = try self.callSite();
    const assertion = try self.termAt(1, "what to prove");
    c.lua_settop(self.lua, 2);
    const by = switch (try self.proof(0)) {
        .application => |app| app,
        .hyp, .line => return if (try self.whyOther(assertion)) |why| self.refuse(why) else 1,
    };
    const statement = try self.source(assertion) orelse return self.refuse(try self.unstatable(assertion));

    const compiler = site.compiler;
    const outer = compiler.work_budget;
    if (outer == null) {
        if (self.tries == null) self.tries = .initPaused(self.tries_limit);
        self.tries.?.unpause();
        compiler.work_budget = self.tries.?.workBudget();
    }
    defer if (outer == null) {
        self.tries.?.pause();
        compiler.work_budget = null;
    };
    expr_mod.work_ticks_core +%= types.candidate_weight;
    // The proof may cite any line before it.
    while (self.standing < self.lines.items.len) {
        const line = self.lines.items[self.standing];
        if (try self.stand(line, (try self.source(line.assertion)).?, 1) == null) continue;
        try self.checkTries();
        // Not this proof is wrong but the tactic, as the check of what it
        // found is to say.
        self.lines.shrinkRetainingCapacity(self.standing + 1);
        self.result = .{ .application = line.by };
        return self.finish(.done);
    }
    const label = try self.freshLabel();
    const why = try self.stand(.{ .label = label, .assertion = assertion, .by = by }, statement, 0);
    try self.checkTries();
    if (why) |reason| return self.refuse(reason);
    try self.pushCited(.{ .line = .{ .label = label, .span = no_span } });
    return 1;
}

/// `match("mp", goal, 1, fact, ..)`: what the rule needs when it is to prove
/// `goal`, if one is given, and `fact` is its first premise: a table of its
/// premises, false for one that is not determined, with the variables that
/// are under their names. Nothing when the rule does not fit, its conditions
/// on variables included. Both are compared as they are written, but for a
/// hole in the goal or in a fact, which fits any part of the rule.
fn match(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.callSite();
    const name = try self.textAt(1, "the name of a rule");
    const rule = try ruleAt(self, name);
    const values = try self.work.alloc(?ExprId, rule.args.len);
    @memset(values, null);
    const top = c.lua_gettop(l);
    if (top >= 2 and c.lua_type(l, 2) != .nil) {
        if (!try fitsPart(self, rule, rule.concl, try self.termAt(2, "the goal"), values)) return 0;
    }
    var at: c_int = 3;
    while (at <= top) : (at += 2) {
        const place = std.math.cast(usize, c.lua_tointegerx(l, at, null)) orelse 0;
        if (place == 0 or place > rule.hyps.len) {
            return self.wrong("{s} has no such premise: it has {d}", .{ name, rule.hyps.len });
        }
        if (at == top) return self.wrong("premise {d} of {s} is given no fact", .{ place, name });
        if (!try fitsPart(self, rule, rule.hyps[place - 1], try self.termAt(at + 1, "a fact"), values)) return 0;
    }
    if (!try respectsBinding(self, rule, values)) return 0;
    c.lua_createtable(l, @intCast(rule.hyps.len), @intCast(values.len));
    for (rule.hyps, 1..) |hyp, place| {
        if (try OpenTerms.instantiateTemplateConcrete(site.theorem, hyp, values)) |premise| {
            self.pushTerm(premise);
        } else c.lua_pushboolean(l, 0);
        c.lua_rawseti(l, -2, @intCast(place));
    }
    self.nameVariables(rule, values);
    return 1;
}

/// Whether `expr` fits `part`, the conclusion or a premise of `rule`. In what
/// has the right sort the parts have theirs.
fn fitsPart(self: *Host, rule: *const RuleDecl, part: TemplateExpr, expr: ExprId, values: []?ExprId) !bool {
    const site = try self.theory();
    const sort = switch (part) {
        .binder => |place| rule.args[place].sort_name,
        .app => |app| site.context.env.terms.items[app.term_id].ret_sort_name,
    };
    return std.mem.eql(u8, sort, try self.sortOf(expr)) and fits(site.theorem, part, expr, values);
}

/// `TheoremContext.matchTemplate` with holes: a variable keeps one only
/// until another place says what it is.
fn fits(theorem: *const TheoremContext, template: TemplateExpr, expr: ExprId, values: []?ExprId) bool {
    const node = theorem.interner.node(expr).*;
    switch (template) {
        .binder => |place| {
            if (values[place]) |known| {
                if (known == expr or node == .placeholder) return true;
                if (theorem.interner.node(known).* != .placeholder) return false;
            }
            values[place] = expr;
            return true;
        },
        .app => |app| {
            if (node == .placeholder) return true;
            if (node != .app or node.app.term_id != app.term_id) return false;
            for (app.args, node.app.args) |part, arg| if (!fits(theorem, part, arg, values)) return false;
            return true;
        },
    }
}

/// Whether the checker lets the variables of `rule` have `values`, as far
/// as they are known: a bound one is a variable, and none mentions a bound
/// one its declaration does not name.
fn respectsBinding(self: *Host, rule: *const RuleDecl, values: []const ?ExprId) !bool {
    for (rule.args) |arg| {
        if (arg.bound) break;
    } else return true;
    const site = try self.theory();
    const deps = try self.work.alloc(u55, values.len);
    for (values, rule.args, deps) |value, arg, *of| {
        of.* = if (value) |known| try depsOf(site, known) else 0;
        if (value) |known| if (arg.bound and !try canBind(site, known)) return false;
    }
    return BindingValidation.firstDepViolationOverMasks(u55, rule.args, deps) == null;
}

// ---- annotations ----

/// `annotations("simp", ..)`: the scripts read `--| @simp` at a rule, so it
/// is no unknown annotation.
fn declareAnnotations(self: *Host) !c_int {
    if (self.site != null) return self.wrong("annotations are declared outside the tactics", .{});
    const count = c.lua_gettop(self.lua);
    var at: c_int = 1;
    while (at <= count) : (at += 1) {
        const name = try self.textAt(at, "the name of an annotation");
        if (!isName(name)) return self.wrong("{s} cannot name an annotation", .{name});
        const registry = self.taken orelse continue;
        const directive = try std.mem.concat(self.work, u8, &.{ "@", name });
        // Two scripts of a theory may read the same one, or one of `abc`'s.
        if (Metadata.isAssertionDirective(registry, directive)) continue;
        for (self.declared.items) |other| {
            if (std.mem.eql(u8, directive, other)) break;
        } else try self.declared.append(self.work, directive);
    }
    return 0;
}

/// `annotation(name, "simp")`: the text after `@simp` at the rule `name`, a
/// string for each time it stands there, or nil.
fn annotation(self: *Host) !c_int {
    const l = self.lua;
    const site = try self.theory();
    const name = try self.textAt(1, "the name of a rule");
    const wanted = try self.textAt(2, "the name of an annotation");
    const rule = if (self.indexing == null) try ruleAt(self, name) else rule: {
        const own = self.of_rule orelse return self.onlyGiven();
        if (!std.mem.eql(u8, own.name, name)) return self.onlyGiven();
        break :rule own;
    };
    const directive = try std.mem.concat(self.work, u8, &.{ "@", wanted });
    if (!Metadata.isAssertionDirective(site.context.provider_states.registry, directive)) {
        return self.wrong("the annotation {s} is not declared: annotations(\"{s}\")", .{ wanted, wanted });
    }
    try self.reserve(rule.annotations.len);
    var found: c_int = 0;
    for (rule.annotations) |text| {
        const start = Metadata.annotationDirective(text) orelse continue;
        if (!std.mem.eql(u8, start, directive)) continue;
        c.pushString(l, std.mem.trim(u8, text[start.len..], " \t"));
        found += 1;
    }
    return found;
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
            if (self.site != null) return self.wrong("an index is made outside the tactics", .{});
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
                .rules => RuleIndexes.of(site.context.provider_states, self.chunks),
                .facts => &site.walk.fact_indexes,
            };
            const count = switch (of) {
                .rules => site.context.available_rule_count,
                .facts => self.facts,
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
            var member = self.lookups.items[place].next() orelse return 0;
            // A tactic called by a `try` may have had the lines indexed that
            // stood then, which are no facts of the proof.
            if (of == .facts) while (member >= self.facts) {
                member = self.lookups.items[place].next() orelse return 0;
            };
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
    self.of_rule = rule;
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

/// Whether `name` can name a tactic or an annotation.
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
    if (self.site == null) return self.wrong("print is for tactics", .{});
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
/// (`__gc`), and what runs after an error (`__close`). A script that adds
/// `__mode` or `__close` to the metatable later is not stopped.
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
                .sort => @as(u64, @intCast(len)) *| std.math.log2_int_ceil(u64, @intCast(@max(len, 2))),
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

// ---- strings ----

/// `string.len(s)`
fn lengthOf(self: *Host) !c_int {
    c.lua_pushinteger(self.lua, @intCast((try self.textAt(1, "the text")).len));
    return 1;
}

/// `string.sub(s, i, j)`: from the `i`th byte to the `j`th, by default the
/// last. A negative place counts from the end.
fn subOf(self: *Host) !c_int {
    const text = try self.textAt(1, "the text");
    const first = @max(try self.placeAt(2, 1, text.len), 1);
    const last = @min(try self.placeAt(3, -1, text.len), @as(i64, @intCast(text.len)));
    c.pushString(self.lua, if (first > last) "" else text[@intCast(first - 1)..@intCast(last)]);
    return 1;
}

/// `string.byte(s, i)`: the number of the `i`th byte, by default the first;
/// nil when there is none.
fn byteOf(self: *Host) !c_int {
    const text = try self.textAt(1, "the text");
    const at = try self.placeAt(2, 1, text.len);
    if (at < 1 or at > text.len) return 0;
    c.lua_pushinteger(self.lua, text[@intCast(at - 1)]);
    return 1;
}

/// `string.format("%s is %d", t, 3)`: `%s` stands for the text of a value,
/// as `tostring` has it, `%d` for an integer and `%%` for a `%`. Lua's own
/// has more, and shows addresses.
fn formatted(self: *Host) !c_int {
    const l = self.lua;
    const pattern = try self.textAt(1, "the format");
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var arg: c_int = 1;
    var at: usize = 0;
    while (at < pattern.len) : (at += 1) {
        if (pattern[at] != '%') {
            try out.append(self.work, pattern[at]);
            continue;
        }
        at += 1;
        const kind = if (at < pattern.len) pattern[at] else 0;
        if (kind == '%') {
            try out.append(self.work, '%');
            continue;
        }
        if (kind != 's' and kind != 'd') return self.wrong("format knows %s, %d and %%, nothing else", .{});
        arg += 1;
        if (arg > c.lua_gettop(l)) return self.wrong("format has no value for its %{c} number {d}", .{ kind, arg - 1 });
        if (kind == 'd' and integerAt(l, arg) == null) {
            return self.wrong("format got a {s} for a %d", .{c.typeName(l, arg)});
        }
        pushText(l, arg);
        const text = c.string(l, -1).?;
        try self.spend(text.len);
        try out.appendSlice(self.work, text);
        c.pop(l, 1);
    }
    try self.spend(pattern.len);
    c.pushString(l, out.items);
    return 1;
}

fn toText(self: *Host) !c_int {
    if (c.lua_gettop(self.lua) == 0) return self.wrong("tostring is given no value", .{});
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
