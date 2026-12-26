//! The tactic boundary: what a tactic is, and the table of those a host
//! offers.
//!
//! A tactic is a marker `name?` in a proof that a host (the editor,
//! `abc search`) replaces by the proof text the tactic finds. Written
//! `name!` it is a call instead: a compile runs the tactic and goes on with
//! the proof it finds (`call.zig`). What a tactic finds may therefore
//! depend only on its `Site`, and its limits count work, never time. The
//! parser accepts any `IDENT?` as a marker
//! (`proof_script.isSearchPlaceholderRuleName`); which names mean something
//! is decided here, at run time.
//!
//! A `Provider` is a module that registers any number of tactics, and the
//! annotation directives (`@auto`) that feed them. The providers compiled
//! in are listed in `../tactics.zig`; a host may also build a `Registry`
//! from providers of its own.
//!
//! A tactic answers with an `Outcome`: the proofs it found, as `Fragment`s
//! of proof structure, and how the search ended. It writes no proof text.
//! The framework (`source/land.zig`) checks each fragment in the marker's
//! line, drops the bindings the checker can infer, renders what is left and
//! builds the edit, so nothing a tactic returns reaches a user unchecked.
//!
//! A directive is read during every walk of a theory, compile included: it
//! validates its declaration and records what its tactics need in the
//! provider's `States` slot. An annotation no provider registered is
//! unknown, and warns; so does one its directive reports as idle when the
//! walk is through.

const std = @import("std");
const Allocator = std.mem.Allocator;
const types = @import("./types.zig");
const ProofScript = @import("../proof_script.zig");
const ExprId = @import("../expr.zig").ExprId;
const GlobalEnv = @import("../env.zig").GlobalEnv;
const RewriteRegistry = @import("../rewrite_registry.zig").RewriteRegistry;

/// The call a tactic runs in: the marker, its goal, and the theory and
/// proof around it (`source.zig`).
pub const Site = @import("./source.zig").Site;
pub const Trial = @import("./source/land.zig").Trial;

/// One `name: INTEGER` parameter a tactic accepts on its marker.
pub const ParamSpec = struct {
    name: []const u8,
    /// Inclusive bounds on the value.
    min: u64,
    max: u64,
};

pub const Tactic = struct {
    /// As written in a proof, with its `?`: `auto?`.
    marker: []const u8,
    /// One line for a completion list.
    summary: []const u8,
    /// Markdown shown with the completion.
    doc: []const u8,
    params: []const ParamSpec = &.{},
    /// It fills only a premise slot of a rule application (`mp [ref?, #1]`),
    /// never a line's whole proof, so an editor offers it only there.
    slot_only: bool = false,
    /// A call of it may cite facts and bind terms, `rw! (at := $ x $) [l1]`,
    /// which it reads from `Site.marker`.
    takes_arguments: bool = false,
    /// One of the theory's scripts defines it (`Registry.scripts`).
    scripted: bool = false,
    /// The offset in the proof text from which it can be called: a script
    /// is not for the proofs of the theories its own imports.
    from: usize = 0,
    /// Handed back to `run`; a provider's own state.
    ctx: ?*anyopaque = null,
    /// Search at `site`. The result is allocated on `site.work`.
    run: *const fn (ctx: ?*anyopaque, site: *Site) anyerror!Outcome,

    pub fn param(self: *const Tactic, name: []const u8) ?ParamSpec {
        for (self.params) |spec| {
            if (std.mem.eql(u8, spec.name, name)) return spec;
        }
        return null;
    }
};

/// A line a fragment puts in front of the marker's line.
pub const NewLine = struct {
    /// A label no line of the proof has (`ProofScript.FreshLabels` over
    /// `Site.block`), by which the fragment's later lines and its `by`
    /// cite the line.
    label: []const u8,
    /// What the line states: a term of `Site.theorem`.
    assertion: ExprId,
    by: ProofScript.RuleApplication,
};

/// One proof of a marker's goal. No span in it is read.
pub const Fragment = struct {
    /// The edit's title; null names what is replaced, the marker or its
    /// line's application, and what replaces it.
    title: ?[]const u8 = null,
    lines: []const NewLine = &.{},
    /// What replaces the marker: a rule application or, in a slot of
    /// another application, a fact cited as it stands.
    by: ProofScript.Ref,
    /// `by` is the whole application of the marker's line, which it
    /// replaces: the marker's slot was proved together with the rest of
    /// the line.
    whole_line: bool = false,
};

/// A parameter value, as a marker carries it: `depth: 8`.
pub const ParamValue = struct {
    name: []const u8,
    value: u64,
};

/// What a tactic found. Fragments are offered in order, the first that
/// check, up to the host's limit.
pub const Outcome = struct {
    fragments: []const Fragment = &.{},
    /// How the search ended, should no fragment be offered: `.miss` when
    /// it covered its whole space, `.budget_exhausted` when a limit cut it
    /// short.
    miss: types.SearchStatus = .miss,
    /// How the miss ended, for a program to read.
    end: types.SearchEnd = .{},
    /// More on a miss, for the user; built when
    /// `SourceSuggestionOptions.status_detail` asks.
    detail: ?[]const u8 = null,
    /// The tactic itself is at fault, whatever the goal: what went wrong.
    broken: ?[]const u8 = null,
    /// After a miss that larger limits might fix: the parameters to raise,
    /// with their new values. The framework rewrites the marker.
    retry: []const ParamValue = &.{},
    cost: types.Cost = .{},
    /// The search was of the marker's line whole, to the outline with a
    /// hole at each marker written like it: while the line stands as it
    /// is, those markers search the same.
    line_searched: bool = false,
};

/// What a declaration is, for the directives that may annotate it.
pub const Attach = enum { term, assertion };

/// The declaration a directive annotates, and the theory so far.
pub const DirectiveSite = struct {
    env: *const GlobalEnv,
    /// The annotations the checker reads (`@relation`, `@acui`, ...).
    registry: *const RewriteRegistry,
    /// Where the handler records; `states.allocator` lives as long.
    states: *const States,
    attach: Attach,
    /// The annotated declaration's name, already in `env`.
    name: []const u8,
    /// The annotation's text after the directive's name.
    args: []const u8,
};

pub const Directive = struct {
    /// As written, with its `@`: `@auto`.
    name: []const u8,
    /// One line for a completion list.
    summary: []const u8,
    /// The declarations it may annotate.
    term: bool = false,
    assertion: bool = false,
    /// Handed back to `handle`.
    ctx: ?*anyopaque = null,
    /// The part of an annotation's text (`DirectiveSite.args`) that names
    /// binders of the annotated declaration, so that the editor's index
    /// finds and renames them. Null when the directive names none, or
    /// this annotation does not.
    binder_names: ?*const fn (args: []const u8) ?[]const u8 = null,
    /// The part of an annotation's text that is a pattern in prefix form,
    /// `(TERM child …)`: the name after a `(` is a term's, any other a
    /// binder's of the annotated declaration. For the editor's index, as
    /// `binder_names` is.
    pattern: ?*const fn (args: []const u8) ?[]const u8 = null,
    /// Validate and record one annotation. An error rejects the
    /// declaration.
    handle: *const fn (ctx: ?*anyopaque, site: *const DirectiveSite) anyerror!void,
    /// Asked once the walk of a theory is through: the annotations that
    /// came to nothing, where `handle` could not tell because a later
    /// declaration might still have completed them. The host warns at
    /// each. Null when `handle` settles every annotation.
    idle: ?*const fn (
        ctx: ?*anyopaque,
        site: *const TheorySite,
        allocator: Allocator,
        out: *std.ArrayListUnmanaged(Idle),
    ) Allocator.Error!void = null,

    pub fn attaches(self: *const Directive, attach: Attach) bool {
        return switch (attach) {
            .term => self.term,
            .assertion => self.assertion,
        };
    }
};

/// A theory whose walk is through.
pub const TheorySite = struct {
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    states: *const States,
};

/// An annotation that came to nothing in its theory.
pub const Idle = struct {
    /// The annotated assertion.
    name: []const u8,
    /// Why, as the warning's catalogued error.
    err: anyerror,
};

/// A provider's data about one theory: what its directives recorded for
/// its tactics. The spec's address is the key the data is found under.
pub const StateSpec = struct {
    /// An empty state.
    create: *const fn (allocator: Allocator) Allocator.Error!*anyopaque,
    /// An independent copy. A failed declaration is undone by putting back
    /// the copy taken before it.
    clone: *const fn (state: *const anyopaque, allocator: Allocator) Allocator.Error!*anyopaque,
};

/// The spec of a state type `T`: a struct whose fields all default (the
/// empty state) and that has `clone(*const T, Allocator) Allocator.Error!T`.
/// `T` keeps it as `pub const state_spec`, which is what `States.get`
/// looks for.
pub fn stateSpec(comptime T: type) StateSpec {
    const fns = struct {
        fn create(allocator: Allocator) Allocator.Error!*anyopaque {
            const state = try allocator.create(T);
            state.* = .{};
            return state;
        }
        fn clone(state: *const anyopaque, allocator: Allocator) Allocator.Error!*anyopaque {
            const from: *const T = @ptrCast(@alignCast(state));
            const copy = try allocator.create(T);
            copy.* = try from.clone(allocator);
            return copy;
        }
    };
    return .{ .create = fns.create, .clone = fns.clone };
}

/// One theory's provider states, a slot per `StateSpec` of the registry.
/// Nothing is freed singly: `allocator` is the theory's arena.
pub const States = struct {
    allocator: Allocator,
    registry: *const Registry,
    slots: []*anyopaque,

    pub fn init(allocator: Allocator, registry: *const Registry) Allocator.Error!States {
        const slots = try allocator.alloc(*anyopaque, registry.states.items.len);
        for (slots, registry.states.items) |*slot, spec| slot.* = try spec.create(allocator);
        return .{ .allocator = allocator, .registry = registry, .slots = slots };
    }

    pub fn clone(self: *const States, allocator: Allocator) Allocator.Error!States {
        const slots = try allocator.alloc(*anyopaque, self.slots.len);
        for (slots, self.slots, self.registry.states.items) |*slot, state, spec| {
            slot.* = try spec.clone(state, allocator);
        }
        return .{ .allocator = allocator, .registry = self.registry, .slots = slots };
    }

    /// The state of type `T`; null when no provider of the registry
    /// registered `T.state_spec`.
    pub fn get(self: *const States, comptime T: type) ?*T {
        for (self.registry.states.items, self.slots) |spec, state| {
            if (spec == &T.state_spec) return @ptrCast(@alignCast(state));
        }
        return null;
    }
};

pub const RegisterError = Allocator.Error || error{ DuplicateTactic, DuplicateDirective };

pub const Provider = struct {
    name: []const u8,
    /// Handed to `register`, which gives it to its tactics as their `ctx`:
    /// how a host configures a provider.
    ctx: ?*anyopaque = null,
    register: *const fn (registry: *Registry, ctx: ?*anyopaque) RegisterError!void,
};

/// The tactics and directives a host offers, in the order they were
/// registered. The descriptors' strings and the state specs belong to
/// their providers and outlive the registry.
pub const Registry = struct {
    allocator: std.mem.Allocator,
    tactics: std.ArrayListUnmanaged(Tactic) = .empty,
    directives: std.ArrayListUnmanaged(Directive) = .empty,
    states: std.ArrayListUnmanaged(*const StateSpec) = .empty,
    /// The theory's scripts, in the order they run.
    scripts: []const ScriptsFrom = &.{},
    /// Why the theory's scripts gave no tactics, when they are broken: what
    /// is said of a tactic that is missing.
    broken_scripts: ?[]const u8 = null,

    /// From the offset `from` in the proof text on, proofs have one script
    /// more; `hash` is of it and those before it.
    pub const ScriptsFrom = struct { from: usize, hash: u64 };

    /// What a tactic finds in the proof at `at` depends on this besides its
    /// site: a hash of the scripts that proof has, 0 without any. For
    /// whoever keeps what calls found.
    pub fn scriptsAt(self: *const Registry, at: usize) u64 {
        var hash: u64 = 0;
        for (self.scripts) |script| {
            if (script.from > at) break;
            hash = script.hash;
        }
        return hash;
    }

    pub fn init(
        allocator: std.mem.Allocator,
        providers: []const Provider,
    ) RegisterError!Registry {
        var self: Registry = .{ .allocator = allocator };
        errdefer self.deinit();
        for (providers) |provider| try provider.register(&self, provider.ctx);
        return self;
    }

    /// The tactics of the providers compiled in.
    pub fn initBuiltin(allocator: std.mem.Allocator) RegisterError!Registry {
        return init(allocator, &@import("../tactics.zig").all);
    }

    pub fn deinit(self: *Registry) void {
        self.tactics.deinit(self.allocator);
        self.directives.deinit(self.allocator);
        self.states.deinit(self.allocator);
        self.* = undefined;
    }

    pub fn add(self: *Registry, tactic: Tactic) RegisterError!void {
        std.debug.assert(std.mem.endsWith(u8, tactic.marker, "?"));
        if (self.find(tactic.marker) != null) return error.DuplicateTactic;
        try self.tactics.append(self.allocator, tactic);
    }

    /// The tactic written `marker` (`auto?`), if one is registered.
    pub fn find(self: *const Registry, marker: []const u8) ?*const Tactic {
        for (self.tactics.items) |*tactic| {
            if (std.mem.eql(u8, tactic.marker, marker)) return tactic;
        }
        return null;
    }

    /// The tactic written `marker`, if the proof at `at` can call it.
    pub fn findAt(self: *const Registry, marker: []const u8, at: usize) ?*const Tactic {
        const tactic = self.find(marker) orelse return null;
        return if (tactic.from <= at) tactic else null;
    }

    pub fn addDirective(self: *Registry, directive: Directive) RegisterError!void {
        std.debug.assert(std.mem.startsWith(u8, directive.name, "@"));
        if (self.findDirective(directive.name) != null) return error.DuplicateDirective;
        try self.directives.append(self.allocator, directive);
    }

    /// The directive written `name` (`@auto`), if one is registered.
    pub fn findDirective(self: *const Registry, name: []const u8) ?*const Directive {
        for (self.directives.items) |*directive| {
            if (std.mem.eql(u8, directive.name, name)) return directive;
        }
        return null;
    }

    /// Give every theory a state of `spec`. Adding one twice is one state.
    pub fn addState(self: *Registry, spec: *const StateSpec) RegisterError!void {
        for (self.states.items) |existing| {
            if (existing == spec) return;
        }
        try self.states.append(self.allocator, spec);
    }
};

test "a registry rejects a second tactic of one name" {
    try @import("../tactics.zig").require("search");
    var registry = try Registry.initBuiltin(std.testing.allocator);
    defer registry.deinit();
    const auto = registry.find("auto?") orelse return error.TestExpectedTactic;
    try std.testing.expectError(error.DuplicateTactic, registry.add(auto.*));
    try std.testing.expect(registry.find("auto") == null);
}
