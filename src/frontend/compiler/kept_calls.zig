//! What tactic calls (`auto!`) came to in an editor's earlier checks of the
//! same proof, so that an edit runs again only the tactics it affects.
//!
//! Two things are kept, by theorem:
//!
//! - The proof a call found, under its goal and its arguments, and under
//!   the whole proof's text where the line leaves the goal open: it was
//!   chosen to suit the lines around it. It stands in for the call when the
//!   line is checked again, like any proof, and the tactic runs only when
//!   that check fails. It need not be what the tactic would find now; the
//!   compile, which keeps nothing, runs it.
//! - The error of a line whose calls came to nothing. No check can confirm
//!   a miss, so it is kept under everything the line's check can see: the
//!   theory, the facts before it and the line itself.
//!
//! While a proof is being worked on, everything found in it is kept, so
//! that a passing error costs nothing found before it. Once the proof
//! holds, what its check did not use is dropped (`settle`).
//!
//! Part of the check memo (`check_memo.zig`), which spares whole proofs.

const std = @import("std");
const Allocator = std.mem.Allocator;
const ArenaAllocator = @import("../arena_allocator.zig").ArenaAllocator;
const Diagnostic = @import("../diag.zig").Diagnostic;
const ProofScript = @import("../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Span = ProofScript.Span;
const Memo = @import("./check_memo.zig");
const Proof = @import("../tactic/source/land.zig").Proof;
const tactic_call = @import("../tactic/call.zig");

pub const KeptCalls = struct {
    allocator: Allocator,
    /// By a hash of the unit's root and the theorem's name.
    theorems: std.AutoHashMapUnmanaged(u64, *Theorem) = .empty,
    /// Tactics run by checks that could have used what is kept.
    runs: usize = 0,

    pub const Theorem = struct {
        proofs: std.AutoHashMapUnmanaged(u64, *Entry(Proof)) = .empty,
        failures: std.AutoHashMapUnmanaged(u64, *Entry(Failure)) = .empty,
        /// The check that runs, or ran last.
        check: u32 = 0,
    };

    pub const Failure = struct {
        err: anyerror,
        diagnostic: Diagnostic,
        /// Where the line's span began.
        line_start: usize,
    };

    fn Entry(comptime T: type) type {
        return struct {
            arena: ArenaAllocator,
            /// The last check that used it.
            check: u32,
            value: T,
        };
    }

    pub fn deinit(self: *KeptCalls) void {
        var theorems = self.theorems.valueIterator();
        while (theorems.next()) |slot| {
            const theorem = slot.*;
            self.drop(&theorem.proofs, null);
            self.drop(&theorem.failures, null);
            theorem.proofs.deinit(self.allocator);
            theorem.failures.deinit(self.allocator);
            self.allocator.destroy(theorem);
        }
        self.theorems.deinit(self.allocator);
        self.* = undefined;
    }

    /// What is kept for the theorem `name` of the unit `root`, whose check
    /// begins.
    pub fn begin(self: *KeptCalls, root: u64, name: []const u8) !*Theorem {
        const slot = try self.theorems.getOrPut(self.allocator, std.hash.Wyhash.hash(root, name));
        if (!slot.found_existing) {
            errdefer self.theorems.removeByPtr(slot.key_ptr);
            slot.value_ptr.* = try self.allocator.create(Theorem);
            slot.value_ptr.*.* = .{};
        }
        slot.value_ptr.*.check +%= 1;
        return slot.value_ptr.*;
    }

    /// The theorem's proof holds: drop what its check did not use.
    pub fn settle(self: *KeptCalls, theorem: *Theorem) void {
        self.drop(&theorem.proofs, theorem.check);
        self.drop(&theorem.failures, theorem.check);
    }

    /// Drop the entries of `map` that check `used` did not use; all of them
    /// when it is null.
    fn drop(self: *KeptCalls, map: anytype, used: ?u32) void {
        var entries = map.iterator();
        while (entries.next()) |slot| {
            const entry = slot.value_ptr.*;
            if (used) |check| if (entry.check == check) continue;
            entry.arena.deinit();
            self.allocator.destroy(entry);
            // Removing leaves the rest in place.
            map.removeByPtr(slot.key_ptr);
        }
    }

    pub fn proof(theorem: *Theorem, key: u64) ?Proof {
        const entry = theorem.proofs.get(key) orelse return null;
        entry.check = theorem.check;
        return entry.value;
    }

    pub fn keepProof(self: *KeptCalls, theorem: *Theorem, key: u64, found: Proof) !void {
        var arena = ArenaAllocator.init(self.allocator);
        errdefer arena.deinit();
        const value = try tactic_call.copyProof(arena.allocator(), found);
        try self.put(Proof, &theorem.proofs, key, theorem.check, arena, value);
    }

    /// The failure of the line at `line`, its spans where the line is now.
    pub fn failure(theorem: *Theorem, key: u64, line: Span) ?Failure {
        const entry = theorem.failures.get(key) orelse return null;
        entry.check = theorem.check;
        var moved = entry.value;
        const delta = @as(i64, @intCast(line.start)) - @as(i64, @intCast(moved.line_start));
        moved.diagnostic = Memo.relocateDiagnostic(moved.diagnostic, delta);
        return moved;
    }

    /// Keep that the line at `line` failed with `err`, unless `diagnostic`
    /// has a span elsewhere, which an edit could move by itself.
    pub fn keepFailure(
        self: *KeptCalls,
        theorem: *Theorem,
        key: u64,
        line: Span,
        err: anyerror,
        diagnostic: Diagnostic,
    ) !void {
        if (!Memo.spansRecordable(diagnostic, line)) return;
        var arena = ArenaAllocator.init(self.allocator);
        errdefer arena.deinit();
        const copy = try Memo.dupeDiagnostic(arena.allocator(), diagnostic);
        try self.put(Failure, &theorem.failures, key, theorem.check, arena, .{
            .err = err,
            .diagnostic = copy,
            .line_start = line.start,
        });
    }

    fn put(
        self: *KeptCalls,
        comptime T: type,
        map: *std.AutoHashMapUnmanaged(u64, *Entry(T)),
        key: u64,
        check: u32,
        arena: ArenaAllocator,
        value: T,
    ) !void {
        try map.ensureUnusedCapacity(self.allocator, 1);
        const entry = try self.allocator.create(Entry(T));
        entry.* = .{ .arena = arena, .check = check, .value = value };
        const slot = map.getOrPutAssumeCapacity(key);
        if (slot.found_existing) {
            slot.value_ptr.*.arena.deinit();
            self.allocator.destroy(slot.value_ptr.*);
        }
        slot.value_ptr.* = entry;
    }
};

/// What each tactic call of a compile came to, in the order it came to
/// them. The analysis that explains a failed compile walks the same text
/// again, and takes these instead of running the tactics twice.
pub const FoundCalls = struct {
    arena: ArenaAllocator,
    calls: std.ArrayListUnmanaged(Call) = .empty,
    /// The place of each theorem's first call among `calls`, where the rest
    /// of its calls follow.
    theorems: std.StringHashMapUnmanaged(usize) = .empty,

    const Call = struct { theorem: []const u8, span: Span, came_to: Outcome };

    /// A compile has at most one failure, and a diagnostic is large.
    pub const Outcome = union(enum) {
        proof: Proof,
        failure: *const struct { err: anyerror, diagnostic: Diagnostic },
    };

    pub fn init(allocator: Allocator) FoundCalls {
        return .{ .arena = .init(allocator) };
    }

    pub fn deinit(self: *FoundCalls) void {
        self.arena.deinit();
        self.* = undefined;
    }

    /// What the `nth` call of `theorem` came to, which is at `span`; null
    /// when the compile did not get to it.
    pub fn get(self: *const FoundCalls, theorem: []const u8, nth: usize, span: Span) ?Outcome {
        const place = (self.theorems.get(theorem) orelse return null) + nth;
        if (place >= self.calls.items.len) return null;
        const call = self.calls.items[place];
        if (!std.mem.eql(u8, call.theorem, theorem) or !std.meta.eql(call.span, span)) return null;
        return call.came_to;
    }

    /// Add a call of `theorem`, the one whose calls were added last or one
    /// with none yet.
    pub fn add(self: *FoundCalls, theorem: []const u8, span: Span, came_to: Outcome) !void {
        const allocator = self.arena.allocator();
        const slot = try self.theorems.getOrPut(allocator, theorem);
        if (!slot.found_existing) {
            slot.key_ptr.* = try allocator.dupe(u8, theorem);
            slot.value_ptr.* = self.calls.items.len;
        }
        try self.calls.append(allocator, .{
            .theorem = slot.key_ptr.*,
            .span = span,
            .came_to = switch (came_to) {
                .proof => |proof| .{ .proof = try tactic_call.copyProof(allocator, proof) },
                .failure => |failure| failure: {
                    const copy = try allocator.create(@TypeOf(failure.*));
                    copy.* = .{
                        .err = failure.err,
                        .diagnostic = try Memo.dupeDiagnostic(allocator, failure.diagnostic),
                    };
                    break :failure .{ .failure = copy };
                },
            },
        });
    }
};

/// A key made of parts, kept apart by their lengths.
pub const KeyHasher = struct {
    state: std.hash.Wyhash = .init(0),

    pub fn text(self: *KeyHasher, part: []const u8) void {
        self.number(part.len);
        self.state.update(part);
    }

    pub fn number(self: *KeyHasher, part: u64) void {
        self.state.update(std.mem.asBytes(&part));
    }

    /// `app` without its spans.
    pub fn application(self: *KeyHasher, app: RuleApplication) void {
        self.text(app.rule_name);
        self.number(app.arg_bindings.len);
        for (app.arg_bindings) |binding| {
            self.text(binding.name);
            self.text(binding.formula.text);
        }
        self.number(app.search_params.len);
        for (app.search_params) |param| {
            self.text(param.name);
            self.number(param.value);
        }
        self.number(app.refs.len);
        for (app.refs) |ref| {
            self.number(@backingInt(ref));
            switch (ref) {
                .hyp => |hyp| if (hyp.name) |name| self.text(name) else self.number(hyp.index),
                .line => |line| self.text(line.label),
                .application => |child| self.application(child),
            }
        }
    }

    pub fn final(self: *KeyHasher) u64 {
        return self.state.final();
    }
};
