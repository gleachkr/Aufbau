//! The `@auto` directive and what it records: how `auto?` may use a rule.

const std = @import("std");
const Allocator = std.mem.Allocator;
const tactic = @import("../../tactic/api.zig");
const hasPremiseOnlyBinder = @import("../../rules.zig").hasPremiseOnlyBinder;

/// A theory's `@auto` rules, by rule id.
pub const AutoRules = struct {
    /// `@auto forward`: rules for forward saturation.
    forward: std.AutoHashMapUnmanaged(u32, void) = .empty,
    /// `@auto eager` rules → intra-band priority (1 = tried earliest).
    /// Every hypothesis binder of one is determined by its conclusion
    /// (`handleEager`).
    eager: std.AutoHashMapUnmanaged(u32, u8) = .empty,
    /// `@auto bridge`: a rule applied only with its premises already in
    /// hand (pool refs, forward-derived facts), never generating a premise.
    /// Weakening is the model case: `g ⊢ a > g , h ⊢ a` bridges a fact
    /// stated for a sub-context to a goal in a larger one; as a generating
    /// step it would choose which goal members to forget (2^n child
    /// searches that prove nothing a child of the goal could not).
    bridge: std.AutoHashMapUnmanaged(u32, void) = .empty,

    pub const state_spec = tactic.stateSpec(AutoRules);

    const none: AutoRules = .{};

    /// The theory's `@auto` rules; none when the search provider's
    /// directives are not in the registry.
    pub fn of(states: *const tactic.States) *const AutoRules {
        return states.get(AutoRules) orelse &none;
    }

    pub fn clone(self: *const AutoRules, allocator: Allocator) Allocator.Error!AutoRules {
        return .{
            .forward = try self.forward.clone(allocator),
            .eager = try self.eager.clone(allocator),
            .bridge = try self.bridge.clone(allocator),
        };
    }

    pub fn isForward(self: *const AutoRules, rule_id: u32) bool {
        return self.forward.contains(rule_id);
    }

    pub fn forwardCount(self: *const AutoRules) usize {
        return self.forward.count();
    }

    /// The rule's `@auto eager` priority (1 = earliest), or null when it
    /// is not in the eager band.
    pub fn eagerPriority(self: *const AutoRules, rule_id: u32) ?u8 {
        return self.eager.get(rule_id);
    }

    pub fn eagerCount(self: *const AutoRules) usize {
        return self.eager.count();
    }

    pub fn isBridge(self: *const AutoRules, rule_id: u32) bool {
        return self.bridge.contains(rule_id);
    }
};

pub const directive: tactic.Directive = .{
    .name = "@auto",
    .summary = "search automation",
    .assertion = true,
    .handle = handle,
};

fn handle(_: ?*anyopaque, site: *const tactic.DirectiveSite) anyerror!void {
    const rules = site.states.get(AutoRules).?;
    const allocator = site.states.allocator;
    var iter = std.mem.tokenizeAny(u8, site.args, " \t");
    const mode = iter.next() orelse return error.InvalidAutoAnnotation;
    if (std.mem.eql(u8, mode, "eager")) return handleEager(rules, site, &iter);
    if (iter.next() != null) return error.InvalidAutoAnnotation;
    if (std.mem.eql(u8, mode, "forward")) {
        const rule_id = site.env.getRuleId(site.name) orelse return;
        try rules.forward.put(allocator, rule_id, {});
    } else if (std.mem.eql(u8, mode, "bridge")) {
        const rule_id = site.env.getRuleId(site.name) orelse return;
        // A bridge links facts in hand to the goal; without a premise
        // there is nothing to link.
        if (site.env.rules.items[rule_id].hyps.len == 0) return error.BridgeRuleHasNoHypotheses;
        try rules.bridge.put(allocator, rule_id, {});
    } else {
        return error.InvalidAutoAnnotation;
    }
}

/// `@auto eager [N]`: the rule joins the eager band — tried before the
/// other rules, committed to once an application reaches its subgoals (the
/// set-commit cut), and exempt from the `max_depth` budget (a "don't-care"
/// decomposition step). `N` is the intra-band priority (1 = earliest, the
/// default).
///
/// The rule must be invertible-shaped: every hypothesis binder determined
/// by the conclusion. A premise-only witness binder (`rex`-style
/// contraction) would make a depth-free eager step a self-feeding cascade,
/// so it is an annotation error.
fn handleEager(
    rules: *AutoRules,
    site: *const tactic.DirectiveSite,
    iter: *std.mem.TokenIterator(u8, .any),
) !void {
    var priority: u8 = 1;
    if (iter.next()) |token| {
        priority = std.fmt.parseInt(u8, token, 10) catch
            return error.InvalidAutoAnnotation;
        if (priority == 0) return error.InvalidAutoAnnotation;
        if (iter.next() != null) return error.InvalidAutoAnnotation;
    }
    const rule_id = site.env.getRuleId(site.name) orelse return;
    const rule = &site.env.rules.items[rule_id];
    // A premise-only binder would be left as an open witness.
    if (hasPremiseOnlyBinder(rule.args, rule.concl, rule.hyps)) {
        return error.EagerRuleDefersWitness;
    }
    try rules.eager.put(site.states.allocator, rule_id, priority);
}
