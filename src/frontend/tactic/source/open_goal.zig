//! The code actions on an open goal `?`: apply a rule whose conclusion
//! matches the goal, or, on a line with a concrete statement, admit it with
//! `sorry!`.
//!
//! Applying a rule cites, for each premise the goal and the references
//! fix completely, a theorem hypothesis or earlier line that states it, and
//! leaves the other premises open. On a line they become new `?` lines above
//! it, with the premise as their statement; inline they become `?` in place.
//! A premise still partly unknown is never closed: which fact it should cite
//! is a choice, not something the goal decides. References written on the
//! `?` (`? [l1, ?]`) make that choice: they are the rule's first premises in
//! order, any past them open, and the rule is probed with the facts they
//! cite, so it must accept them and what they fix can complete the others
//! (`ApplyOptions.premises`).
//!
//! A rule variable the goal leaves open is a fresh named unknown (`?a`)
//! when its sort has an `@unknown` prefix, so the premises that mention it
//! share it by name; a named unknown in the goal keeps its name. A share of
//! an idempotent context split counts as open unless the split is forced
//! (`openShares`), so a premise holding it cites no fact. A bound variable
//! only the premises mention counts as open too, whatever variable the
//! probe picked for it, unless a fact the `?` cites mentions it
//! (`∃ ?x ?p` for `ex_elim`'s major premise). Any other part still unknown
//! is written with its sort's `@hole` token; a rule that would need a hole
//! in a sort without one, or an unnamed one where a term takes a bound
//! variable, is not offered. A `@fresh` variable a stated premise mentions
//! is written as a binding (`freshPins`).

const std = @import("std");
const types = @import("../types.zig");
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const ProofScript = @import("../../proof_script.zig");
const TextUtil = @import("../../text_util.zig");
const OpenTerms = @import("../../compiler/inference/open_terms.zig");
const OpenGoals = @import("../../compiler/check/open_goals.zig");
const mintHintHole = @import("../../compiler/check/inline_hints.zig").mintHintHole;
const Ref = ProofScript.Ref;
const ProofLine = ProofScript.ProofLine;
const RuleApplication = ProofScript.RuleApplication;
const ApplyCandidate = types.ApplyCandidate;
const RuleDecl = @import("../../env.zig").RuleDecl;
const Rules = @import("../../rules.zig");
const TemplateExpr = Rules.TemplateExpr;
const AcuiBag = @import("../../acui_bag.zig");
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const TrustedParser = @FieldType(@import("../../parse_recovery.zig").MM0Parser, "core");
const Context = types.Context;
const Goal = types.Goal;
const SourceSuggestion = types.SourceSuggestion;

/// Where the `?` stands.
pub const Site = struct {
    proof_src: []const u8,
    /// The lines of its block, for fresh labels and the facts before it.
    block_lines: []const ProofLine,
    line_index: usize,
    /// The `?` itself: the line's application, or an inline one in it.
    marker: RuleApplication,
    /// Whether the `?` justifies the whole line.
    top_level: bool,
    context: *const Context,
    theorem: *const TheoremContext,
};

/// The actions for the `?` at `site`: every rule application (those the
/// facts close completely first, then those whose open premises are all
/// concrete, then the rest, each group in the order of `candidates`), then
/// the `sorry!` admission when `goal` is concrete.
/// `candidates` were probed with the `?`'s refs (`ApplyOptions.premises`).
/// Allocates from `allocator` without freeing: give it an arena.
pub fn actions(
    allocator: std.mem.Allocator,
    site: Site,
    candidates: []ApplyCandidate,
    goal: Goal,
) ![]const SourceSuggestion {
    var items = std.ArrayListUnmanaged(SourceSuggestion).empty;
    const pool = try facts(allocator, site);
    const labels = try ProofScript.FreshLabels.init(
        allocator,
        site.block_lines[site.line_index].label,
        site.block_lines,
    );
    // Only a line states its premises, so only a line names their unknowns.
    const names: ?NameSet = if (site.top_level) try unknownNames(allocator, site) else null;
    var planned = std.ArrayListUnmanaged(Planned).empty;
    for (candidates) |*candidate| {
        if (try plan(allocator, site, pool, labels, names, candidate)) |p| {
            try planned.append(allocator, p);
        }
    }
    // Stable: each tier keeps the order of `candidates`.
    std.mem.sort(Planned, planned.items, {}, Planned.lessThan);
    for (planned.items) |p| {
        try items.append(allocator, p.suggestion);
    }

    if (site.top_level and goal == .concrete) {
        try items.append(allocator, .{
            .title = "Admit with sorry!",
            .replacement = "sorry!",
            .replace_span = site.marker.span,
        });
    }
    return try items.toOwnedSlice(allocator);
}

const Planned = struct {
    suggestion: SourceSuggestion,
    /// 0: every premise cited; 1: every open premise concrete; 2: some
    /// open premise partly unknown.
    tier: u2,

    fn lessThan(_: void, lhs: Planned, rhs: Planned) bool {
        return lhs.tier < rhs.tier;
    }
};

/// A fact a premise may cite.
const Fact = struct {
    expr: ExprId,
    /// The reference as written in the proof.
    text: []const u8,
};

/// The theorem's hypotheses, then the lines before the `?` that can be
/// cited, in source order.
fn facts(allocator: std.mem.Allocator, site: Site) ![]const Fact {
    var out = std.ArrayListUnmanaged(Fact).empty;
    for (site.theorem.theorem_hyps.items, 0..) |expr, idx| {
        try out.append(allocator, .{
            .expr = expr,
            .text = try std.fmt.allocPrint(allocator, "#{d}", .{idx + 1}),
        });
    }
    for (site.block_lines[0..site.line_index]) |line| {
        const line_idx = site.context.labels.get(line.label) orelse continue;
        if (line_idx >= site.context.checked.items.len) continue;
        try out.append(allocator, .{
            .expr = site.context.checked.items[line_idx].expr,
            .text = line.label,
        });
    }
    return try out.toOwnedSlice(allocator);
}

/// The action applying `candidate`, or null when an open premise cannot be
/// written.
fn plan(
    allocator: std.mem.Allocator,
    site: Site,
    pool: []const Fact,
    block_labels: ProofScript.FreshLabels,
    /// The unknown names the proof uses, on a line; null inline.
    names: ?NameSet,
    candidate: *ApplyCandidate,
) !?Planned {
    const rule = &site.context.env.rules.items[candidate.rule_id];
    const premises = rule.hyps;
    // The probe ran only rules with at least as many premises as are
    // written, checked the facts they cite and folded those into the
    // bindings.
    const written = site.marker.refs;
    const theorem = &candidate.theorem;
    const shares = try openShares(allocator, site, rule, candidate);
    const bindings = if (names) |used|
        try nameOpenBinders(allocator, site, rule, candidate, shares, used)
    else
        candidate.bindings;
    // A premise the probe settled names what was renamed the same way as
    // the premises still open.
    const renamed = !std.mem.eql(?ExprId, bindings, candidate.bindings);

    // The open premises, written out when the `?` is a line of its own.
    var open_lines = std.ArrayListUnmanaged(u8).empty;
    var labels: ProofScript.FreshLabels = .{
        .base = block_labels.base,
        .used = try block_labels.used.clone(allocator),
    };
    var tier: u2 = 0;
    var refs = std.ArrayListUnmanaged(u8).empty;
    // The first `?` the action writes, in `open_lines` on a line, in `refs`
    // inline.
    var first_open: ?usize = null;
    // The variables the premises this action states mention: the facts it
    // cites and the lines it adds.
    var stated_deps: u55 = 0;
    for (premises, candidate.unresolved_hyps, 0..) |premise, unresolved, idx| {
        if (idx != 0) try refs.appendSlice(allocator, ", ");
        // A ref written on the `?` stays as written, unless it is a `?`.
        if (idx < written.len) {
            const ref = written[idx];
            if (!isOpenRef(ref)) {
                try refs.appendSlice(allocator, refText(site.proof_src, ref));
                continue;
            }
        }
        // An open premise: closed by a fact if one states it. What the
        // probe bound an open share to is a guess, so a premise holding
        // one is not known.
        const concrete = unresolved.expected;
        const known = if (concrete) |expr|
            !theorem.containsPlaceholder(expr) and !mentionsAny(premise, shares)
        else
            false;
        if (known) if (factStating(pool, concrete.?)) |text| {
            try refs.appendSlice(allocator, text);
            stated_deps |= try theorem.exprDeps(concrete.?, .{});
            continue;
        };
        tier = @max(tier, @as(u2, if (known) 1 else 2));
        if (!site.top_level) {
            if (first_open == null) first_open = refs.items.len;
            try refs.append(allocator, '?');
            continue;
        }
        const settled = if (renamed) null else concrete;
        const statement = settled orelse (try OpenTerms.instantiateTemplateHoley(
            theorem,
            site.context.env,
            site.context.registry,
            rule,
            premise,
            bindings,
            .{ .placeholder_factory = .{ .makeFn = mintHintHole } },
        ) orelse return null);
        if (holeInBoundSlot(theorem, site.context.env, statement)) return null;
        const text = (try OpenGoals.formatStatement(
            allocator,
            theorem,
            site.context.env,
            site.context.parser,
            &candidate.theorem_vars,
            statement,
        )) orelse return null;
        stated_deps |= try theorem.exprDeps(statement, .{});
        const label = try labels.next(allocator);
        try open_lines.print(allocator, "{s}{s}: $ {s} $ by ?\n", .{
            indentOf(site),
            label,
            text,
        });
        if (first_open == null) first_open = open_lines.items.len - "?\n".len;
        try refs.appendSlice(allocator, label);
    }

    const pins = (try freshPins(allocator, site, candidate, stated_deps)) orelse return null;
    const application = if (premises.len == 0)
        try std.fmt.allocPrint(allocator, "{s}{s}{s}", .{
            rule.name,
            pins,
            if (site.top_level) "" else " []",
        })
    else
        try std.fmt.allocPrint(allocator, "{s}{s} [{s}]", .{ rule.name, pins, refs.items });
    const title = try std.fmt.allocPrint(allocator, "Apply {s}", .{application});
    if (!site.top_level) return .{
        .suggestion = .{
            .title = title,
            .replacement = application,
            .replace_span = site.marker.span,
            .cursor = if (first_open) |at| rule.name.len + pins.len + " [".len + at else null,
        },
        .tier = tier,
    };

    // The line itself keeps its label, statement and whatever follows the
    // application (a comment, the newline).
    const line = site.block_lines[site.line_index];
    try open_lines.print(allocator, "{s}{s}: {s} by {s}{s}", .{
        indentOf(site),
        line.label,
        site.proof_src[line.assertion.span.start..line.assertion.span.end],
        application,
        site.proof_src[line.application.span.end..line.span.end],
    });
    return .{
        .suggestion = .{
            .title = title,
            .replacement = try open_lines.toOwnedSlice(allocator),
            .replace_span = line.span,
            .cursor = first_open,
        },
        .tier = tier,
    };
}

/// `candidate.bindings` with each variable the goal leaves open, in a sort
/// with an `@unknown` prefix, a new named unknown: the prefix and the
/// variable's name (`?a`), or with a number after it (`?a1`, …) when the
/// proof uses that name already (`used`). A variable whose name would not
/// read back as an unknown of its sort stays open. One that stands where the goal has
/// a part with a hole in it is that part, which the probe bound it to, names
/// included; a bare anonymous hole says nothing a new name would not, so a
/// variable bound to one is named too. A bound variable is named when the
/// probe left it a stand-in, or when only premises the `?` does not cite
/// mention it: the goal cannot fix it, so what the probe bound it to was a
/// choice.
fn nameOpenBinders(
    allocator: std.mem.Allocator,
    site: Site,
    rule: *const RuleDecl,
    candidate: *ApplyCandidate,
    /// `openShares` of the candidate.
    shares: []const bool,
    used: NameSet,
) ![]const ?ExprId {
    const parser = &site.context.parser.core;
    const bindings = try allocator.dupe(?ExprId, candidate.bindings);
    if (parser.sort_unknown_prefixes.count() == 0) return bindings;
    var minted = std.ArrayListUnmanaged([]const u8).empty;
    for (rule.args, rule.arg_names, 0..) |arg, arg_name, idx| {
        if (idx >= bindings.len) continue;
        if (bindings[idx]) |bound| {
            const open = if (arg.bound)
                isUnnamedPlaceholder(&candidate.theorem, bound) or
                    (!Rules.templateMentionsBinder(rule.concl, idx) and !cited(site, rule, idx))
            else
                shares[idx] or isAnonymousHole(&candidate.theorem, bound);
            if (!open) continue;
        }
        const prefix = parser.sort_unknown_prefixes.get(arg.sort_name) orelse continue;
        const base = arg_name orelse continue;
        const name = (try freshUnknown(allocator, parser, prefix, base, used, minted.items)) orelse continue;
        try minted.append(allocator, name);
        bindings[idx] = try candidate.theorem.addNamedLineHolePlaceholder(arg.sort_name, name);
    }
    return bindings;
}

/// For each rule variable, whether it is a share of a context the goal does
/// not fix: a member of an idempotent bag in the conclusion that no premise
/// the `?` cites mentions and the conclusion mentions nowhere else, unless
/// the split is forced. Such a share may take any of the bag's members,
/// whatever the probe bound it or its sibling shares to.
fn openShares(
    allocator: std.mem.Allocator,
    site: Site,
    rule: *const RuleDecl,
    candidate: *const ApplyCandidate,
) ![]const bool {
    const Walk = struct {
        site: Site,
        rule: *const RuleDecl,
        candidate: *const ApplyCandidate,
        open: []bool,

        fn visit(self: *@This(), template: TemplateExpr) void {
            const app = switch (template) {
                .binder => return,
                .app => |app| app,
            };
            const combiner = AcuiBag.Combiner.of(self.site.context.registry, self.site.context.env, app.term_id) orelse
                return for (app.args) |arg| self.visit(arg);
            if (!combiner.law.isIdempotent()) return for (app.args) |arg| self.visit(arg);
            const bag = combiner.flattenTemplate(template) orelse return;
            const members = bag.slice();
            // Whether a fixed member adds a member, whether a share does
            // (by the probe's guess), and whether there are two shares.
            var fixed_filled = false;
            var share_filled = false;
            var first_share: ?usize = null;
            var several = false;
            for (members) |member| {
                if (member == .app) self.visit(member);
                const filled = !self.empty(combiner, member);
                if (self.share(member, members)) |binder| {
                    share_filled = share_filled or filled;
                    if (first_share) |first| {
                        several = several or first != binder;
                    } else first_share = binder;
                } else fixed_filled = fixed_filled or filled;
            }
            // A lone share beside empty members is the whole bag, and with
            // nothing in the bag every share is empty; otherwise each share
            // may take any of the bag's members.
            if (!fixed_filled and !(several and share_filled)) return;
            for (members) |member| {
                if (self.share(member, members)) |binder| self.open[binder] = true;
            }
        }

        /// The variable `member` is, when it is a share: no premise the `?`
        /// cites mentions it and the conclusion mentions it nowhere else.
        fn share(self: *const @This(), member: TemplateExpr, members: []const TemplateExpr) ?usize {
            const binder = switch (member) {
                .binder => |binder| binder,
                .app => return null,
            };
            if (cited(self.site, self.rule, binder) or self.elsewhere(binder, members)) return null;
            return binder;
        }

        /// Whether the conclusion mentions `binder` outside `members`, where
        /// the goal fixes it.
        fn elsewhere(self: *const @This(), binder: usize, members: []const TemplateExpr) bool {
            var in_bag: usize = 0;
            for (members) |member| in_bag += mentionCount(member, binder);
            return mentionCount(self.rule.concl, binder) > in_bag;
        }

        /// Whether `member` adds no member: the unit, or a variable bound
        /// to it.
        fn empty(self: *const @This(), combiner: AcuiBag.Combiner, member: TemplateExpr) bool {
            return switch (member) {
                .binder => |binder| {
                    const bindings = self.candidate.bindings;
                    const bound = (if (binder < bindings.len) bindings[binder] else null) orelse return false;
                    return combiner.isUnit(&self.candidate.theorem, bound);
                },
                .app => |app| combiner.unit != null and app.term_id == combiner.unit.?,
            };
        }
    };
    const open = try allocator.alloc(bool, rule.args.len);
    @memset(open, false);
    var walk: Walk = .{ .site = site, .rule = rule, .candidate = candidate, .open = open };
    walk.visit(rule.concl);
    return open;
}

/// Whether a premise the `?` cites mentions `binder`.
fn cited(site: Site, rule: *const RuleDecl, binder: usize) bool {
    const written = site.marker.refs;
    for (written, rule.hyps[0..written.len]) |ref, premise| {
        if (!isOpenRef(ref) and Rules.templateMentionsBinder(premise, binder)) return true;
    }
    return false;
}

/// How often `template` mentions binder `idx`.
fn mentionCount(template: TemplateExpr, idx: usize) usize {
    return switch (template) {
        .binder => |b| @intFromBool(b == idx),
        .app => |app| blk: {
            var count: usize = 0;
            for (app.args) |arg| count += mentionCount(arg, idx);
            break :blk count;
        },
    };
}

/// Whether `template` mentions a binder `binders` marks.
fn mentionsAny(template: TemplateExpr, binders: []const bool) bool {
    for (binders, 0..) |marked, idx| {
        if (marked and Rules.templateMentionsBinder(template, idx)) return true;
    }
    return false;
}

/// Whether `ref` is a `?`: a premise still to prove.
fn isOpenRef(ref: Ref) bool {
    return ref == .application and ProofScript.isOpenGoalRuleName(ref.application.rule_name);
}

/// Whether `expr` has a hole where its term takes a bound variable, which
/// no hole token can fill (`∃ _obj p` does not parse); a named unknown
/// may stand there (`∃ ?x p`).
fn holeInBoundSlot(theorem: *const TheoremContext, env: *const GlobalEnv, expr: ExprId) bool {
    return theorem.exprAny(expr, env, struct {
        fn pred(globals: *const GlobalEnv, self: *const TheoremContext, id: ExprId) bool {
            const app = switch (self.interner.node(id).*) {
                .app => |app| app,
                .variable, .placeholder => return false,
            };
            const args = globals.terms.items[app.term_id].args;
            for (app.args, args) |arg, info| {
                if (info.bound and isUnnamedPlaceholder(self, arg)) return true;
            }
            return false;
        }
    }.pred);
}

/// Whether `expr` is a placeholder no name stands for.
fn isUnnamedPlaceholder(theorem: *const TheoremContext, expr: ExprId) bool {
    const pid = switch (theorem.interner.node(expr).*) {
        .placeholder => |pid| pid,
        .app, .variable => return false,
    };
    const info = theorem.placeholderInfo(pid) orelse return true;
    return info.name == null;
}

fn isAnonymousHole(theorem: *const TheoremContext, expr: ExprId) bool {
    const pid = switch (theorem.interner.node(expr).*) {
        .placeholder => |pid| pid,
        .app, .variable => return false,
    };
    const info = theorem.placeholderInfo(pid) orelse return false;
    return info.line_hole and info.name == null;
}

/// `prefix` and `base`, numbered when `used` or `minted` already has that
/// name. Null when the token would not read as an unknown with `prefix`.
fn freshUnknown(
    allocator: std.mem.Allocator,
    parser: *const TrustedParser,
    prefix: []const u8,
    base: []const u8,
    used: NameSet,
    minted: []const []const u8,
) !?[]const u8 {
    for (base) |c| {
        if (parser.left_delims[c] or parser.right_delims[c]) return null;
    }
    var number: usize = 0;
    while (true) : (number += 1) {
        const name = if (number == 0)
            try std.mem.concat(allocator, u8, &.{ prefix, base })
        else
            try std.fmt.allocPrint(allocator, "{s}{s}{d}", .{ prefix, base, number });
        const read = parser.unknownPrefixOf(name) orelse return null;
        if (!std.mem.eql(u8, read, prefix) or parser.hole_tokens.contains(name)) return null;
        if (!used.contains(name) and !hasName(minted, name)) return name;
    }
}

/// Names of unknowns, as written.
const NameSet = std.StringHashMapUnmanaged(void);

/// The unknown names the `?`'s proof writes: every token of a statement or
/// a binding value, inline applications' included, that reads as a named
/// unknown.
fn unknownNames(allocator: std.mem.Allocator, site: Site) !NameSet {
    var names: NameSet = .empty;
    const parser = &site.context.parser.core;
    if (parser.sort_unknown_prefixes.count() == 0) return names;
    for (site.block_lines) |line| {
        try addUnknownNames(allocator, parser, &names, line.assertion.text);
        try addApplicationNames(allocator, parser, &names, line.application);
    }
    return names;
}

fn addApplicationNames(
    allocator: std.mem.Allocator,
    parser: *const TrustedParser,
    names: *NameSet,
    application: RuleApplication,
) !void {
    for (application.arg_bindings) |binding| {
        try addUnknownNames(allocator, parser, names, binding.formula.text);
    }
    for (application.refs) |ref| switch (ref) {
        .application => |child| try addApplicationNames(allocator, parser, names, child),
        .hyp, .line => {},
    };
}

fn addUnknownNames(
    allocator: std.mem.Allocator,
    parser: *const TrustedParser,
    names: *NameSet,
    math: []const u8,
) !void {
    var tokens: TextUtil.MathTokenCursor = .{
        .src = math,
        .left_delims = parser.left_delims,
        .right_delims = parser.right_delims,
    };
    while (tokens.next()) |token| {
        if (parser.unknownPrefixOf(token.text) != null) try names.put(allocator, token.text, {});
    }
}

fn hasName(names: []const []const u8, name: []const u8) bool {
    for (names) |other| {
        if (std.mem.eql(u8, other, name)) return true;
    }
    return false;
}

/// The bindings `candidate` must write for its `@fresh` binders: each one
/// whose variable a premise the action states mentions (`stated_deps`), as
/// ` (x := $ y $)`. The checker picks a `@fresh` variable absent from the
/// line's references, so it would pick another one there. Null when a
/// variable cannot be written.
fn freshPins(
    allocator: std.mem.Allocator,
    site: Site,
    candidate: *ApplyCandidate,
    stated_deps: u55,
) !?[]const u8 {
    const fresh = site.context.fresh_bindings.get(candidate.rule_id) orelse return "";
    const rule = &site.context.env.rules.items[candidate.rule_id];
    var pins = std.ArrayListUnmanaged(u8).empty;
    for (fresh) |decl| {
        const value = candidate.bindings[decl.target_arg_idx] orelse continue;
        if ((try candidate.theorem.exprDeps(value, .{})) & stated_deps == 0) continue;
        const text = (try OpenGoals.formatStatement(
            allocator,
            &candidate.theorem,
            site.context.env,
            site.context.parser,
            &candidate.theorem_vars,
            value,
        )) orelse return null;
        try pins.print(allocator, "{s}{s} := $ {s} $", .{
            if (pins.items.len == 0) " (" else ", ",
            rule.arg_names[decl.target_arg_idx].?,
            text,
        });
    }
    if (pins.items.len != 0) try pins.append(allocator, ')');
    return pins.items;
}

/// The first fact in `pool` that states `expr`.
fn factStating(pool: []const Fact, expr: ExprId) ?[]const u8 {
    for (pool) |fact| {
        if (fact.expr == expr) return fact.text;
    }
    return null;
}

fn refText(proof_src: []const u8, ref: Ref) []const u8 {
    const span = switch (ref) {
        .hyp => |hyp| hyp.span,
        .line => |line| line.span,
        .application => |app| app.span,
    };
    return proof_src[span.start..span.end];
}

fn indentOf(site: Site) []const u8 {
    const line = site.block_lines[site.line_index];
    return site.proof_src[line.span.start..line.label_span.start];
}
