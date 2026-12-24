//! Landing a tactic's fragments: from the proof structure a tactic found to
//! the edits a host offers.
//!
//! Every fragment is checked before it is offered. Its new lines go
//! through the checker's own walk, in order, as lines of the proof
//! (`Check.LineWalk.step`); then the marker's line is checked with the
//! fragment's `by` in the marker's place, or in place of the line's whole
//! application (`Fragment.whole_line`). A fragment that fails is dropped.
//! `by` is then trimmed to the bindings the checker cannot infer
//! (`trim.zig`), and the fragment rendered as the edit's text. The
//! bindings of a new line are left as the tactic gave them.

const std = @import("std");
const timer = @import("../timer.zig");
const types = @import("../types.zig");
const tactic = @import("../api.zig");
const candidate_mod = @import("../candidate.zig");
const report_mod = @import("./report.zig");
const trim_mod = @import("./trim.zig");
const proof_fit = @import("./proof_fit.zig");
const keptInProof = proof_fit.keptInProof;
const ProofScript = @import("../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Ref = ProofScript.Ref;
const Span = ProofScript.Span;
const CheckedIr = @import("../../checked_ir.zig");
const ViewTrace = @import("../../view_trace.zig");
const Check = @import("../../compiler/check.zig");
const TheoremContext = @import("../../expr.zig").TheoremContext;
const CompilerContext = @import("../../compiler/context.zig").CompilerContext;
const BindingOracle = @import("../../compiler/context.zig").BindingOracle;
const Site = @import("../source.zig").Site;
const Context = types.Context;
const Goal = types.Goal;
const NameExprMap = types.NameExprMap;
const SourceSuggestion = types.SourceSuggestion;
const SourceSuggestions = types.SourceSuggestions;

/// What trimming cost and where it fell short.
pub const TrimStats = struct {
    ns: u64 = 0,
    /// Suggestions offered with bindings the checker could have inferred.
    untrimmed: u32 = 0,
};

/// The edits for `outcome`'s fragments at `site`, the first that check, up
/// to the host's limit, and the call's status. Allocated on `site.work`.
pub fn land(site: *Site, outcome: tactic.Outcome) !SourceSuggestions {
    const work = site.work;
    // The checks have a budget of their own, so a search that spent its
    // whole budget still has its results checked.
    var checks: ?types.GlobalBudget =
        if (site.options.work_budget) |limit| types.GlobalBudget.init(limit) else null;
    const saved_budget = site.compiler.work_budget;
    site.compiler.work_budget = if (checks) |*budget| budget.workBudget() else null;
    defer site.compiler.work_budget = saved_budget;

    var stats: TrimStats = .{};
    const landing: SuggestionSite = .of(site, if (checks) |*budget| budget else null, &stats);
    const max_results = site.maxResults();
    var items: std.ArrayListUnmanaged(SourceSuggestion) = .empty;
    for (outcome.fragments) |fragment| {
        if (items.items.len >= max_results) break;
        const item = (try offer(site, landing, fragment)) orelse continue;
        if (offers(items.items, item.replacement)) continue;
        try items.append(work, item);
    }

    var result: SourceSuggestions = .{
        .allocator = work,
        .items = items.items,
        .target_span = site.match_span,
        .cost = outcome.cost,
        .line_searched = outcome.line_searched,
    };
    // A goal with holes was searched as its own line; a line that shares
    // one, by name or by citing this line, may need it otherwise. Asked
    // of what is offered, which trimming may have changed.
    if (result.items.len != 0) if (restOf(site)) |fit| {
        result.items = try keptInProof(fit, result.items);
    };
    result.cost.untrimmed = stats.untrimmed;
    result.cost.trim_ns = stats.ns;
    if (result.items.len != 0) {
        result.status = .found;
        return result;
    }
    result.status = outcome.miss;
    result.end = outcome.end;
    result.status_detail = outcome.broken orelse outcome.detail;
    if (outcome.retry.len != 0) {
        result.retry = try report_mod.retrySuggestion(work, site.proof_src, site.marker, outcome.retry);
    }
    return result;
}

/// A fragment that checks, as source: what a tactic call goes on with.
pub const Proof = struct {
    lines: []const ProofScript.ProofLine,
    by: Ref,
    whole_line: bool,
};

/// The first of `outcome`'s fragments that checks at `site`, with its
/// bindings as the tactic gave them, or null. Allocated on `site.work`.
/// The only one is returned unchecked: there is no other to take, and the
/// check of its line, which comes next, says what is wrong with it.
pub fn first(site: *Site, outcome: tactic.Outcome) !?Proof {
    if (outcome.fragments.len == 1) {
        const only = outcome.fragments[0];
        const fits = only.by == .application or (site.path.len != 0 and !only.whole_line);
        if (fits) return .{
            .lines = try written(site, only.lines) orelse return null,
            .by = only.by,
            .whole_line = only.whole_line,
        };
    }
    // As in `land`, the checks have a budget of their own.
    var checks: ?types.GlobalBudget =
        if (site.options.work_budget) |limit| types.GlobalBudget.init(limit) else null;
    const saved_budget = site.compiler.work_budget;
    site.compiler.work_budget = if (checks) |*budget| budget.workBudget() else null;
    defer site.compiler.work_budget = saved_budget;
    var stats: TrimStats = .{};
    const landing: SuggestionSite = .of(site, if (checks) |*budget| budget else null, &stats);
    var fitting = Fitting.init(site);

    for (outcome.fragments) |fragment| {
        const mark = site.walk.mark();
        var stood: std.ArrayListUnmanaged(ProofScript.ProofLine) = .empty;
        defer forget(site, mark, stood.items);
        if (!try stand(site, fragment.lines, &stood)) continue;
        if (!try landing.forFragment(fragment).validatesRef(site.work, fragment.by)) continue;
        if (fitting) |*fit| if (!try fit.admits(fragment.by, fragment.whole_line)) continue;
        return .{ .lines = stood.items, .by = fragment.by, .whole_line = fragment.whole_line };
    }
    return null;
}

/// Check `lines`, a fragment's, as the next lines of the proof, and add
/// each that checks to `stood`. They stand in the walk until `forget`.
/// False at the first that fails.
fn stand(
    site: *Site,
    lines: []const tactic.NewLine,
    stood: *std.ArrayListUnmanaged(ProofScript.ProofLine),
) !bool {
    for (try written(site, lines) orelse return false) |line| {
        if (!try checksAsLine(site, line)) return false;
        try stood.append(site.work, line);
    }
    return true;
}

/// `lines` as lines of the proof. Null when no text states one of them.
fn written(site: *Site, lines: []const tactic.NewLine) !?[]const ProofScript.ProofLine {
    if (lines.len == 0) return &.{};
    const names = try ViewTrace.DiagNames.build(
        site.work,
        site.theorem,
        site.context.parser,
        site.theorem_vars,
    );
    const out = try site.work.alloc(ProofScript.ProofLine, lines.len);
    for (lines, out) |new, *line| line.* = lineOf(new, try ViewTrace.formatExprSource(
        site.work,
        site.theorem,
        site.context.env,
        &names,
        new.assertion,
    ) orelse return null);
    return out;
}

fn forget(site: *Site, mark: Check.LineWalk.Mark, stood: []const ProofScript.ProofLine) void {
    for (stood) |line| _ = site.walk.labels.remove(line.label);
    site.walk.rewind(mark, &.{});
}

/// `new`, stated as `assertion`, as a line of the proof. It has no place
/// in the source.
fn lineOf(new: tactic.NewLine, assertion: []const u8) ProofScript.ProofLine {
    const none: Span = .{ .start = 0, .end = 0 };
    return .{
        .label = new.label,
        .label_span = none,
        .assertion = .{ .text = assertion, .span = none },
        .application = new.by,
        .span = none,
    };
}

/// The edit for `fragment`, or null when it does not check.
fn offer(site: *Site, landing: SuggestionSite, fragment: tactic.Fragment) !?SourceSuggestion {
    const work = site.work;
    var text: std.ArrayListUnmanaged(u8) = .empty;

    // The new lines stand, as lines of the proof, only while `by` is
    // checked against them.
    const mark = site.walk.mark();
    var stood: std.ArrayListUnmanaged(ProofScript.ProofLine) = .empty;
    defer forget(site, mark, stood.items);
    if (!try stand(site, fragment.lines, &stood)) return null;
    const indent = site.proof_src[site.line.span.start..site.line.label_span.start];
    for (stood.items) |line| {
        try text.print(work, "{s}{s}: $ {s} $ by ", .{ indent, line.label, line.assertion.text });
        try renderApplication(work, &text, line.application);
        try text.append(work, '\n');
    }

    const where = landing.forFragment(fragment);
    if (!try where.validatesRef(work, fragment.by)) return null;
    const by: Ref = switch (fragment.by) {
        .application => |app| .{ .application = try trim_mod.withNeededBindings(work, where, app) },
        .hyp, .line => fragment.by,
    };
    var replacement: std.ArrayListUnmanaged(u8) = .empty;
    if (where.path.len == 0) {
        // `validatesRef` admits only an application here.
        try renderApplication(work, &replacement, by.application);
    } else {
        try renderRef(work, &replacement, by);
    }
    const replaced = if (fragment.whole_line) site.line.application.span else site.marker.span;
    const title = fragment.title orelse try std.fmt.allocPrint(
        work,
        "Replace {s} with {s}",
        .{
            if (fragment.whole_line) try onOneLine(work, site.proof_src[replaced.start..replaced.end]) else site.marker.rule_name,
            replacement.items,
        },
    );
    if (fragment.lines.len == 0) return .{
        .title = title,
        .replacement = replacement.items,
        .replace_span = replaced,
    };
    // The lines go in front of the marker's line, which is otherwise kept
    // as written.
    try text.appendSlice(work, site.proof_src[site.line.span.start..replaced.start]);
    try text.appendSlice(work, replacement.items);
    try text.appendSlice(work, site.proof_src[replaced.end..site.line.span.end]);
    return .{
        .title = title,
        .replacement = text.items,
        .replace_span = site.line.span,
    };
}

/// The checker's walk at a marker, for a tactic that wants each line it
/// writes checked as it goes: a line that checks stands as the next line
/// of the proof, so that later ones may cite it, until `rewind` forgets
/// it. Nothing a trial admits is kept: a fragment's lines are checked
/// again when it lands.
pub const Trial = struct {
    site: *Site,
    names: ViewTrace.DiagNames,

    pub const Mark = Check.LineWalk.Mark;

    pub fn init(site: *Site) !Trial {
        return .{ .site = site, .names = try ViewTrace.DiagNames.build(
            site.work,
            site.theorem,
            site.context.parser,
            site.theorem_vars,
        ) };
    }

    pub fn mark(self: *const Trial) Mark {
        return self.site.walk.mark();
    }

    /// Whether `new` checks as the next line of the proof.
    pub fn admit(self: *Trial, new: tactic.NewLine) !bool {
        const site = self.site;
        const assertion = try ViewTrace.formatExprNamed(
            site.work,
            site.theorem,
            site.context.env,
            &self.names,
            new.assertion,
        );
        return try checksAsLine(site, lineOf(new, assertion));
    }

    /// Forget the lines admitted since `at`, whose labels are `labels`.
    pub fn rewind(self: *Trial, at: Mark, labels: []const []const u8) void {
        self.site.walk.rewind(at, labels);
    }
};

/// For a tactic whose search can go on past a proof it finds: whether the
/// rest of the marker's proof still checks with that proof in place. A
/// line whose statement has holes shares them with the lines that cite it
/// or name the same unknowns, which the line's own check does not see.
pub const Fitting = struct {
    site: *Site,
    fit: *proof_fit.Fit,

    /// Null when no other line can need the marker's line otherwise
    /// (`restOf`).
    pub fn init(site: *Site) ?Fitting {
        return .{ .site = site, .fit = restOf(site) orelse return null };
    }

    /// Whether the proof still checks with `by` for the marker, or, as
    /// `whole_line`, for its line's whole application
    /// (`Fragment.whole_line`).
    pub fn admits(self: *Fitting, by: Ref, whole_line: bool) !bool {
        const site = self.site;
        var text: std.ArrayListUnmanaged(u8) = .empty;
        defer text.deinit(site.work);
        if (whole_line or site.path.len == 0) switch (by) {
            .application => |app| try renderApplication(site.work, &text, app),
            .hyp, .line => return false,
        } else try renderRef(site.work, &text, by);
        const span = if (whole_line) site.line.application.span else site.marker.span;
        return self.fit.keeps(span, text.items);
    }
};

/// The check of the rest of the proof of `site`'s marker (`Site.rest`),
/// made when first asked for. Null when no other line can need the
/// marker's line otherwise: its statement has no hole, or it is its
/// proof's only line.
fn restOf(site: *Site) ?*proof_fit.Fit {
    if (site.line_goal != .holey or site.block.lines.len < 2) return null;
    if (site.rest == null) site.rest = .{
        .allocator = site.work,
        .point = site.point,
        .mm0_src = site.mm0_src,
        .proof_src = site.proof_src,
        .block = site.block,
    };
    return &site.rest.?;
}

/// `text` with each run of white space as one space.
fn onOneLine(allocator: std.mem.Allocator, text: []const u8) ![]const u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    var words = std.mem.tokenizeAny(u8, text, " \t\r\n");
    while (words.next()) |word| {
        if (out.items.len != 0) try out.append(allocator, ' ');
        try out.appendSlice(allocator, word);
    }
    return out.items;
}

/// Whether `line` checks as the next line of the proof. A line that checks
/// stays in the walk (`LineWalk.rewind`).
fn checksAsLine(site: *Site, line: ProofScript.ProofLine) !bool {
    const compiler = site.compiler;
    // A marker is admitted in the lines of the proof, not in a tactic's.
    const admits = compiler.allow_search_placeholders;
    compiler.allow_search_placeholders = false;
    defer compiler.allow_search_placeholders = admits;
    // Its calls run: they are the tactic's own.
    const runs = compiler.run_tactics;
    compiler.run_tactics = true;
    defer compiler.run_tactics = runs;
    const next = site.walk.step(line) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => {
            compiler.restoreDiagnostic(null);
            return false;
        },
    };
    return next == .next;
}

/// Whether `items` already offers `replacement`.
fn offers(items: []const SourceSuggestion, replacement: []const u8) bool {
    for (items) |item| {
        if (std.mem.eql(u8, item.replacement, replacement)) return true;
    }
    return false;
}

/// Whether `line` checks, as a line proving `line_goal`, when justified by
/// `application`.
pub fn validateReplacementApplication(
    compiler: *CompilerContext,
    context: *const Context,
    application: RuleApplication,
    line: ProofScript.ProofLine,
    line_goal: Goal,
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,
) !bool {
    // The probe's theorem is a COW clone based directly on the caller's
    // `theorem`, which outlives it.
    var attempt = candidate_mod.probe(
        compiler,
        context,
        application,
        line_goal,
        theorem,
        theorem_vars,
        .{
            .line_label = line.label,
            .assertion_span = line.assertion.span,
            .diagnostic_span = line.span,
        },
    ) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return false,
    };
    defer attempt.deinit();
    CheckedIr.validateLinesCached(
        &attempt.theorem,
        attempt.checked_lines,
    ) catch {
        return false;
    };
    return true;
}

/// Where a fragment lands: the proof line holding the marker, and the path
/// to the marker inside it (empty when it justifies the line).
pub const SuggestionSite = struct {
    compiler: *CompilerContext,
    context: *const Context,
    /// The budget the checks draw on, installed as the compiler's; null
    /// when the host set none.
    checks: ?*types.GlobalBudget,
    stats: *TrimStats,
    line: ProofScript.ProofLine,
    line_goal: Goal,
    path: []const usize,
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,

    /// Where a fragment for `site`'s marker lands.
    fn of(site: *Site, checks: ?*types.GlobalBudget, stats: *TrimStats) SuggestionSite {
        return .{
            .compiler = site.compiler,
            .context = site.context,
            .checks = checks,
            .stats = stats,
            .line = site.line,
            .line_goal = site.line_goal,
            .path = site.path,
            .theorem = site.theorem,
            .theorem_vars = site.theorem_vars,
        };
    }

    /// A fragment for the whole line lands as one for a marker that
    /// justifies the line.
    fn forFragment(self: SuggestionSite, fragment: tactic.Fragment) SuggestionSite {
        var where = self;
        if (fragment.whole_line) where.path = &.{};
        return where;
    }

    pub fn checksExhausted(self: SuggestionSite) bool {
        return if (self.checks) |checks| checks.exhausted else false;
    }

    /// Whether the line checks with `app` in the marker's place.
    pub fn validates(
        self: SuggestionSite,
        allocator: std.mem.Allocator,
        app: RuleApplication,
    ) !bool {
        return self.validatesRef(allocator, .{ .application = app });
    }

    /// Whether the line checks with `by` in the marker's place. Only an
    /// application can justify a line.
    pub fn validatesRef(
        self: SuggestionSite,
        allocator: std.mem.Allocator,
        by: Ref,
    ) !bool {
        const line_app = if (self.path.len != 0)
            try applicationWithReplacedRef(allocator, self.line.application, self.path, by)
        else switch (by) {
            .application => |app| app,
            .hyp, .line => return false,
        };
        return validateReplacementApplication(
            self.compiler,
            self.context,
            line_app,
            self.line,
            self.line_goal,
            self.theorem,
            self.theorem_vars,
        );
    }

    /// Check the line with the `drop`ped `bindings` of `app` withheld
    /// behind a `BindingOracle`, and keep (clear in `drop`) those the
    /// checker takes from it, setting `coarse` for those it took
    /// over-approximately. A failed check that forced a binding reruns with
    /// it supplied. Null when the check fails; otherwise whether it took
    /// any. A check that takes none has checked exactly the suggestion
    /// `drop` leaves.
    pub fn neededBindings(
        self: SuggestionSite,
        allocator: std.mem.Allocator,
        app: RuleApplication,
        bindings: []const *const ProofScript.ArgBinding,
        drop: []bool,
        coarse: []bool,
    ) !?bool {
        var oracle = BindingOracle{ .allocator = allocator };
        defer oracle.deinit();
        var next: usize = 0;
        const withheld = try trim_mod.withBindingsDroppedFrom(allocator, app, drop, &next, &oracle);
        const saved = self.compiler.binding_oracle;
        self.compiler.binding_oracle = &oracle;
        defer self.compiler.binding_oracle = saved;
        while (true) {
            const forced = oracle.forced.count();
            if (try self.validates(allocator, withheld)) break;
            // Each rerun forces at least one more binding, so this ends.
            if (oracle.forced.count() == forced) return null;
            oracle.used.clearRetainingCapacity();
        }
        var took = false;
        for (bindings, drop, coarse) |binding, *slot, *spare| {
            if (!slot.* or !oracle.used.contains(binding)) continue;
            slot.* = false;
            spare.* = oracle.forced.contains(binding);
            took = true;
        }
        return took;
    }

    /// Drop each `coarse` binding `drop` keeps whose line still checks
    /// without it.
    pub fn dropCoarse(
        self: SuggestionSite,
        allocator: std.mem.Allocator,
        app: RuleApplication,
        drop: []bool,
        coarse: []const bool,
    ) !void {
        for (coarse, drop) |spare, *slot| {
            if (!spare or slot.*) continue;
            slot.* = true;
            const trial = try trim_mod.withBindingsDropped(allocator, app, drop);
            if (!try self.validates(allocator, trial)) slot.* = false;
        }
    }
};

/// `application` with the ref at `path` replaced.
pub fn applicationWithReplacedRef(
    allocator: std.mem.Allocator,
    application: RuleApplication,
    path: []const usize,
    replacement: Ref,
) !RuleApplication {
    if (path.len == 0) return error.EmptyReplacementPath;
    if (path[0] >= application.refs.len) return error.BadReplacementPath;
    var copy = application;
    const refs = try allocator.dupe(Ref, application.refs);
    copy.refs = refs;
    if (path.len == 1) {
        refs[path[0]] = replacement;
        return copy;
    }
    const child = switch (refs[path[0]]) {
        .application => |app| app,
        .hyp, .line => return error.BadReplacementPath,
    };
    refs[path[0]] = .{ .application = try applicationWithReplacedRef(
        allocator,
        child,
        path[1..],
        replacement,
    ) };
    return copy;
}

/// `app` as it is written after `by`.
fn renderApplication(
    allocator: std.mem.Allocator,
    buf: *std.ArrayListUnmanaged(u8),
    app: RuleApplication,
) std.mem.Allocator.Error!void {
    try buf.appendSlice(allocator, app.rule_name);
    if (app.arg_bindings.len != 0) {
        try buf.appendSlice(allocator, " (");
        for (app.arg_bindings, 0..) |binding, idx| {
            if (idx != 0) try buf.appendSlice(allocator, ", ");
            try buf.print(
                allocator,
                "{s} := $ {s} $",
                .{ binding.name, binding.formula.text },
            );
        }
        try buf.append(allocator, ')');
    }
    if (app.refs.len != 0) {
        try buf.appendSlice(allocator, " [");
        for (app.refs, 0..) |ref, idx| {
            if (idx != 0) try buf.appendSlice(allocator, ", ");
            try renderRef(allocator, buf, ref);
        }
        try buf.append(allocator, ']');
    }
}

/// `ref` as it is written in a ref list.
fn renderRef(
    allocator: std.mem.Allocator,
    buf: *std.ArrayListUnmanaged(u8),
    ref: Ref,
) std.mem.Allocator.Error!void {
    switch (ref) {
        .hyp => |hyp| if (hyp.name) |name|
            try buf.print(allocator, "#{s}", .{name})
        else
            try buf.print(allocator, "#{}", .{hyp.index}),
        .line => |line| try buf.appendSlice(allocator, line.label),
        .application => |app| {
            try renderApplication(allocator, buf, app);
            // An inline application with no refs must keep an explicit `[]`,
            // or its bare rule name parses again as a line label. An
            // application after `by` needs none.
            if (app.refs.len == 0) try buf.appendSlice(allocator, " []");
        },
    }
}
