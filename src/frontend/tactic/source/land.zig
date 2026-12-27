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
//! bindings of a new line are left as the tactic gave them. When the
//! marker's line has holes, the whole proof is checked with the edit made
//! (`proof_fit.zig`).

const std = @import("std");
const timer = @import("../timer.zig");
const types = @import("../types.zig");
const tactic = @import("../api.zig");
const candidate_mod = @import("../candidate.zig");
const report_mod = @import("./report.zig");
const trim_mod = @import("./trim.zig");
const proof_fit = @import("./proof_fit.zig");
const applicationAtPath = @import("./placeholders.zig").applicationAtPath;
const ProofScript = @import("../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const Ref = ProofScript.Ref;
const Span = ProofScript.Span;
const CheckedIr = @import("../../checked_ir.zig");
const Diag = @import("../../diag.zig");
const text_util = @import("../../text_util.zig");
const ViewTrace = @import("../../view_trace.zig");
const MM0Parser = @import("../../parse_recovery.zig").MM0Parser;
const Check = @import("../../compiler/check.zig");
const TheoremContext = @import("../../expr.zig").TheoremContext;
const CompilerContext = @import("../../compiler/context.zig").CompilerContext;
const BindingOracle = @import("../../compiler/context.zig").BindingOracle;
const Site = @import("../source.zig").Site;
const SearchBudget = @import("../source.zig").SearchBudget;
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
    var checks: SearchBudget = undefined;
    checks.init(site.compiler, site.options.work_budget);
    defer checks.deinit();

    var stats: TrimStats = .{};
    const landing: SuggestionSite = .of(site, checks.get(), &stats);
    const max_results = site.maxResults();
    var items: std.ArrayListUnmanaged(SourceSuggestion) = .empty;
    for (outcome.fragments) |fragment| {
        if (items.items.len >= max_results) break;
        const own = if (try slotPart(site, fragment)) |part| try offer(site, landing, part) else null;
        const item = own orelse try offer(site, landing, fragment) orelse continue;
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
    result.cost.untrimmed = stats.untrimmed;
    result.cost.trim_ns = stats.ns;
    if (result.items.len != 0) {
        result.status = .found;
        return result;
    }
    result.status = outcome.miss;
    result.end = outcome.end;
    result.status_detail = outcome.broken orelse outcome.detail orelse
        try refusal(site, outcome);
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
    var checks: SearchBudget = undefined;
    checks.init(site.compiler, site.options.work_budget);
    defer checks.deinit();
    var stats: TrimStats = .{};
    const landing: SuggestionSite = .of(site, checks.get(), &stats);
    var fitting = Fitting.init(site);

    for (outcome.fragments) |fragment| {
        const mark = site.walk.mark();
        defer site.walk.rewind(mark);
        var stood: std.ArrayListUnmanaged(ProofScript.ProofLine) = .empty;
        if (!try stand(site, fragment.lines, &stood)) continue;
        if (!try landing.forFragment(fragment).validatesRef(site.work, fragment.by)) continue;
        if (fitting) |*fit| if (!try fit.admits(fragment.by, fragment.whole_line)) continue;
        return .{ .lines = stood.items, .by = fragment.by, .whole_line = fragment.whole_line };
    }
    return null;
}

/// Check `lines`, a fragment's, as the next lines of the proof, and add
/// each that checks to `stood`. They stand in the walk until it is
/// rewound.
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

/// Why the proof a script's tactic found does not check, for its author.
fn refusal(site: *Site, outcome: tactic.Outcome) !?[]const u8 {
    if (outcome.fragments.len == 0) return null;
    const run = site.context.provider_states.registry.find(site.marker.rule_name) orelse return null;
    if (!run.scripted) return null;
    const fragment = outcome.fragments[0];
    const mark = site.walk.mark();
    defer site.walk.rewind(mark);
    const why = for (try written(site, fragment.lines) orelse return null) |line| {
        if (try whyRefused(site, line, .line)) |why| break why;
    } else try whyRefused(site, try replacedLine(site, fragment) orelse return null, .justification) orelse
        // Refused for something else around it: another marker, say.
        return null;
    return try std.mem.concat(site.work, u8, &.{ Diag.refusedProofHeading(), why });
}

/// Check `new`, stated as `statement`, as the next line of the proof, for a
/// tactic that wants to know before it goes on. If it holds, it stands in
/// the walk until that is rewound, and is added to `ran` as it is once its
/// tactic calls have run, after the lines their proofs need. Otherwise the
/// checker's reason; the walk is as it was.
pub fn check(
    site: *Site,
    new: tactic.NewLine,
    statement: []const u8,
    ran: *std.ArrayListUnmanaged(tactic.NewLine),
) !?[]const u8 {
    const mark = site.walk.mark();
    const count = ran.items.len;
    const outer = site.walk.ran;
    site.walk.ran = ran;
    defer site.walk.ran = outer;
    const why = try whyRefused(site, lineOf(new, statement), .line) orelse return null;
    site.walk.rewind(mark);
    ran.shrinkRetainingCapacity(count);
    return why;
}

/// Null when `line` checks as the next line of the proof, where it then
/// stands. Otherwise the checker's error, with a note that shows the line,
/// or what justifies it when the user knows the line.
fn whyRefused(site: *Site, line: ProofScript.ProofLine, shown: enum { line, justification }) !?[]const u8 {
    const work = site.work;
    // The search has used up the sink's own room, and wants none here.
    const passing = &site.compiler.diagnostics.passing;
    const passed = passing.*;
    passing.* = work;
    defer passing.* = passed;
    if (try stepsAsLine(site, line)) return null;
    var diag = site.compiler.getDiagnostic().?;
    site.compiler.restoreDiagnostic(null);
    // That is no fault of the proof, and what comes of it would depend on
    // the machine: whoever asks is to stop too.
    if (diag.err == error.CheckStackExhausted) return error.CheckStackExhausted;
    diag.theorem_name = null;
    Diag.addNote(&diag, switch (shown) {
        .line => .{ .found_line = .{ .text = try lineText(work, line) } },
        .justification => .{ .found_justification = .{ .text = try applicationText(work, line.application) } },
    }, .proof, null);
    var out: std.Io.Writer.Allocating = .init(work);
    Diag.renderRefusedLine(&out.writer, diag) catch return error.OutOfMemory;
    return out.written();
}

/// The marker's line with `fragment` in its place. Null when a citation is
/// to justify it.
fn replacedLine(site: *const Site, fragment: tactic.Fragment) !?ProofScript.ProofLine {
    var line = site.line;
    line.application = if (site.path.len != 0 and !fragment.whole_line)
        try applicationWithReplacedRef(site.work, line.application, site.path, fragment.by)
    else switch (fragment.by) {
        .application => |app| app,
        .hyp, .line => return null,
    };
    return line;
}

/// The most of a line of a tactic's proof that a message shows.
const max_shown = 1000;

/// `line` as text, for a message.
pub fn lineText(allocator: std.mem.Allocator, line: ProofScript.ProofLine) ![]const u8 {
    return try std.fmt.allocPrint(allocator, "{s}: $ {s} $ by {s}", .{
        line.label,
        try text_util.shortened(allocator, line.assertion.text, max_shown),
        try applicationText(allocator, line.application),
    });
}

/// `application` as text, for a message.
pub fn applicationText(allocator: std.mem.Allocator, application: RuleApplication) ![]const u8 {
    var text: std.ArrayListUnmanaged(u8) = .empty;
    try renderApplication(allocator, &text, application);
    return try text_util.shortened(allocator, text.items, max_shown);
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
        .fail,
    ) orelse return null);
    return out;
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

/// What `fragment`, a proof for the marker's whole line, puts in the marker's
/// place: offered alone when it checks there, as it leaves the rest of the
/// line as the user wrote it. Null when it is no proof for the whole line,
/// or the line has another marker, which it fills too.
fn slotPart(site: *const Site, fragment: tactic.Fragment) !?tactic.Fragment {
    if (!fragment.whole_line or site.path.len == 0) return null;
    const last = site.path.len - 1;
    const parent = applicationAtPath(fragment.by.application, site.path[0..last]) orelse return null;
    if (site.path[last] >= parent.refs.len) return null;
    var part = fragment;
    part.by = parent.refs[site.path[last]];
    part.whole_line = false;
    const line = (try replacedLine(site, part)).?;
    return if (ProofScript.applicationHasSearchPlaceholder(line.application)) null else part;
}

/// The edit for `fragment`, or null when it does not check.
fn offer(site: *Site, landing: SuggestionSite, fragment: tactic.Fragment) !?SourceSuggestion {
    const work = site.work;
    var text: std.ArrayListUnmanaged(u8) = .empty;

    // The new lines stand, as lines of the proof, only while `by` is
    // checked against them.
    const mark = site.walk.mark();
    defer site.walk.rewind(mark);
    var stood: std.ArrayListUnmanaged(ProofScript.ProofLine) = .empty;
    if (!try stand(site, fragment.lines, &stood)) return null;
    const indent = site.proof_src[site.line.span.start..site.line.label_span.start];
    for (stood.items) |line| {
        try text.print(work, "{s}{s}: $ {s} $ by ", .{ indent, line.label, line.assertion.text });
        try renderApplication(work, &text, line.application);
        try text.append(work, '\n');
    }

    const where = landing.forFragment(fragment);
    const trimmed: Ref = if (try callingLine(site, fragment)) |line| by: {
        // Its calls run, as they will where the edit puts them. Its bindings
        // stay as they are: to find those it can do without, they would run
        // for each.
        if (!try checksAsLine(site, line)) return null;
        break :by fragment.by;
    } else by: {
        if (!try where.validatesRef(work, fragment.by)) return null;
        break :by switch (fragment.by) {
            .application => |app| .{ .application = try trim_mod.withNeededBindings(work, where, app) },
            .hyp, .line => fragment.by,
        };
    };
    const short = try edit(site, fragment, text.items, trimmed);
    // A line with holes was searched alone; another that shares one, by
    // name or by citing this line, may need it otherwise.
    const fit = restOf(site) orelse return short;
    if (try fit.keeps(short.replace_span, short.replacement)) return short;
    // Trimming, too, asks only the line, which can do without a binding
    // that says what one of its holes is.
    const full = try edit(site, fragment, text.items, fragment.by);
    if (std.mem.eql(u8, full.replacement, short.replacement)) return null;
    return if (try fit.keeps(full.replace_span, full.replacement)) full else null;
}

/// The edit that puts `by` in the marker's place, or its line's whole
/// application (`Fragment.whole_line`), and `lines`, the text of the
/// fragment's lines, in front of the marker's.
fn edit(site: *Site, fragment: tactic.Fragment, lines: []const u8, by: Ref) !SourceSuggestion {
    const work = site.work;
    var replacement: std.ArrayListUnmanaged(u8) = .empty;
    if (site.path.len == 0 or fragment.whole_line) {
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
    var text: std.ArrayListUnmanaged(u8) = .empty;
    try text.appendSlice(work, lines);
    try text.appendSlice(work, site.proof_src[site.line.span.start..replaced.start]);
    try text.appendSlice(work, replacement.items);
    try text.appendSlice(work, site.proof_src[replaced.end..site.line.span.end]);
    return .{
        .title = title,
        .replacement = text.items,
        .replace_span = site.line.span,
    };
}

/// The marker's line with `fragment` in its place, when that calls tactics
/// and the line has no other marker, whose goal could depend on them.
fn callingLine(site: *const Site, fragment: tactic.Fragment) !?ProofScript.ProofLine {
    if (fragment.by != .application) return null;
    if (!ProofScript.applicationHasTacticCall(fragment.by.application)) return null;
    const line = (try replacedLine(site, fragment)).?;
    return if (ProofScript.applicationHasSearchPlaceholder(line.application)) null else line;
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

    /// Forget the lines admitted since `at`.
    pub fn rewind(self: *Trial, at: Mark) void {
        self.site.walk.rewind(at);
    }
};

/// For a tactic whose search can go on past a proof it finds: whether the
/// marker's proof still checks with that proof in place. A line with holes
/// shares them with the lines that cite it or name the same unknowns, which
/// the line's own check does not see.
pub const Fitting = struct {
    site: *Site,
    fit: *proof_fit.Fit,

    /// Null when the check of the marker's line decides alone (`restOf`).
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

/// The check of the whole proof of `site`'s marker (`Site.rest`), made when
/// first asked for. Null when the check of the marker's line decides alone,
/// as the line is written without holes. That check fills each hole by
/// itself, so it sees no name that takes two values, be it on one line, and
/// holds no binding to the shape it is written in. Nor is a hole's value
/// from the pre-pass (`LineWalk.solveUnknowns`) sure: with the rule found in
/// the marker's place, that has one more equation to go by.
fn restOf(site: *Site) ?*proof_fit.Fit {
    const parser = site.context.parser;
    if (!writesHole(parser, site.line.assertion.text) and !bindsHole(parser, site.line.application)) return null;
    if (site.rest == null) site.rest = .{
        .allocator = site.work,
        .point = site.point,
        .mm0_src = site.mm0_src,
        .proof_src = site.proof_src,
        .block = site.block,
    };
    return &site.rest.?;
}

/// Whether `math` is written with a hole.
fn writesHole(parser: *const MM0Parser, math: []const u8) bool {
    var tokens: text_util.MathTokenCursor = .{
        .src = math,
        .left_delims = parser.core.left_delims,
        .right_delims = parser.core.right_delims,
    };
    return while (tokens.next()) |token| {
        if (parser.isRegisteredHoleToken(token.text)) break true;
    } else false;
}

/// Whether a binding in `application` is written with a hole.
fn bindsHole(parser: *const MM0Parser, application: RuleApplication) bool {
    for (application.arg_bindings) |binding| if (writesHole(parser, binding.formula.text)) return true;
    return for (application.refs) |ref| switch (ref) {
        .application => |child| if (bindsHole(parser, child)) break true,
        .hyp, .line => {},
    } else false;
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
    if (try stepsAsLine(site, line)) return true;
    site.compiler.restoreDiagnostic(null);
    return false;
}

/// `checksAsLine`, which leaves the diagnostic of a line that does not
/// check.
fn stepsAsLine(site: *Site, line: ProofScript.ProofLine) !bool {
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
        else => return false,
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
/// `application`. An error when that nests too deep for the checker.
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
        error.OutOfMemory, error.CheckStackExhausted => return err,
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
        ) catch |err| switch (err) {
            error.CheckStackExhausted => false,
            else => err,
        };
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
    var separator: []const u8 = " (";
    for (app.arg_bindings) |binding| {
        try buf.print(
            allocator,
            "{s}{s} := $ {s} $",
            .{ separator, binding.name, binding.formula.text },
        );
        separator = ", ";
    }
    for (app.search_params) |param| {
        try buf.print(allocator, "{s}{s}: {d}", .{ separator, param.name, param.value });
        separator = ", ";
    }
    if (app.arg_bindings.len + app.search_params.len != 0) try buf.append(allocator, ')');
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
