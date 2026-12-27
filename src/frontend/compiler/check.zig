//! Theorem-block checking facade. The driver (`checkTheoremBlock`) lives
//! here; the application core, binding inference, hint flow, and their
//! supporting types live in the `check/` submodules and are re-exported
//! where they form the public checking API.

const std = @import("std");
const ExprId = @import("../expr.zig").ExprId;
const PlaceholderId = @import("../expr.zig").PlaceholderId;
const TheoremContext = @import("../expr.zig").TheoremContext;
const GlobalEnv = @import("../env.zig").GlobalEnv;
const RewriteRegistry = @import("../rewrite_registry.zig").RewriteRegistry;
const AssertionStmt = @import("../parse_recovery.zig").AssertionStmt;
const MM0Parser = @import("../parse_recovery.zig").MM0Parser;
const ExprModule = @import("../parsed_expr.zig");
const Expr = ExprModule.Expr;
const ProofScript = @import("../proof_script.zig");
const ProofLine = ProofScript.ProofLine;
const Span = ProofScript.Span;
const TheoremBlock = @import("../proof_script.zig").TheoremBlock;
const CompilerDiag = @import("../diag.zig");
const CompilerContext = @import("./context.zig").CompilerContext;
const KeepChecking = @import("./context.zig").KeepChecking;
const HoleInferenceSink = @import("./context.zig").HoleInferenceSink;
const ViewTrace = @import("../view_trace.zig");
const DebugTrace = @import("../debug.zig");
const CheckedIr = @import("../checked_ir.zig");
const CheckedLine = CheckedIr.CheckedLine;
const CheckedLines = CheckedIr.CheckedLines;
const Inference = @import("./inference.zig");
const Indexes = @import("../tactic/indexes.zig").Indexes;
const CheckMemo = @import("./check_memo.zig").CheckMemo;
const KeptCalls = @import("./kept_calls.zig").KeptCalls;
const KeyHasher = @import("./kept_calls.zig").KeyHasher;
const Matching = @import("./check/matching.zig");
const DiagNotes = @import("./check/diag_notes.zig");
const TheoryState = @import("./theory_state.zig").TheoryState;
const CompilerVars = @import("./vars.zig");
const SortVarRegistry = CompilerVars.SortVarRegistry;
const Holes = @import("./holes.zig");
const SurfaceExpr = @import("../surface_expr.zig");
const addBoundaryAttemptNotes = DiagNotes.addBoundaryAttemptNotes;

pub const NameExprMap = @import("./check/types.zig").NameExprMap;
pub const LabelIndexMap = @import("./check/types.zig").LabelIndexMap;
pub const UnresolvedHypothesis = @import("./check/types.zig").UnresolvedHypothesis;
pub const ConclusionProbe = @import("./check/types.zig").ConclusionProbe;
pub const RefExpectationProbe = @import("./check/types.zig").RefExpectationProbe;
pub const LineAssertion = @import("./check/types.zig").LineAssertion;
pub const HoleyLine = Holes.HoleyLine;
pub const ApplicationDiagnosticContext = @import("./check/types.zig").ApplicationDiagnosticContext;
pub const ApplicationLine = @import("./check/types.zig").ApplicationLine;
pub const RuleApplyContext = @import("./check/types.zig").RuleApplyContext;
pub const applyRuleApplication = @import("./check/apply.zig").applyRuleApplication;
pub const probeRuleConclusion = @import("./check/apply.zig").probeRuleConclusion;
pub const Unknowns = @import("./check/unknowns.zig").Unknowns;
pub const probeExpectedRefsForApplication = @import("./check/apply.zig").probeExpectedRefsForApplication;
pub const buildTheoremVarMap = @import("./check/types.zig").buildTheoremVarMap;
pub const cloneNameExprMap = @import("./check/types.zig").cloneNameExprMap;

const ensureConcreteCheckedIrRange = @import("./check/checked_range.zig").ensureConcreteCheckedIrRange;
const findSearchPlaceholder = @import("./check/suggest.zig").findSearchPlaceholder;
const OpenGoals = @import("./check/open_goals.zig");
const AcuiBag = @import("../acui_bag.zig");
const TacticCall = @import("../tactic/call.zig");
const NewLine = @import("../tactic/api.zig").NewLine;
const Land = @import("../tactic/source/land.zig");
const NamedUnknowns = @import("./check/unknowns.zig");
const UnknownsSolve = @import("./check/unknowns_solve.zig");
const UnknownNames = @import("./check/unknown_names.zig");
const Apply = @import("./check/apply.zig");
const Idents = @import("../idents.zig");
const RuleDecl = @import("../env.zig").RuleDecl;

pub fn checkTheoremBlock(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    theory: *TheoryState,
    assertion: AssertionStmt,
    block: TheoremBlock,
    theorem: *TheoremContext,
    theorem_concl: ExprId,
) ![]const CheckedLine {
    var walk = try LineWalk.init(self, allocator, theory, assertion, block, theorem);
    defer walk.deinit();
    try walk.solveUnknowns(theorem_concl);
    errdefer walk.reportHeldGoals(false) catch {};

    const stopped = for (block.lines) |line| {
        if (try walk.step(line) == .stop) break true;
    } else false;
    try walk.hoverUnknowns();
    try walk.writeFixedUnknowns();
    try walk.recordUnknownValues();
    try walk.reportHeldGoals(true);
    // The block ends on an unfinished line: there is no final statement to
    // reconcile with the conclusion yet.
    if (!stopped and !walk.ends_unfinished) {
        walk.reconcileFinalLine(block, theorem_concl) catch |err| {
            if (err != error.OutOfMemory) walk.reportHeldFailure();
            return err;
        };
    }
    try walk.raiseHeldFailure();
    return try walk.checked.own.toOwnedSlice(allocator);
}

/// The line half of `checkTheoremBlock`: `step` admits or checks one line
/// and adds it to the label environment. The search replays the lines
/// before its target through the same walk, so it plans against the context
/// the checker builds. The walk owns its state; `checked` may be moved out
/// with `toOwnedSlice` before `deinit`.
pub const LineWalk = struct {
    compiler: *CompilerContext,
    allocator: std.mem.Allocator,
    theory: *TheoryState,
    assertion: AssertionStmt,
    block: TheoremBlock,
    theorem: *TheoremContext,
    theorem_vars: NameExprMap,
    labels: LabelIndexMap,
    checked: CheckedLines = .empty,
    /// What tactics keep of the proof's facts between their calls, by the
    /// place of the fact (`fact`).
    fact_indexes: Indexes,
    rule_unify_cache: Inference.RuleUnifyCache,
    diag_scratch: CompilerDiag.Scratch,
    /// Analysis only: lines with no statement to admit. A placeholder line
    /// whose assertion has holes is unfinished, and so is a holey line that
    /// cites one.
    unfinished: std.ArrayListUnmanaged([]const u8) = .empty,
    /// Analysis only: what the current line's check learned about its open
    /// goals, reported once the line is done (`reportOpenGoals`).
    open_goals: OpenGoals.Records = .empty,
    /// The open-goal reports of the lines walked so far, held to the end
    /// of the block when it may name unknowns: a later line can still fix
    /// a name a goal shows (`reportHeldGoals`).
    held_goals: std.ArrayListUnmanaged(HeldGoals) = .empty,
    hold_goals: bool = false,
    /// Named unknowns the lines checked so far have bound.
    unknowns: NamedUnknowns.Unknowns = .{},
    /// The hole sink's length when the block began (`hoverUnknowns`).
    hover_from: usize = 0,
    /// The last line with a statement, which the final reconciliation
    /// relates to the conclusion.
    last: ?LastLine = null,
    /// The last line walked was unfinished.
    ends_unfinished: bool = false,
    /// How many lines the proofs of the line's tactic calls have had, by
    /// which each has a label of its own (`tactic/call.zig`).
    found_lines: usize = 0,
    /// How many tactic calls it has come to (`FoundCalls`).
    calls: usize = 0,
    /// While a tactic has a line checked, where the line goes if it holds,
    /// after those its calls' proofs need (`tactic/source/land.zig`): what
    /// is left when each call has its proof in its place.
    ran: ?*std.ArrayListUnmanaged(NewLine) = null,
    /// The walk a tactic call cut this one from.
    fork_of: ?*LineWalk = null,
    /// See `blockLabels`.
    block_labels: ?std.StringHashMapUnmanaged(void) = null,
    /// How many facts `facts_hash` is of (`failureKey`).
    hashed_facts: usize = 0,
    facts_hash: KeyHasher = .{},
    /// With `CompilerContext.keep_checking`: the latest failed line's
    /// diagnostic. It is held back so the theorem's own failure carries it;
    /// an earlier one is reported when a later line fails.
    failure: ?CompilerDiag.Diagnostic = null,

    const HeldGoals = struct {
        line: ProofLine,
        records: []const OpenGoals.Record,
    };

    pub const LastLine = struct {
        expr: ExprId,
        idx: usize,
        label: []const u8,
        span: Span,
    };

    pub const Next = enum {
        next,
        /// An incomplete line the analysis tolerates: the walk ends here and
        /// the lines checked so far stand, as if the block ended.
        stop,
    };

    pub fn init(
        compiler: *CompilerContext,
        allocator: std.mem.Allocator,
        theory: *TheoryState,
        assertion: AssertionStmt,
        block: TheoremBlock,
        theorem: *TheoremContext,
    ) !LineWalk {
        return .{
            .compiler = compiler,
            .allocator = allocator,
            .theory = theory,
            .assertion = assertion,
            .block = block,
            .theorem = theorem,
            .theorem_vars = try buildTheoremVarMap(allocator, assertion),
            .labels = LabelIndexMap.init(allocator),
            .fact_indexes = .{ .allocator = allocator },
            .rule_unify_cache = Inference.RuleUnifyCache.init(allocator),
            .diag_scratch = CompilerDiag.Scratch.init(allocator),
        };
    }

    pub fn deinit(self: *LineWalk) void {
        CheckedIr.deinitLines(self.allocator, self.checked.own.items);
        self.checked.deinit(self.allocator);
        self.unfinished.deinit(self.allocator);
        self.open_goals.deinit(self.allocator);
        for (self.held_goals.items) |held| self.allocator.free(held.records);
        self.held_goals.deinit(self.allocator);
        self.unknowns.deinit(self.allocator);
        self.diag_scratch.deinit();
        self.rule_unify_cache.deinit();
        self.fact_indexes.deinit();
        if (self.block_labels) |*labels| labels.deinit(self.allocator);
        self.labels.deinit();
        self.theorem_vars.deinit();
        self.* = undefined;
    }

    /// The labels of the block's lines, collected once for all its calls.
    pub fn blockLabels(self: *LineWalk) !std.StringHashMapUnmanaged(void) {
        if (self.fork_of) |walk| return walk.blockLabels();
        if (self.block_labels == null) {
            const fresh = try ProofScript.FreshLabels.init(self.allocator, "", self.block.lines);
            self.block_labels = fresh.used;
        }
        return self.block_labels.?;
    }

    /// Where the walk stands (`rewind`).
    pub const Mark = struct { checked: usize, labels: usize, last: ?LastLine };

    pub fn mark(self: *const LineWalk) Mark {
        return .{ .checked = self.checked.len(), .labels = self.labels.count(), .last = self.last };
    }

    /// Forget the lines stepped since `at`: for lines checked on trial,
    /// which are not the proof's.
    pub fn rewind(self: *LineWalk, at: Mark) void {
        self.forgetLabels(at.labels);
        CheckedIr.deinitLines(self.allocator, self.checked.since(at.checked));
        self.checked.shrink(at.checked);
        self.last = at.last;
    }

    /// Let no line cite those from the `count`th on.
    fn forgetLabels(self: *LineWalk, count: usize) void {
        self.labels.shrink(count);
        self.fact_indexes.shrink(self.factCount());
    }

    /// What a line can cite now: the hypotheses, then the lines before it.
    pub fn factCount(self: *const LineWalk) usize {
        return self.theorem.theorem_hyps.items.len + self.labels.count();
    }

    pub const Fact = struct { statement: ExprId, ref: ProofScript.Ref };

    pub fn fact(self: *const LineWalk, place: usize) Fact {
        const none: Span = .{ .start = 0, .end = 0 };
        const hyps = self.theorem.theorem_hyps.items;
        if (place < hyps.len) return .{
            .statement = hyps[place],
            .ref = .{ .hyp = .{ .index = place + 1, .span = none } },
        };
        const line = self.labels.at(place - hyps.len);
        return .{
            .statement = self.checked.at(line.line).expr,
            .ref = .{ .line = .{ .label = line.label, .span = none } },
        };
    }

    /// Check `line`. With `CompilerContext.keep_checking`, a line that fails
    /// is reported and its statement taken as written, so the walk goes on,
    /// unless it does not go past this failure (`KeepChecking.goesPast`).
    pub fn step(self: *LineWalk, line: ProofLine) !Next {
        const checked_mark = self.checked.len();
        self.open_goals.clearRetainingCapacity();
        const next = self.checkLine(line, null) catch |err| {
            if (err == error.OutOfMemory) return err;
            // A step still to be proved (an open goal whose goal is not yet
            // known) stops the line's check without failing it: the line
            // stands as written.
            if (err == error.UnfinishedLine) {
                try self.admitUnfinishedLine(line, checked_mark);
                return .next;
            }
            // A failure the checks left undiagnosed still belongs to this
            // line, not to the theorem as a whole.
            if (self.compiler.getDiagnostic() == null) {
                self.compiler.setProof(.{
                    .kind = .generic,
                    .err = CompilerDiag.narrowDiagnosticError(err),
                    .theorem_name = self.assertion.name,
                    .line_label = line.label,
                    .rule_name = line.application.rule_name,
                    .span = line.ruleApplicationSpan(),
                });
            }
            if (self.compiler.keep_checking) |keep| {
                if (!keep.goesPast(self.compiler.getDiagnostic().?)) return err;
            }
            try self.noteUndeterminedNames(line);
            try self.reportOpenGoals(line);
            const keep = self.compiler.keep_checking orelse return err;
            try self.admitFailedLine(keep, line, checked_mark);
            return .next;
        };
        try self.reportOpenGoals(line);
        return next;
    }

    /// When `line` failed while it still holds names the proof does not
    /// determine yet, say so on its diagnostic: the line may only be waiting
    /// for their values, or, when the pre-pass found the lines clash, the
    /// proof gives them values that disagree. The line by which they clash
    /// says so too. The error stands; nothing is checked again.
    fn noteUndeterminedNames(self: *LineWalk, line: ProofLine) !void {
        if (!self.hold_goals) return;
        var diag = self.compiler.getDiagnostic() orelse return;
        if (!dependsOnValues(diag)) return;
        var names: std.ArrayListUnmanaged([]const u8) = .empty;
        defer names.deinit(self.allocator);
        if (Holes.parseAssertion(
            &self.theory.parser,
            self.theorem,
            &self.theorem_vars,
            &self.theory.sort_vars,
            line.assertion.text,
        )) |parsed| switch (parsed) {
            .holey => |surface| {
                try self.collectUndetermined(surface, &names);
                // The line by which the lines clash is checked with what the
                // lines before it force, so its names have values; it is
                // where they disagree, so it names them all.
                if (names.items.len == 0) if (self.unknowns.clash) |clash| {
                    if (std.mem.eql(u8, clash.line, line.label)) try appendHoleNames(self.allocator, surface, &names);
                };
            },
            .concrete => {},
        } else |err| switch (err) {
            error.OutOfMemory => return err,
            else => {},
        }
        try self.collectUndeterminedInBindings(line.application, &names);
        if (names.items.len == 0) return;
        const text = try std.mem.join(self.allocator, CompilerDiag.note_name_separator, names.items);
        defer self.allocator.free(text);
        const clash = self.unknowns.clash orelse {
            CompilerDiag.addNote(&diag, .{ .names_not_determined = .{ .names = text } }, .proof, null);
            return self.compiler.setProof(diag);
        };
        // The lines gave the names values that disagree, so no line can
        // wait for them.
        const terms: [2]?[]const u8 = if (clash.terms) |pair| .{
            try self.formatClashTerm(pair[0]),
            try self.formatClashTerm(pair[1]),
        } else .{ null, null };
        if (terms[0] != null and terms[1] != null) {
            CompilerDiag.addNote(&diag, .{ .names_clash_terms = .{
                .names = text,
                .line = clash.line,
                .lhs = terms[0].?,
                .rhs = terms[1].?,
            } }, .proof, null);
        } else {
            CompilerDiag.addNote(&diag, .{ .names_clash = .{ .names = text, .line = clash.line } }, .proof, null);
        }
        self.compiler.setProof(diag);
    }

    /// A term of the pre-pass's clash in source notation, its open parts
    /// holes; null when it does not render. The walk's arena owns it.
    fn formatClashTerm(self: *LineWalk, term: ExprId) !?[]const u8 {
        return OpenGoals.formatGoalNamed(
            self.allocator,
            self.theorem,
            &self.theory.env,
            &self.theory.parser,
            &self.theorem_vars,
            term,
            &self.unknowns.open,
        );
    }

    /// Whether a name's value could change the outcome `diag` reports: a
    /// match or a conversion can, a malformed reference or rule cannot.
    fn dependsOnValues(diag: CompilerDiag.Diagnostic) bool {
        if (diag.phase == .parse) return false;
        return switch (diag.err) {
            error.UnknownRule,
            error.RuleNotYetAvailable,
            error.UnknownLabel,
            error.UnknownHypothesisRef,
            error.AmbiguousHypothesisRef,
            error.RefCountMismatch,
            error.DuplicateLabel,
            error.OpenGoal,
            error.OpenGoalBindings,
            error.UnknownTactic,
            error.TacticArguments,
            error.TacticParameter,
            error.TacticNesting,
            error.CheckStackExhausted,
            error.FallbackCycle,
            => false,
            else => true,
        };
    }

    fn collectUndeterminedInBindings(
        self: *LineWalk,
        app: ProofScript.RuleApplication,
        names: *std.ArrayListUnmanaged([]const u8),
    ) !void {
        for (app.refs) |ref| switch (ref) {
            .application => |child| try self.collectUndeterminedInBindings(child, names),
            else => {},
        };
        if (app.arg_bindings.len == 0) return;
        const rule_id = self.theory.env.rule_names.get(app.rule_name) orelse return;
        const rule = &self.theory.env.rules.items[rule_id];
        for (app.arg_bindings) |binding| {
            const surface = (try self.bindingSurface(rule, binding)) orelse continue;
            try self.collectUndetermined(surface.expr, names);
        }
    }

    /// Add to `names`, once each, the names in `surface` that are still
    /// holes once what is known of them is written in: no value, and no
    /// shape, or an open part of a shape.
    fn collectUndetermined(
        self: *LineWalk,
        surface: *const Expr,
        names: *std.ArrayListUnmanaged([]const u8),
    ) !void {
        const written = try self.unknowns.substitute(
            self.allocator,
            self.theorem,
            &self.theory.parser,
            surface,
            .statement,
        );
        try appendHoleNames(self.allocator, written, names);
    }

    fn appendHoleNames(
        allocator: std.mem.Allocator,
        expr: *const Expr,
        names: *std.ArrayListUnmanaged([]const u8),
    ) !void {
        switch (expr.*) {
            .variable => {},
            .hole => |hole| {
                const name = hole.name orelse return;
                for (names.items) |seen| {
                    if (std.mem.eql(u8, seen, name)) return;
                }
                try names.append(allocator, name);
            },
            .term => |term| for (term.args) |arg| {
                try appendHoleNames(allocator, arg, names);
            },
        }
    }

    /// Report each open goal in `line` once, with what its check learned of
    /// it. A compile refuses the first open goal instead (`checkLine`).
    fn reportOpenGoals(self: *LineWalk, line: ProofLine) !void {
        if (line.incomplete or !OpenGoals.admitted(self.compiler)) return;
        if (self.hold_goals) {
            const records = try self.allocator.dupe(OpenGoals.Record, self.open_goals.items);
            errdefer self.allocator.free(records);
            try self.held_goals.append(self.allocator, .{ .line = line, .records = records });
            return;
        }
        OpenGoals.reportLine(
            self.compiler,
            self.assertion.name,
            line.label,
            line.application,
            self.open_goals.items,
        );
    }

    /// Report the held open goals, in source order. With `rewrite`, a line
    /// `?` whose statement names unknowns shows what the block fixed of
    /// them: values, partial shapes, and the names still open.
    pub fn reportHeldGoals(self: *LineWalk, rewrite: bool) !void {
        defer {
            for (self.held_goals.items) |held| self.allocator.free(held.records);
            self.held_goals.clearRetainingCapacity();
        }
        for (self.held_goals.items) |held| {
            var records = held.records;
            var extended: ?[]OpenGoals.Record = null;
            defer if (extended) |owned| self.allocator.free(owned);
            if (rewrite) if (try self.knownGoal(held.line)) |goal| {
                const owned = try self.allocator.alloc(OpenGoals.Record, records.len + 1);
                @memcpy(owned[0..records.len], records);
                owned[records.len] = .{ .at = held.line.application.rule_span.start, .goal = goal };
                extended = owned;
                records = owned;
            };
            OpenGoals.reportLine(
                self.compiler,
                self.assertion.name,
                held.line.label,
                held.line.application,
                records,
            );
        }
    }

    /// The goal of the line `?` on `line` with what is known of its named
    /// unknowns written in, or null when its statement as written stands.
    fn knownGoal(self: *LineWalk, line: ProofLine) !?[]const u8 {
        const app = line.application;
        if (!ProofScript.isOpenGoalRuleName(app.rule_name) or OpenGoals.hasBindings(app)) return null;
        const parsed = Holes.parseAssertion(
            &self.theory.parser,
            self.theorem,
            &self.theorem_vars,
            &self.theory.sort_vars,
            line.assertion.text,
        ) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return null,
        };
        const surface = switch (parsed) {
            .concrete => return null,
            .holey => |surface| surface,
        };
        if (!NamedUnknowns.hasNamed(surface)) return null;
        var names: std.AutoHashMapUnmanaged(PlaceholderId, []const u8) = .empty;
        defer names.deinit(self.allocator);
        const goal = (try self.unknowns.writeKnown(
            self.allocator,
            self.theorem,
            &self.theory.env,
            &self.theory.registry,
            surface,
            null,
            &names,
        )) orelse return null;
        return try OpenGoals.formatGoalNamed(
            self.allocator,
            self.theorem,
            &self.theory.env,
            &self.theory.parser,
            &self.theorem_vars,
            goal,
            &names,
        );
    }

    /// `read` is what `line` states, when that has been read before.
    fn checkLine(self: *LineWalk, line: ProofLine, read: ?Holes.ParsedAssertion) anyerror!Next {
        const compiler = self.compiler;
        const allocator = self.allocator;
        const assertion = self.assertion;
        // A line the lenient parse could not finish. Only the analyze path
        // parses leniently: report the recorded parse failure and keep the
        // lines checked so far, exactly as if the block ended here, so a
        // half-typed line leaves the theorem usable. The line contributes
        // nothing to the label environment and can never reach emission —
        // the compile path parses strictly and errors out instead.
        if (line.incomplete) {
            compiler.addPrimaryDiagnostic(CompilerDiag.incompleteProofLineDiagnostic(
                assertion.name,
                line,
            ));
            return .stop;
        }

        const calls_tactic = ProofScript.applicationHasTacticCall(line.application);
        const has_placeholder =
            ProofScript.applicationHasSearchPlaceholder(line.application) or
            (calls_tactic and !compiler.run_tactics);
        if (has_placeholder and !compiler.allow_search_placeholders) {
            const placeholder =
                findSearchPlaceholder(line.application) orelse line.application;
            var diag = CompilerDiag.withPhase(.{
                .kind = .unresolved_search_placeholder,
                .err = error.UnknownRule,
                .theorem_name = assertion.name,
                .line_label = line.label,
                .rule_name = placeholder.rule_name,
                .span = placeholder.rule_span,
            }, .theorem_application);
            CompilerDiag.addNote(&diag, .search_placeholder_meaning, .proof, null);
            CompilerDiag.addNote(
                &diag,
                .search_placeholder_unfinished,
                .proof,
                null,
            );
            compiler.setProof(diag);
            return error.UnknownRule;
        }
        // A compile has nothing to emit for an open goal. Analysis admits
        // it below and reports each one.
        if (!OpenGoals.admitted(compiler)) {
            if (ProofScript.isOpenGoalRuleName(line.application.rule_name) and
                OpenGoals.hasBindings(line.application))
            {
                return self.reportOpenGoalBindings(line);
            }
            if (ProofScript.findOpenGoal(line.application)) |marker| {
                compiler.setProof(OpenGoals.diagnostic(
                    assertion.name,
                    line.label,
                    marker,
                    null,
                ));
                return error.OpenGoal;
            }
        }

        if (self.labels.contains(line.label) or
            ProofScript.containsLabel(self.unfinished.items, line.label))
        {
            compiler.setProof(CompilerDiag.withPhase(.{
                .kind = .duplicate_label,
                .err = error.DuplicateLabel,
                .theorem_name = assertion.name,
                .line_label = line.label,
                .name = line.label,
                .span = line.label_span,
            }, .theorem_application));
            return error.DuplicateLabel;
        }

        const written_assertion = read orelse self.unknowns.statements.get(@intFromPtr(line.assertion.text.ptr)) orelse try parseProofLineAssertion(
            compiler,
            &self.theory.parser,
            self.theorem,
            &self.theorem_vars,
            &self.theory.sort_vars,
            assertion,
            line,
        );
        // A shape written in hides its name: the names are read back off
        // the line as the user wrote it.
        const read_surface: ?*const Expr = switch (written_assertion) {
            .holey => |surface| if (self.unknowns.writesShape(surface)) surface else null,
            .concrete => null,
        };
        const parsed_assertion = try self.writeBoundUnknowns(written_assertion);
        var line_assertion = try LineAssertion.fromParsed(
            self.theorem,
            &self.theory.env,
            parsed_assertion,
            &self.unknowns.line_forms,
        );
        if (line_assertion == .holey and self.unknowns.placed_shapes.count() != 0) {
            line_assertion.holey.stated = try self.unknowns.substitute(
                allocator,
                self.theorem,
                &self.theory.parser,
                written_assertion.holey,
                .conclusion,
            );
        }

        // Analysis checks past a search placeholder: the line is admitted
        // like `sorry!` when its assertion is concrete, so later lines can
        // cite it. A line citing an unfinished line (a placeholder, or a
        // failed line that states nothing) is admitted the same way and
        // warned about. The compile path rejected placeholders above.
        if (compiler.allow_search_placeholders or compiler.keep_checking != null) {
            const cited = ProofScript.findLineRef(
                line.application,
                self.unfinished.items,
            );
            if (cited) |ref| {
                compiler.addWarning(.{
                    .kind = .cites_unfinished_line,
                    .err = error.CitesUnfinishedLine,
                    .source = .proof,
                    .theorem_name = assertion.name,
                    .line_label = line.label,
                    .name = ref.label,
                    .span = ref.span,
                });
            }
            if (has_placeholder or cited != null) {
                switch (parsed_assertion) {
                    .concrete => |expr| {
                        try self.admit(line, try CheckedIr.appendSorryLine(
                            &self.checked,
                            allocator,
                            expr,
                        ));
                    },
                    .holey => {
                        try self.unfinished.append(allocator, line.label);
                        self.ends_unfinished = true;
                    },
                }
                return .next;
            }
        }

        if (calls_tactic) return try self.checkCalls(line, written_assertion, parsed_assertion);

        if (ProofScript.isSorryRuleName(line.application.rule_name)) {
            try self.admit(line, try admitSorryLine(
                compiler,
                allocator,
                &self.checked,
                assertion,
                line,
                parsed_assertion,
            ));
            return .next;
        }

        const apply_context: RuleApplyContext = .{
            .allocator = allocator,
            .parser = &self.theory.parser,
            .env = &self.theory.env,
            .registry = &self.theory.registry,
            .rule_catalog = &self.theory.rule_catalog,
            .fresh_bindings = &self.theory.fresh_bindings,
            .freshen_bindings = &self.theory.freshen_bindings,
            .views = &self.theory.views,
            .sort_vars = &self.theory.sort_vars,
            .assertion = assertion,
            .labels = &self.labels,
            .block_lines = self.block.lines,
            .checked = &self.checked,
            .diag_scratch = &self.diag_scratch,
            .rule_unify_cache = &self.rule_unify_cache,
            .open_goals = &self.open_goals,
            .unknowns = &self.unknowns,
        };
        if (ProofScript.isOpenGoalRuleName(line.application.rule_name)) {
            return try self.admitOpenGoalLine(&apply_context, line, parsed_assertion);
        }
        const checked_mark = self.checked.len();
        const line_idx = try applyRuleApplication(
            compiler,
            &apply_context,
            line.application,
            line_assertion,
            null,
            ApplicationDiagnosticContext.fromLine(assertion, line),
            ApplicationLine.fromLine(line),
            self.theorem,
            &self.theorem_vars,
        );

        // The holes are reported on the line as written, whether the
        // pre-pass or this line's check filled them.
        if (written_assertion == .holey) {
            try collectHoleInferences(
                compiler,
                &apply_context,
                checked_mark,
                self.theorem,
                &self.theorem_vars,
                line,
                written_assertion.holey,
                self.checked.at(line_idx).expr,
            );
        }
        const record_surface = read_surface orelse switch (parsed_assertion) {
            .holey => |surface| surface,
            .concrete => null,
        };
        if (record_surface) |surface| {
            try self.recordUnknowns(line, surface, self.checked.at(line_idx).expr);
        }
        try self.checkHoleyBindings(line, line.application, line_idx);

        try self.admit(line, line_idx);
        return .next;
    }

    /// Check `line`, which has tactic calls and states `parsed`, written as
    /// `written`. In an editor, what they came to in an earlier check is
    /// used where it can be (`kept_calls.zig`).
    fn checkCalls(
        self: *LineWalk,
        line: ProofLine,
        written: Holes.ParsedAssertion,
        parsed: Holes.ParsedAssertion,
    ) !Next {
        const compiler = self.compiler;
        // The proofs of calls nest checks, and tactics that have proofs
        // checked nest runs: the stack is measured from the first.
        const outermost = compiler.stack_base == null;
        if (outermost) compiler.stack_base = @frameAddress();
        defer if (outermost) {
            compiler.stack_base = null;
        };
        const theorem = compiler.editor.kept_calls orelse {
            var calls: TacticCall.Calls = .{};
            return self.checkWithCalls(line, written, parsed, &calls);
        };
        const memo = compiler.editor.memo.?;
        const failure_key = try self.failureKey(line, parsed, memo);
        if (failure_key) |key| if (KeptCalls.failure(theorem, key, line.span)) |failed| {
            compiler.setProof(failed.diagnostic);
            return failed.err;
        };
        const recorded = memo.recorded();
        var calls: TacticCall.Calls = .{ .use_kept = true };
        const next = self.checkWithCalls(line, written, parsed, &calls) catch |first| next: {
            if (first == error.OutOfMemory or compiler.only_kept) return first;
            var err = first;
            if (calls.kept != 0) {
                compiler.restoreDiagnostic(null);
                calls = .{};
                if (self.checkWithCalls(line, written, parsed, &calls)) |next| break :next next else |again| err = again;
            }
            // What the check said besides its error is not kept.
            const only_error = memo.recorded() == recorded and self.open_goals.items.len == 0;
            if (failure_key) |key| if (only_error and err != error.OutOfMemory) {
                if (compiler.getDiagnostic()) |diag| {
                    try memo.calls.keepFailure(theorem, key, line.span, err, diag);
                }
            };
            return err;
        };
        for (calls.found.items) |found| try memo.calls.keepProof(theorem, found.key, found.proof);
        return next;
    }

    fn checkWithCalls(
        self: *LineWalk,
        line: ProofLine,
        written: Holes.ParsedAssertion,
        parsed: Holes.ParsedAssertion,
        calls: *TacticCall.Calls,
    ) !Next {
        // The lines found for the line before are forgotten. A walk cut
        // from another has some of this line's.
        if (self.compiler.found_depth == 0 and self.fork_of == null) self.found_lines = 0;
        // Its frame is large, and the check of what it found may nest calls.
        const found = try @call(.never_inline, TacticCall.run, .{ self, line, parsed, calls });
        const only_kept = self.compiler.only_kept;
        defer self.compiler.only_kept = only_kept;
        if (calls.kept != 0) self.compiler.only_kept = true;
        return self.checkFound(line, written, found);
    }

    /// The key a failure of `line`'s calls is kept under: all their run can
    /// see. Null when that is more than the theory, the facts and the line:
    /// a line with holes is proved to fit the rest of the proof.
    fn failureKey(
        self: *LineWalk,
        line: ProofLine,
        parsed: Holes.ParsedAssertion,
        memo: *const CheckMemo,
    ) !?u64 {
        if (self.compiler.found_depth != 0 or self.hold_goals or parsed != .concrete) return null;
        const count = self.factCount();
        if (self.hashed_facts < count) {
            var names = try ViewTrace.DiagNames.build(
                self.allocator,
                self.theorem,
                &self.theory.parser,
                &self.theorem_vars,
            );
            defer names.deinit(self.allocator);
            while (self.hashed_facts < count) : (self.hashed_facts += 1) {
                const known = self.fact(self.hashed_facts);
                const statement = try ViewTrace.formatExprNamed(
                    self.allocator,
                    self.theorem,
                    &self.theory.env,
                    &names,
                    known.statement,
                );
                defer self.allocator.free(statement);
                if (known.ref == .line) self.facts_hash.text(known.ref.line.label);
                self.facts_hash.text(statement);
            }
        }
        var key = self.facts_hash;
        key.number(memo.fingerprint);
        key.number(memo.scriptsAt(self.block));
        key.text(line.label);
        key.text(line.assertion.text);
        // With its spans, which its error has too.
        key.text(self.compiler.proof_source.?[line.span.start..line.span.end]);
        try self.hashLaterLabels(&key, line.application);
        return key.final();
    }

    /// The error of a label that is not known yet says whether a later line
    /// has it.
    fn hashLaterLabels(self: *LineWalk, key: *KeyHasher, app: ProofScript.RuleApplication) !void {
        for (app.refs) |ref| switch (ref) {
            .line => |cited| if (!self.labels.contains(cited.label)) {
                key.number(@intFromBool((try self.blockLabels()).contains(cited.label)));
            },
            .application => |child| try self.hashLaterLabels(key, child),
            .hyp => {},
        };
    }

    /// Check `line`, which states `written`, with the proof its tactic calls
    /// found in their place. The lines that proof needs stand in front of
    /// it, and no other line can cite them.
    fn checkFound(
        self: *LineWalk,
        line: ProofLine,
        written: Holes.ParsedAssertion,
        found: TacticCall.Found,
    ) anyerror!Next {
        self.compiler.found_depth += 1;
        defer self.compiler.found_depth -= 1;
        const start = self.mark();
        errdefer self.rewind(start);
        for (found.lines) |new| _ = self.checkLine(new, null) catch |err| {
            if (err != error.OutOfMemory) try self.noteFound(.{ .found_line = .{ .text = try Land.lineText(self.allocator, new) } });
            return err;
        };
        var proved = line;
        proved.application = found.application;
        const next = self.checkLine(proved, written) catch |err| {
            if (err != error.OutOfMemory) try self.noteFound(.{ .found_justification = .{
                .text = try Land.applicationText(self.allocator, found.application),
            } });
            return err;
        };
        const admitted = self.labels.get(line.label);
        self.forgetLabels(start.labels);
        if (admitted) |idx| try self.labels.put(line.label, idx);
        return next;
    }

    /// Show on the diagnostic of a proof that failed what in it did: the
    /// source has only the calls that found it.
    fn noteFound(self: *LineWalk, note: CompilerDiag.NoteMessage) !void {
        var diag = self.compiler.getDiagnostic() orelse return;
        CompilerDiag.addNote(&diag, note, .proof, null);
        self.compiler.setDiagnostic(diag);
    }

    /// Solve the block's named unknowns from all its lines before the walk
    /// (`unknowns_solve.zig`); `conclusion` is the theorem's, when the last
    /// line is to prove it.
    pub fn solveUnknowns(self: *LineWalk, conclusion: ?ExprId) !void {
        if (self.compiler.hole_inference_sink) |sink| self.hover_from = sink.items.items.len;
        self.hold_goals = UnknownsSolve.mayNameUnknowns(&self.theory.parser, self.block.lines);
        try UnknownsSolve.solve(.{
            .allocator = self.allocator,
            .theory = self.theory,
            .theorem = self.theorem,
            .theorem_vars = &self.theorem_vars,
            .lines = self.block.lines,
            .conclusion = conclusion,
        }, &self.unknowns);
    }

    /// `parsed` with the named unknowns earlier lines bound written as
    /// their values; concrete once no hole is left.
    pub fn writeBoundUnknowns(
        self: *LineWalk,
        parsed: Holes.ParsedAssertion,
    ) !Holes.ParsedAssertion {
        const surface = switch (parsed) {
            .concrete => return parsed,
            .holey => |surface| surface,
        };
        if (try self.unknowns.internBound(self.theorem, &self.theory.env, surface)) |concrete| {
            return .{ .concrete = concrete };
        }
        const written = try self.unknowns.substitute(
            self.allocator,
            self.theorem,
            &self.theory.parser,
            surface,
            .statement,
        );
        if (written == surface) return parsed;
        if (Holes.contains(written)) return .{ .holey = written };
        return .{ .concrete = try self.theorem.internParsedExpr(written) };
    }

    /// Once the lines are walked, a hover on each occurrence of a named
    /// unknown that has none yet: its value, or the shape the pre-pass
    /// forced on it ("partly inferred"). A line that filled a name itself
    /// already has the anonymous-hole hover there.
    pub fn hoverUnknowns(self: *LineWalk) !void {
        const sink = self.compiler.hole_inference_sink orelse return;
        if (self.unknowns.bound.count() == 0 and self.unknowns.partial.count() == 0) return;
        var names = try ViewTrace.DiagNames.build(
            self.allocator,
            self.theorem,
            &self.theory.parser,
            &self.theorem_vars,
        );
        defer names.deinit(self.allocator);
        for (self.block.lines) |line| {
            const parsed = Holes.parseAssertion(
                &self.theory.parser,
                self.theorem,
                &self.theorem_vars,
                &self.theory.sort_vars,
                line.assertion.text,
            ) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => continue,
            };
            switch (parsed) {
                .concrete => {},
                .holey => |surface| try self.hoverNames(sink, &names, line.assertion.span.start + 1, surface),
            }
            try self.hoverBindings(sink, &names, line.application);
        }
    }

    /// Once the lines are walked, each math string of the block that names
    /// an unknown the proof fixes, in whole or in part (a line's assertion,
    /// an explicit binding's value), written with every such name as its
    /// value or its shape and the others kept. Both go in as the walk wrote
    /// them into the line it checked (`writeBoundUnknowns`), but that a
    /// shape's open parts are named, the same part alike in every line
    /// (`Unknowns.PartNames`), so the written proof checks as this one did.
    pub fn writeFixedUnknowns(self: *LineWalk) !void {
        const sink = self.compiler.hole_inference_sink orelse return;
        if (!sink.fixed_unknowns) return;
        if (self.unknowns.bound.count() == 0 and self.unknowns.partial.count() == 0) return;
        var parts: NamedUnknowns.Unknowns.PartNames = .{
            .allocator = self.allocator,
            .parser = &self.theory.parser,
            .used = try UnknownNames.ofLines(self.allocator, &self.theory.parser.core, self.block.lines),
        };
        for (self.block.lines) |line| {
            const parsed = Holes.parseAssertion(
                &self.theory.parser,
                self.theorem,
                &self.theorem_vars,
                &self.theory.sort_vars,
                line.assertion.text,
            ) catch |err| switch (err) {
                error.OutOfMemory => return err,
                else => continue,
            };
            switch (parsed) {
                .concrete => {},
                .holey => |surface| try self.writeFixedIn(sink, line.assertion.span, surface, &parts),
            }
            try self.writeFixedInBindings(sink, line.application, &parts);
        }
    }

    /// `writeFixedUnknowns` for `app`'s explicit bindings and its inline
    /// sub-proofs'.
    fn writeFixedInBindings(
        self: *LineWalk,
        sink: *HoleInferenceSink,
        app: ProofScript.RuleApplication,
        parts: *NamedUnknowns.Unknowns.PartNames,
    ) !void {
        for (app.refs) |ref| switch (ref) {
            .application => |child| try self.writeFixedInBindings(sink, child, parts),
            else => {},
        };
        if (app.arg_bindings.len == 0) return;
        const rule_id = self.theory.env.rule_names.get(app.rule_name) orelse return;
        const rule = &self.theory.env.rules.items[rule_id];
        for (app.arg_bindings) |binding| {
            const surface = (try self.bindingSurface(rule, binding)) orelse continue;
            try self.writeFixedIn(sink, binding.formula.span, surface.expr, parts);
        }
    }

    /// The math string at `math`, read as `surface`, with its fixed names
    /// written in, when it names one.
    fn writeFixedIn(
        self: *LineWalk,
        sink: *HoleInferenceSink,
        math: Span,
        surface: *const Expr,
        parts: *NamedUnknowns.Unknowns.PartNames,
    ) !void {
        if (!NamedUnknowns.hasNamed(surface)) return;
        var names: std.AutoHashMapUnmanaged(PlaceholderId, []const u8) = .empty;
        defer names.deinit(self.allocator);
        const written = (try self.unknowns.writeKnown(
            self.allocator,
            self.theorem,
            &self.theory.env,
            &self.theory.registry,
            surface,
            parts,
            &names,
        )) orelse return;
        const text = (try OpenGoals.formatGoalNamed(
            sink.allocator,
            self.theorem,
            &self.theory.env,
            &self.theory.parser,
            &self.theorem_vars,
            written,
            &names,
        )) orelse return;
        errdefer sink.allocator.free(text);
        try sink.fixed.append(sink.allocator, .{ .math = math, .text = text });
    }

    /// Once the lines are walked, hand the run's value sink what is known of
    /// each name, by name: its value, or the shape the pre-pass forced on it,
    /// printed as an open-goal report prints it.
    pub fn recordUnknownValues(self: *LineWalk) !void {
        const sink = self.compiler.unknown_value_sink orelse return;
        // A name the walk bound after the pre-pass shaped it is in both maps.
        var names: std.ArrayListUnmanaged([]const u8) = .empty;
        defer names.deinit(self.allocator);
        var bound = self.unknowns.bound.keyIterator();
        while (bound.next()) |name| try names.append(self.allocator, name.*);
        var partial = self.unknowns.partial.keyIterator();
        while (partial.next()) |name| {
            if (!self.unknowns.bound.contains(name.*)) try names.append(self.allocator, name.*);
        }
        var reduced = self.unknowns.reduced.keyIterator();
        while (reduced.next()) |name| {
            if (!self.unknowns.bound.contains(name.*) and !self.unknowns.partial.contains(name.*)) {
                try names.append(self.allocator, name.*);
            }
        }
        if (names.items.len == 0) return;
        std.mem.sort([]const u8, names.items, {}, struct {
            fn lessThan(_: void, a: []const u8, b: []const u8) bool {
                return std.mem.lessThan(u8, a, b);
            }
        }.lessThan);
        const out = sink.allocator();
        const theorem = try out.dupe(u8, self.assertion.name);
        for (names.items) |name| {
            const known = (try self.unknowns.told(self.theorem, name)) orelse continue;
            const value = (try OpenGoals.formatGoalNamed(
                out,
                self.theorem,
                &self.theory.env,
                &self.theory.parser,
                &self.theorem_vars,
                try self.shown(known.value),
                &self.unknowns.open,
            )) orelse continue;
            try sink.add(.{
                .theorem = theorem,
                .name = try out.dupe(u8, name),
                .value = value,
                .partial = !known.complete,
            });
        }
    }

    /// A name's value as hover and the value sink show it: without the
    /// units its bags carry (`_ , a` reads `a`), as the fill writes it
    /// (`Unknowns.writeKnown`).
    fn shown(self: *LineWalk, value: ExprId) !ExprId {
        return AcuiBag.withoutUnits(self.allocator, self.theorem, &self.theory.registry, &self.theory.env, value);
    }

    /// The hovers of the names in `app`'s explicit bindings and in its
    /// inline sub-proofs'.
    fn hoverBindings(
        self: *LineWalk,
        sink: *HoleInferenceSink,
        names: *const ViewTrace.DiagNames,
        app: ProofScript.RuleApplication,
    ) !void {
        for (app.refs) |ref| switch (ref) {
            .application => |child| try self.hoverBindings(sink, names, child),
            else => {},
        };
        if (app.arg_bindings.len == 0) return;
        const rule_id = self.theory.env.rule_names.get(app.rule_name) orelse return;
        const rule = &self.theory.env.rules.items[rule_id];
        for (app.arg_bindings) |binding| {
            const surface = (try self.bindingSurface(rule, binding)) orelse continue;
            try self.hoverNames(sink, names, binding.formula.span.start + 1, surface.expr);
        }
    }

    /// `binding`'s value as written, with the index of its binder in `rule`;
    /// null when the value has no hole, or either is malformed (the check
    /// reports that).
    fn bindingSurface(
        self: *LineWalk,
        rule: *const RuleDecl,
        binding: ProofScript.ArgBinding,
    ) !?struct { arg_index: usize, expr: *const Expr } {
        if (!self.theory.parser.mayHaveHole(binding.formula.text)) return null;
        const arg_index = Idents.findRuleArgIndex(rule, binding.name) orelse return null;
        const expr = self.theory.parser.parseHoleyArgText(
            binding.formula.text,
            &self.theorem_vars,
            rule.args[arg_index],
        ) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => return null,
        };
        if (!Holes.contains(expr)) return null;
        return .{ .arg_index = arg_index, .expr = expr };
    }

    fn hoverNames(
        self: *LineWalk,
        sink: *HoleInferenceSink,
        names: *const ViewTrace.DiagNames,
        math_start: usize,
        surface: *const Expr,
    ) !void {
        switch (surface.*) {
            .variable => {},
            .hole => |hole| {
                const name = hole.name orelse return;
                const token_span = hole.token_span orelse return;
                const span: Span = .{
                    .start = math_start + token_span.start,
                    .end = math_start + token_span.end,
                };
                if (sink.covers(self.hover_from, span)) return;
                const known = (try self.unknowns.told(self.theorem, name)) orelse return;
                const value = try self.shown(known.value);
                const text = if (known.complete)
                    try ViewTrace.formatExprNamed(
                        sink.allocator,
                        self.theorem,
                        &self.theory.env,
                        names,
                        value,
                    )
                else
                    (try OpenGoals.formatGoalNamed(
                        sink.allocator,
                        self.theorem,
                        &self.theory.env,
                        &self.theory.parser,
                        &self.theorem_vars,
                        value,
                        &self.unknowns.open,
                    )) orelse return;
                try sink.addItemOwned(.{
                    .span = span,
                    .expression = text,
                    .partial = !known.complete,
                });
            },
            .term => |term| for (term.args) |arg| {
                try self.hoverNames(sink, names, math_start, arg);
            },
        }
    }

    /// Bind the named unknowns `line` fills, now that it checked as
    /// `checked`; a fill that disagrees with an earlier one fails the line.
    fn recordUnknowns(
        self: *LineWalk,
        line: ProofLine,
        surface: *const Expr,
        checked: ExprId,
    ) !void {
        const name = (self.unknowns.record(
            self.allocator,
            &self.theory.parser,
            self.theorem,
            &self.theory.env,
            &self.theory.registry,
            surface,
            checked,
        ) catch |err| switch (err) {
            error.NamedUnknownPairingLimit => return self.failUnknowns(line, error.NamedUnknownPairingLimit, null),
            else => return err,
        }) orelse return;
        return self.failUnknowns(line, error.NamedUnknownConflict, name);
    }

    fn failUnknowns(
        self: *LineWalk,
        line: ProofLine,
        err: CompilerDiag.DiagnosticError,
        name: ?[]const u8,
    ) CompilerDiag.DiagnosticError {
        self.compiler.setProof(CompilerDiag.withPhase(.{
            .kind = .generic,
            .err = err,
            .theorem_name = self.assertion.name,
            .line_label = line.label,
            .rule_name = line.application.rule_name,
            .name = name,
            .span = line.assertion.span,
        }, .theorem_application));
        return err;
    }

    /// Check each explicit binding of `app` and its inline sub-proofs that
    /// is written with holes (`(a := $ ?x → q $)`) against the value its
    /// binder took, now that the line checked: `app` checked as the line at
    /// `line_idx`. The names such a binding fills are bound.
    fn checkHoleyBindings(
        self: *LineWalk,
        line: ProofLine,
        app: ProofScript.RuleApplication,
        line_idx: usize,
    ) !void {
        var idx = line_idx;
        const rule_line = while (true) switch (self.checked.at(idx).data) {
            .rule => |rule_line| break rule_line,
            .transport => |transport| switch (transport.source) {
                .line => |source| idx = source,
                .hyp => return,
            },
            .sorry => return,
        };
        const rule = &self.theory.env.rules.items[rule_line.rule_id];
        for (app.arg_bindings) |binding| {
            const surface = (try self.bindingSurface(rule, binding)) orelse continue;
            const fit = self.unknowns.recordBinding(
                self.allocator,
                &self.theory.parser,
                self.theorem,
                &self.theory.env,
                &self.theory.registry,
                surface.expr,
                rule_line.bindings[surface.arg_index],
            ) catch |err| switch (err) {
                error.NamedUnknownPairingLimit => {
                    self.reportBinding(line, app, binding, error.NamedUnknownPairingLimit, binding.name);
                    return error.NamedUnknownPairingLimit;
                },
                else => return err,
            };
            switch (fit) {
                .fits => continue,
                .mismatch => {
                    self.reportBinding(line, app, binding, error.HoleyBindingMismatch, binding.name);
                    return error.HoleyBindingMismatch;
                },
                .conflict => |unknown| {
                    self.reportBinding(line, app, binding, error.NamedUnknownConflict, unknown);
                    return error.NamedUnknownConflict;
                },
            }
        }
        for (app.refs, 0..) |ref, ref_idx| {
            if (ref_idx >= rule_line.refs.len) break;
            const child = switch (ref) {
                .application => |child| child,
                else => continue,
            };
            switch (rule_line.refs[ref_idx]) {
                .line => |child_idx| try self.checkHoleyBindings(line, child, child_idx),
                .hyp => {},
            }
        }
    }

    fn reportBinding(
        self: *LineWalk,
        line: ProofLine,
        app: ProofScript.RuleApplication,
        binding: ProofScript.ArgBinding,
        err: CompilerDiag.DiagnosticError,
        name: []const u8,
    ) void {
        self.compiler.setProof(CompilerDiag.withPhase(.{
            .kind = .generic,
            .err = err,
            .theorem_name = self.assertion.name,
            .line_label = line.label,
            .rule_name = app.rule_name,
            .name = name,
            .span = binding.formula.span,
        }, .theorem_application));
    }

    /// A line justified by `?`: its goal is the statement it writes, holes
    /// and all. A concrete statement is admitted like `sorry!`, so later
    /// lines can cite it; a holey one leaves the line unfinished.
    ///
    /// References, `? [l1, ?]`, say which facts the step uses, by some rule
    /// not chosen yet: each is checked as far as it can be without one.
    fn admitOpenGoalLine(
        self: *LineWalk,
        apply_context: *const RuleApplyContext,
        line: ProofLine,
        parsed_assertion: Holes.ParsedAssertion,
    ) !Next {
        const app = line.application;
        if (OpenGoals.hasBindings(app)) return self.reportOpenGoalBindings(line);
        try self.open_goals.append(self.allocator, .{
            .at = app.rule_span.start,
            .goal = std.mem.trim(u8, line.assertion.text, " \t\r\n"),
        });
        try checkOpenGoalRefs(
            self.compiler,
            apply_context,
            ApplicationLine.fromLine(line),
            app.refs,
            self.unfinished.items,
            self.theorem,
            &self.theorem_vars,
        );
        switch (parsed_assertion) {
            .concrete => |expr| try self.admit(
                line,
                try CheckedIr.appendSorryLine(&self.checked, self.allocator, expr),
            ),
            .holey => {
                try self.unfinished.append(self.allocator, line.label);
                self.ends_unfinished = true;
            },
        }
        return .next;
    }

    fn reportOpenGoalBindings(self: *LineWalk, line: ProofLine) anyerror {
        self.compiler.setProof(CompilerDiag.withPhase(.{
            .kind = .open_goal_bindings,
            .err = error.OpenGoalBindings,
            .theorem_name = self.assertion.name,
            .line_label = line.label,
            .rule_name = line.application.rule_name,
            .span = line.application.span,
        }, .theorem_application));
        return error.OpenGoalBindings;
    }

    /// `line`'s statement is `checked[line_idx]`: later lines may cite it.
    fn admit(self: *LineWalk, line: ProofLine, line_idx: usize) !void {
        if (self.ran) |ran| try ran.append(self.allocator, .{
            .label = line.label,
            .assertion = self.checked.at(line_idx).expr,
            .by = line.application,
        });
        try self.labels.put(line.label, line_idx);
        self.last = .{
            .expr = self.checked.at(line_idx).expr,
            .idx = line_idx,
            .label = line.label,
            .span = line.span,
        };
        self.ends_unfinished = false;
    }

    /// `line` failed: hold its diagnostic, and let later lines cite the
    /// statement it states. A statement that does not parse or has holes
    /// leaves the line unfinished, like a placeholder line in analysis.
    fn admitFailedLine(
        self: *LineWalk,
        keep: KeepChecking,
        line: ProofLine,
        checked_mark: usize,
    ) !void {
        const compiler = self.compiler;
        // Lines an inline application added before the line failed.
        CheckedIr.deinitLines(self.allocator, self.checked.since(checked_mark));
        self.checked.shrink(checked_mark);

        const diag = compiler.getDiagnostic().?;
        compiler.restoreDiagnostic(null);
        if (self.failure) |previous| {
            if (keep.reports(previous)) compiler.addPrimaryDiagnostic(previous);
        }
        self.failure = diag;
        try self.admitAsWritten(line);
    }

    /// A line whose check stopped at an open goal its position fixes only
    /// part of: it fails nothing, and stands as written. The diagnostic the
    /// check left is that open goal, with the part that is known.
    fn admitUnfinishedLine(
        self: *LineWalk,
        line: ProofLine,
        checked_mark: usize,
    ) !void {
        CheckedIr.deinitLines(self.allocator, self.checked.since(checked_mark));
        self.checked.shrink(checked_mark);
        if (self.compiler.getDiagnostic()) |diag| switch (diag.detail) {
            .open_goal => |info| try self.open_goals.append(self.allocator, .{
                .at = diag.span.?.start,
                .goal = info.goal,
            }),
            else => {},
        };
        self.compiler.restoreDiagnostic(null);
        try self.reportOpenGoals(line);
        try self.admitAsWritten(line);
    }

    /// Admit a line its check did not finish by the statement it writes, so
    /// later lines can cite it; a holey or unparseable one is unfinished.
    fn admitAsWritten(self: *LineWalk, line: ProofLine) !void {
        // Unfinished unless its statement is admitted below. A repeated
        // label keeps its first line.
        self.ends_unfinished = true;
        if (self.labels.contains(line.label) or
            ProofScript.containsLabel(self.unfinished.items, line.label))
        {
            return;
        }
        const parsed = if (Holes.parseAssertion(
            &self.theory.parser,
            self.theorem,
            &self.theorem_vars,
            &self.theory.sort_vars,
            line.assertion.text,
        )) |written| try self.writeBoundUnknowns(written) else |parse_err| switch (parse_err) {
            error.OutOfMemory => return parse_err,
            else => null,
        };
        if (parsed) |assertion| switch (assertion) {
            .concrete => |expr| {
                const line_idx = try CheckedIr.appendSorryLine(
                    &self.checked,
                    self.allocator,
                    expr,
                );
                return self.admit(line, line_idx);
            },
            .holey => {},
        };
        try self.unfinished.append(self.allocator, line.label);
    }

    /// Report the held line failure, if any, as one of the theorem's errors.
    pub fn reportHeldFailure(self: *LineWalk) void {
        const failure = self.failure orelse return;
        self.failure = null;
        const keep = self.compiler.keep_checking.?;
        if (keep.reports(failure)) self.compiler.addPrimaryDiagnostic(failure);
    }

    /// Fail with the held line failure, if any: the theorem's diagnostic.
    pub fn raiseHeldFailure(self: *LineWalk) !void {
        const failure = self.failure orelse return;
        self.failure = null;
        self.compiler.restoreDiagnostic(failure);
        return failure.err;
    }

    /// Relate the last line's statement to the theorem's conclusion.
    pub fn reconcileFinalLine(
        self: *LineWalk,
        block: TheoremBlock,
        theorem_concl: ExprId,
    ) !void {
        const compiler = self.compiler;
        const allocator = self.allocator;
        const assertion = self.assertion;
        const theorem = self.theorem;
        const parser = &self.theory.parser;
        const env: *const GlobalEnv = &self.theory.env;
        const registry = &self.theory.registry;
        const sort_vars: *const SortVarRegistry = &self.theory.sort_vars;
        const theorem_vars = &self.theorem_vars;
        const checked = &self.checked;
        const diag_scratch = &self.diag_scratch;
        const final = self.last orelse {
            compiler.setProof(CompilerDiag.withPhase(.{
                .kind = .empty_proof_block,
                .err = error.EmptyProofBlock,
                .theorem_name = assertion.name,
                .block_name = block.name,
                .span = block.name_span,
            }, .final_reconciliation));
            return error.EmptyProofBlock;
        };
        if (final.expr != theorem_concl) {
            const final_mark = diag_scratch.mark();
            const checked_mark = checked.len();
            DebugTrace.traceBoundary(
                compiler.debug,
                "reconciling the final line with the theorem conclusion",
                .{},
            );
            if ((Matching.convertTo(.{
                .allocator = allocator,
                .theorem = theorem,
                .registry = registry,
                .env = env,
                .checked = checked,
                .scratch = diag_scratch,
                .debug = compiler.debug,
                .fresh = .{
                    .parser = parser,
                    .theorem_vars = theorem_vars,
                    .sort_vars = sort_vars,
                },
            }, .{ .ref = .{ .line = final.idx } }, final.expr, theorem_concl) catch |err| {
                var text_bufs: Inference.DepViolationTextBufs = .{};
                if (Inference.takeScratchDetail(
                    &text_bufs,
                    diag_scratch,
                    final_mark,
                    env,
                    theorem,
                    parser,
                    theorem_vars,
                    err,
                )) |taken| {
                    self.setFinalLineFailure(
                        final,
                        theorem_concl,
                        .generic,
                        CompilerDiag.narrowDiagnosticError(err),
                        taken,
                    );
                    return err;
                }
                diag_scratch.discard(final_mark);
                return err;
            }) != null) {
                diag_scratch.discard(final_mark);
                try ensureConcreteCheckedIrRange(
                    compiler,
                    env,
                    theorem,
                    parser,
                    theorem_vars,
                    assertion.name,
                    checked.since(checked_mark),
                    final.label,
                    final.span,
                    .final_reconciliation,
                );
                return;
            }
            diag_scratch.discard(final_mark);
            DebugTrace.traceBoundary(
                compiler.debug,
                "no conversion relates the final line to the conclusion",
                .{},
            );
            self.setFinalLineFailure(
                final,
                theorem_concl,
                .final_line_mismatch,
                error.FinalLineMismatch,
                .{ .detail = .none },
            );
            return error.FinalLineMismatch;
        }
    }

    /// Report the final line's failure to reach the conclusion, with notes
    /// on how the two were compared.
    fn setFinalLineFailure(
        self: *LineWalk,
        final: LastLine,
        theorem_concl: ExprId,
        kind: CompilerDiag.DiagnosticKind,
        err: CompilerDiag.DiagnosticError,
        taken: CompilerDiag.ScratchDetail,
    ) void {
        var diag = CompilerDiag.withPhase(.{
            .kind = kind,
            .err = err,
            .theorem_name = self.assertion.name,
            .line_label = final.label,
            .rule_name = taken.rule_name,
            .span = final.span,
            .detail = taken.detail,
        }, .final_reconciliation);
        addBoundaryAttemptNotes(
            self.allocator,
            &diag,
            self.theorem,
            &self.theory.env,
            &self.theory.parser,
            &self.theorem_vars,
            theorem_concl,
            final.expr,
        );
        self.compiler.setProof(diag);
    }
};

fn collectHoleInferences(
    self: *CompilerContext,
    apply_context: *const RuleApplyContext,
    checked_mark: usize,
    theorem: *TheoremContext,
    theorem_vars: *const NameExprMap,
    line: ProofLine,
    surface: *const Expr,
    checked_line: ExprId,
) !void {
    const sink = self.hole_inference_sink orelse return;
    const allocator = apply_context.allocator;
    const parser = apply_context.parser;
    const env = apply_context.env;
    // Report the line as written with its holes filled. The checked line can
    // differ in shape: it unfolds a definition the line keeps folded
    // (`_wff -> c e. img f B` checks as `... sep x B (R f x)`). Keep the
    // checked line when the filled one is not the same up to unfolding.
    const fill = Holes.fillThroughDefs(
        parser,
        theorem,
        env,
        surface,
        checked_line,
    ) catch |err| switch (err) {
        error.OutOfMemory => return err,
        // Editor-only display: a failed fill must not fail the check.
        else => null,
    };
    const concrete = fill orelse checked_line;
    var names = try ViewTrace.DiagNames.build(
        allocator,
        theorem,
        parser,
        theorem_vars,
    );
    defer names.deinit(allocator);
    try collectHoleInferencesRecursive(
        sink,
        theorem,
        env,
        apply_context.registry,
        &names,
        line.assertion.span.start + 1,
        surface,
        concrete,
    );
    if (!sink.fills) return;
    // The checked line does not show where the names stand.
    if (fill == null and NamedUnknowns.hasNamed(surface)) return;
    var filler: HoleFiller = .{
        .allocator = allocator,
        .theorem = theorem,
        .env = env,
        .registry = apply_context.registry,
    };
    const valued = try filler.fill(surface, concrete);
    if (!filler.filled_any) return;
    const checked_text = try ViewTrace.formatExprSource(
        allocator,
        theorem,
        env,
        &names,
        valued,
        .fail,
    ) orelse return;
    defer allocator.free(checked_text);
    // Offer the filled line only if it checks as written: a holey line can
    // check where its filled form does not (a rewrite the concrete path
    // needs a congruence for, or a print that does not parse back). A name
    // it keeps is checked as its value.
    if (!try filledLineChecks(
        self,
        apply_context,
        checked_mark,
        theorem,
        theorem_vars,
        line,
        checked_text,
    )) return;
    filler.keep_names = true;
    const text = try OpenGoals.formatStatement(
        sink.allocator,
        theorem,
        env,
        parser,
        theorem_vars,
        try filler.fill(surface, concrete),
    ) orelse return;
    try sink.addAssertionOwned(line.span, line.assertion.span, text);
}

/// Writes a line's anonymous holes as what the check put there, without the
/// units its bags carry, as a hover shows it.
const HoleFiller = struct {
    allocator: std.mem.Allocator,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    /// Whether a named unknown stays: other lines may name it, and have its
    /// value from this one. Its value is written otherwise.
    keep_names: bool = false,
    /// Whether an anonymous hole was filled.
    filled_any: bool = false,

    /// `concrete`, the line that `surface` states.
    fn fill(self: *HoleFiller, surface: *const Expr, concrete: ExprId) !ExprId {
        if (!Holes.contains(surface)) return concrete;
        switch (surface.*) {
            .variable => unreachable,
            .hole => |hole| {
                const name = hole.name orelse {
                    self.filled_any = true;
                    return self.withoutUnits(concrete);
                };
                if (!self.keep_names) return self.withoutUnits(concrete);
                const sort_name = SurfaceExpr.sortNameById(self.env, hole.sort) orelse return concrete;
                return self.theorem.addNamedLineHolePlaceholder(sort_name, name);
            },
            .term => |term| {
                const app = switch (self.theorem.interner.node(concrete).*) {
                    .app => |app| app,
                    else => return concrete,
                };
                if (term.id != app.term_id or term.args.len != app.args.len) return concrete;
                const args = try self.allocator.dupe(ExprId, app.args);
                defer self.allocator.free(args);
                for (term.args, args) |arg, *out| out.* = try self.fill(arg, out.*);
                return try self.theorem.interner.internApp(term.id, args);
            },
        }
    }

    fn withoutUnits(self: *HoleFiller, value: ExprId) !ExprId {
        return AcuiBag.withoutUnits(self.allocator, self.theorem, self.registry, self.env, value);
    }
};

/// Whether `line` checks with the assertion `text` against the lines checked
/// before it (`apply_context.checked` up to `checked_mark`). Runs on clones
/// and leaves the diagnostics and sinks as they were.
fn filledLineChecks(
    self: *CompilerContext,
    apply_context: *const RuleApplyContext,
    checked_mark: usize,
    theorem: *const TheoremContext,
    theorem_vars: *const NameExprMap,
    line: ProofLine,
    text: []const u8,
) !bool {
    const allocator = apply_context.allocator;
    var probe_theorem = try theorem.clone();
    defer probe_theorem.deinit();
    var probe_vars = try cloneNameExprMap(allocator, theorem_vars);
    defer probe_vars.deinit();

    const saved_diag = self.getDiagnostic();
    defer self.restoreDiagnostic(saved_diag);
    const diag_mark = apply_context.diag_scratch.mark();
    defer apply_context.diag_scratch.discard(diag_mark);
    const inline_mark = if (self.inline_conclusion_sink) |sink| sink.mark() else 0;
    defer if (self.inline_conclusion_sink) |sink| sink.rollback(inline_mark);

    const parsed = Holes.parseAssertion(
        apply_context.parser,
        &probe_theorem,
        &probe_vars,
        apply_context.sort_vars,
        text,
    ) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return false,
    };
    if (parsed == .holey) return false;

    var scratch = try apply_context.checked.fork(allocator, checked_mark);
    defer {
        CheckedIr.rollbackToMark(allocator, &scratch, checked_mark);
        scratch.deinit(allocator);
    }
    var probe_context = apply_context.*;
    probe_context.checked = &scratch;
    _ = applyRuleApplication(
        self,
        &probe_context,
        line.application,
        .{ .concrete = parsed.concrete },
        null,
        ApplicationDiagnosticContext.fromLine(apply_context.assertion, line),
        ApplicationLine.fromLine(line),
        &probe_theorem,
        &probe_vars,
    ) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return false,
    };
    CheckedIr.validateLinesCached(&probe_theorem, scratch.since(checked_mark)) catch
        return false;
    return true;
}

fn collectHoleInferencesRecursive(
    sink: *HoleInferenceSink,
    theorem: *TheoremContext,
    env: *const GlobalEnv,
    registry: *const RewriteRegistry,
    names: *const ViewTrace.DiagNames,
    math_start: usize,
    surface: *const Expr,
    concrete: ExprId,
) !void {
    switch (surface.*) {
        .hole => |hole| {
            const token_span = hole.token_span orelse return;
            // Shown as a named unknown's value is (`LineWalk.shown`).
            const expression = try ViewTrace.formatExprNamed(
                sink.allocator,
                theorem,
                env,
                names,
                try AcuiBag.withoutUnits(sink.allocator, theorem, registry, env, concrete),
            );
            try sink.addOwned(
                .{
                    .start = math_start + token_span.start,
                    .end = math_start + token_span.end,
                },
                expression,
            );
        },
        .variable => {},
        .term => |surface_app| {
            const concrete_app = switch (theorem.interner.node(concrete).*) {
                .app => |app| app,
                else => return,
            };
            if (surface_app.id != concrete_app.term_id or
                surface_app.args.len != concrete_app.args.len)
            {
                return;
            }
            for (surface_app.args, concrete_app.args) |
                surface_arg,
                concrete_arg,
            | {
                if (!Holes.contains(surface_arg)) continue;
                try collectHoleInferencesRecursive(
                    sink,
                    theorem,
                    env,
                    registry,
                    names,
                    math_start,
                    surface_arg,
                    concrete_arg,
                );
            }
        },
    }
}

/// The references of an open goal line, `? [l1, #2, rule [..], ?]`: each
/// must name something, and an inline application is checked on its own,
/// with no goal from a rule. An open goal among them has no goal yet.
fn checkOpenGoalRefs(
    compiler: *CompilerContext,
    context: *const RuleApplyContext,
    line: ApplicationLine,
    refs: []const ProofScript.Ref,
    unfinished: []const []const u8,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
) !void {
    for (refs) |ref| switch (ref) {
        .hyp => |hyp| {
            const resolved = ProofScript.resolveHypRef(
                theorem.theorem_hyp_names,
                theorem.theorem_hyps.items.len,
                hyp,
            );
            if (resolved == .index) continue;
            return Apply.reportHypRef(
                compiler,
                context.assertion.name,
                line.label,
                hyp,
                resolved == .ambiguous,
            );
        },
        .line => |label| {
            if (context.labels.contains(label.label)) continue;
            if (ProofScript.containsLabel(unfinished, label.label)) continue;
            return Apply.reportUnknownLabel(compiler, context, line.label, label);
        },
        .application => |inline_app| {
            // Reported with the line; it has no goal to check against.
            if (ProofScript.isOpenGoalRuleName(inline_app.rule_name)) continue;
            _ = try applyRuleApplication(
                compiler,
                context,
                inline_app,
                .implicit_whole_conclusion,
                null,
                .{
                    .theorem_name = context.assertion.name,
                    .line_label = line.label,
                    .span = inline_app.span,
                },
                line.forInline(inline_app),
                theorem,
                theorem_vars,
            );
        },
    };
}

/// `by sorry!`: admit the stated goal with no rule. The line joins the
/// checked IR as a `.sorry` line, so later references and the final
/// conclusion check see it like any other, and a warning marks the theorem
/// as not verified. The goal must be concrete and the application bare: a
/// sorry has nothing to infer a hole from and no hypotheses to discharge.
fn admitSorryLine(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    checked: *CheckedLines,
    assertion: AssertionStmt,
    line: ProofLine,
    parsed_assertion: Holes.ParsedAssertion,
) !usize {
    const app = line.application;
    const goal: ?ExprId = switch (parsed_assertion) {
        .concrete => |expr_id| expr_id,
        .holey => null,
    };
    if (goal == null or app.arg_bindings.len != 0 or
        app.search_params.len != 0 or app.refs.len != 0)
    {
        self.setProof(CompilerDiag.withPhase(.{
            .kind = .sorry_line_arguments,
            .err = error.SorryLineArguments,
            .theorem_name = assertion.name,
            .line_label = line.label,
            .rule_name = app.rule_name,
            .span = if (goal == null) line.assertion.span else app.span,
        }, .theorem_application));
        return error.SorryLineArguments;
    }
    const line_idx = try CheckedIr.appendSorryLine(checked, allocator, goal.?);
    self.addWarning(.{
        .kind = .sorry_line,
        .err = error.SorryLine,
        .source = .proof,
        .theorem_name = assertion.name,
        .line_label = line.label,
        .rule_name = app.rule_name,
        .span = app.rule_span,
    });
    return line_idx;
}

fn parseProofLineAssertion(
    self: *CompilerContext,
    parser: *MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    sort_vars: *const SortVarRegistry,
    assertion: AssertionStmt,
    line: ProofLine,
) !Holes.ParsedAssertion {
    return Holes.parseAssertion(
        parser,
        theorem,
        theorem_vars,
        sort_vars,
        line.assertion.text,
    ) catch |err| {
        var diag = CompilerDiag.proofMathParseDiagnostic(
            parser,
            .parse_assertion,
            err,
            assertion.name,
            line.label,
            line.application.rule_name,
            null,
            line.assertion.span,
        );
        DiagNotes.attachSortRetryNote(
            &diag,
            parser,
            theorem_vars,
            null,
            line.assertion.text,
        );
        self.setProof(diag);
        return err;
    };
}
