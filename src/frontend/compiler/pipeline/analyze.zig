const std = @import("std");
const ArenaAllocator = @import("../../arena_allocator.zig").ArenaAllocator;
const AssertionStmt = @import("../../parse_recovery.zig").AssertionStmt;
const SortStmt = @import("../../parse_recovery.zig").SortStmt;
const TermStmt = @import("../../parse_recovery.zig").TermStmt;
const MM0Parser = @import("../../parse_recovery.zig").MM0Parser;
const MM0Stmt = @import("../../parse_recovery.zig").MM0Stmt;
const ProofScript = @import("../../proof_script.zig");
const ProofScriptParser = ProofScript.Parser;
const TheoremBlock = ProofScript.TheoremBlock;
const DefItem = ProofScript.DefItem;
const NotationItem = ProofScript.NotationItem;
const TopLevelItem = ProofScript.TopLevelItem;
const Span = ProofScript.Span;
const ProofLine = ProofScript.ProofLine;
const CompilerVars = @import("../vars.zig");
const CompilerDiag = @import("../../diag.zig");
const CompilerContext = @import("../context.zig").CompilerContext;
const KeepChecking = @import("../context.zig").KeepChecking;
const HoleInferenceSink = @import("../context.zig").HoleInferenceSink;
const InlineConclusionSink = @import("../context.zig").InlineConclusionSink;
const DiagnosticSink = @import("../diagnostic_sink.zig").DiagnosticSink;
const Recovery = @import("recovery.zig");
const Common = @import("common.zig");
const TheoryState = @import("../theory_state.zig").TheoryState;
const tactic = @import("../../tactic/api.zig");

const Diagnostic = CompilerDiag.Diagnostic;
const WarningSnapshot = @import("../context.zig").WarningSnapshot;
const TermRecoverySnapshot = Recovery.TermRecoverySnapshot;
const AssertionRecoverySnapshot = Recovery.AssertionRecoverySnapshot;
const ProofItemStream = Common.ProofItemStream;
const analyzeBlock = Common.analyzeBlock;
const isLocalProofItem = Common.isLocalProofItem;
const processAssertion = Common.processAssertion;
const processLocalDefItem = Common.processLocalDefItem;
const processLocalNotationItem = Common.processLocalNotationItem;
const rejectLocalTermReferences = Common.rejectLocalTermReferences;
const validateDefinitionBody = Common.validateDefinitionBody;

const FilledPublicDef = Common.FilledPublicDef;
const InvalidRuleSet = std.StringHashMap(void);

const ProofAnalysisState = struct {
    invalid_rules: InvalidRuleSet,
    invalid_terms: InvalidRuleSet,
    stream: ProofItemStream,
    exhausted: bool = false,
    stream_aborted: bool = false,

    fn init(
        allocator: std.mem.Allocator,
        source: []const u8,
    ) ProofAnalysisState {
        return .{
            .invalid_rules = InvalidRuleSet.init(allocator),
            .invalid_terms = InvalidRuleSet.init(allocator),
            // Lenient: a broken proof line becomes a `ProofLine.incomplete`
            // entry (reported by `checkTheoremBlock`'s incomplete gate)
            // instead of abandoning the whole item, so the block's other
            // lines keep their diagnostics and editor state. The compile
            // path (`run.zig`) stays strict.
            .stream = ProofItemStream.initLenient(allocator, source),
        };
    }
};

const AnalysisState = struct {
    theory: TheoryState,
    invalid_assertions: InvalidRuleSet,
    invalid_terms: InvalidRuleSet,
    proof: ?ProofAnalysisState = null,
    last_stmt: ?MM0Stmt = null,
    /// Set by `visitBlocks`: the walk checks no proof, and calls the
    /// visitor at each of its blocks.
    visit: ?Visit = null,

    fn init(
        allocator: std.mem.Allocator,
        source: []const u8,
        proof_source: ?[]const u8,
        tactics: ?*const tactic.Registry,
    ) !AnalysisState {
        return .{
            .theory = try TheoryState.init(allocator, source, tactics),
            .invalid_assertions = InvalidRuleSet.init(allocator),
            .invalid_terms = InvalidRuleSet.init(allocator),
            .proof = if (proof_source) |proof|
                ProofAnalysisState.init(allocator, proof)
            else
                null,
        };
    }
};

pub fn analyze(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
) !void {
    try analyzeInternal(self, allocator, self.proof_source);
}

pub fn analyzeMm0(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
) !void {
    try analyzeInternal(self, allocator, null);
}

/// Where the walk reaches a block: the theory the block's proof is checked
/// in, and the statement it proves.
pub const BlockPoint = struct {
    theory: *TheoryState,
    assertion: AssertionStmt,

    /// The failed lines a check of one proof alone goes on past.
    pub const PastFailures = union(enum) {
        none,
        all,
        /// Those with these labels.
        of_lines: *const std.StringHashMapUnmanaged(void),
    };

    /// What a check of one proof alone collects and admits.
    pub const Alone = struct {
        holes: ?*HoleInferenceSink = null,
        inline_conclusions: ?*InlineConclusionSink = null,
        /// Admit search placeholders, as an editor's analysis does.
        placeholders: bool = false,
        /// Run the proof's tactic calls; otherwise they are taken for
        /// placeholders, which `placeholders` admits.
        run_tactics: bool = true,
        /// Go on past a line that fails, as an analysis does. Either way
        /// the check fails with the proof's first error.
        past_failures: PastFailures = .none,
        /// Receives the check's diagnostics, which are dropped when null.
        /// It is initialized over the same sources.
        diagnostics: ?*DiagnosticSink = null,
    };

    /// Check `block`, a block of `proof_src`, as the statement's proof. It
    /// need not be the block the walk stopped at, nor `proof_src` the text
    /// that was walked: a rewritten proof is checked in the same theory.
    /// The check is the analysis's own (`analyzeBlock`) in a context of its
    /// own, whose diagnostics are dropped: no check depends on another
    /// proof, so this finds what a whole analysis finds here. Its work is
    /// freed to `allocator` when it returns, as a run frees a theorem's.
    pub fn checkAlone(
        self: BlockPoint,
        allocator: std.mem.Allocator,
        mm0_src: []const u8,
        proof_src: []const u8,
        block: TheoremBlock,
        alone: Alone,
    ) !void {
        const diagnostics = alone.diagnostics orelse try DiagnosticSink.create(allocator, mm0_src, proof_src);
        defer if (alone.diagnostics == null) allocator.destroy(diagnostics);
        var context = CompilerContext.init(mm0_src, proof_src, .none, diagnostics);
        var theorem_scratch = ArenaAllocator.init(allocator);
        defer theorem_scratch.deinit();
        context.theorem_scratch = &theorem_scratch;
        context.hole_inference_sink = alone.holes;
        context.inline_conclusion_sink = alone.inline_conclusions;
        context.allow_search_placeholders = alone.placeholders;
        context.run_tactics = alone.run_tactics;
        // Which failures a whole analysis would report does not matter
        // here, so no rule counts as invalid.
        const no_rules = std.StringHashMap(void).init(allocator);
        switch (alone.past_failures) {
            .none => {},
            .all => context.keep_checking = .{ .invalid_rules = &no_rules },
            .of_lines => |labels| context.keep_checking = .{ .invalid_rules = &no_rules, .only_past = labels },
        }
        try analyzeBlock(&context, allocator, self.theory, self.assertion, block);
    }
};

/// Called by `visitBlocks` once for each of its blocks.
pub const BlockVisitor = struct {
    ctx: *anyopaque,
    /// `index` is the block's place in the list. `reached` is where the
    /// walk reached it, a theory the walk goes on to extend once the call
    /// returns; or why it did not:
    /// `MissingTheorem` or `MissingProofBlock` when the walk never came to
    /// it, `UnavailableDependency` when its theorem names a declaration the
    /// walk dropped, or the error its lemma's statement failed with. An
    /// error returned ends the walk with it.
    visitFn: *const fn (
        ctx: *anyopaque,
        index: usize,
        reached: anyerror!BlockPoint,
    ) anyerror!void,

    fn visit(self: BlockVisitor, index: usize, reached: anyerror!BlockPoint) !void {
        return self.visitFn(self.ctx, index, reached);
    }
};

/// The blocks a walk visits, found by theorem name or by lemma position.
const Visit = struct {
    blocks: []const TheoremBlock,
    visitor: BlockVisitor,
    theorems: std.StringHashMapUnmanaged(usize) = .empty,
    lemmas: std.AutoHashMapUnmanaged(usize, usize) = .empty,
    visited: []bool,

    fn init(
        allocator: std.mem.Allocator,
        blocks: []const TheoremBlock,
        visitor: BlockVisitor,
    ) !Visit {
        var self: Visit = .{
            .blocks = blocks,
            .visitor = visitor,
            .visited = try allocator.alloc(bool, blocks.len),
        };
        @memset(self.visited, false);
        for (blocks, 0..) |block, index| switch (block.kind) {
            // A theorem's proof is its first block; a later one is extra,
            // and the walk never reaches it.
            .theorem => {
                const entry = try self.theorems.getOrPut(allocator, block.name);
                if (!entry.found_existing) entry.value_ptr.* = index;
            },
            .lemma => try self.lemmas.put(allocator, block.span.start, index),
        };
        return self;
    }

    fn reach(self: *Visit, index: usize, reached: anyerror!BlockPoint) !void {
        self.visited[index] = true;
        try self.visitor.visit(index, reached);
    }
};

/// The analysis walk over `mm0_src` and `proof_src`, in a context of its
/// own, calling `visitor` for each of `blocks`, blocks of `proof_src`: at a
/// theorem's block before the statement of the theorem it names, at a
/// lemma before the lemma itself. The walk recovers from broken statements
/// and local items as an analysis does, but checks no proof: a theorem or
/// lemma is in scope whatever its proof did. No line of a proof is read, so
/// the bodies `known_bodies` knows are passed over unparsed. `tactics` is
/// as for `TheoryState.init`. The theory lives on `allocator`.
pub fn visitBlocks(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    blocks: []const TheoremBlock,
    known_bodies: ?ProofScript.KnownBodies,
    tactics: ?*const tactic.Registry,
    visitor: BlockVisitor,
) !void {
    var diagnostics = DiagnosticSink.init(mm0_src, proof_src);
    var context = CompilerContext.init(mm0_src, proof_src, .none, &diagnostics);
    context.tactics = tactics;
    try walkToBlocks(&context, allocator, blocks, known_bodies, visitor);
}

/// `visitBlocks` for the one block `block`, which stops there.
pub fn blockPoint(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    proof_src: []const u8,
    block: TheoremBlock,
    known_bodies: ?ProofScript.KnownBodies,
    tactics: ?*const tactic.Registry,
) !BlockPoint {
    var diagnostics = DiagnosticSink.init(mm0_src, proof_src);
    var context = CompilerContext.init(mm0_src, proof_src, .none, &diagnostics);
    context.tactics = tactics;
    return analyzeToBlock(&context, allocator, block, known_bodies);
}

/// The analysis walk up to `block`, as `visitBlocks` reaches it. Fails
/// as the visitor would be told.
pub fn analyzeToBlock(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    block: TheoremBlock,
    known_bodies: ?ProofScript.KnownBodies,
) !BlockPoint {
    const Stop = struct {
        point: ?BlockPoint = null,

        fn visit(ctx: *anyopaque, _: usize, reached: anyerror!BlockPoint) anyerror!void {
            const stop: *@This() = @ptrCast(@alignCast(ctx));
            stop.point = try reached;
            return error.BlockReached;
        }
    };
    var stop: Stop = .{};
    walkToBlocks(self, allocator, &.{block}, known_bodies, .{
        .ctx = &stop,
        .visitFn = Stop.visit,
    }) catch |err| {
        if (err != error.BlockReached) return err;
        return stop.point.?;
    };
    // The visitor is called for every block, and fails or stops each time.
    unreachable;
}

fn walkToBlocks(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    blocks: []const TheoremBlock,
    known_bodies: ?ProofScript.KnownBodies,
    visitor: BlockVisitor,
) !void {
    // On the allocator, so that the theory outlives a walk the visitor
    // stops.
    const state = try allocator.create(AnalysisState);
    state.* = try AnalysisState.init(
        allocator,
        self.source,
        self.proof_source,
        self.tactics,
    );
    if (state.proof) |*proof| proof.stream.parser.known_bodies = known_bodies;
    state.visit = try Visit.init(allocator, blocks, visitor);
    try walk(self, allocator, state);
    const visit = &state.visit.?;
    for (blocks, visit.visited, 0..) |block, visited, index| {
        if (visited) continue;
        try visit.reach(index, switch (block.kind) {
            .theorem => error.MissingTheorem,
            .lemma => error.MissingProofBlock,
        });
    }
}

fn analyzeInternal(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    proof_source: ?[]const u8,
) !void {
    var state = try AnalysisState.init(allocator, self.source, proof_source, self.tactics);
    if (self.editor.memo) |memo| {
        memo.beginRun(self);
        if (memo.active) if (state.proof) |*proof| {
            proof.stream.parser.known_bodies = memo.knownBodies();
        };
    }
    // Only a walk that reached the end knows which recorded checks the
    // unit still uses.
    var walked = false;
    defer if (self.editor.memo) |memo| memo.endRun(walked);
    // Snapshot pretty-printed statements on every exit path (recovery bails
    // early in several places), while the parser and env are still alive.
    defer if (self.statement_sink) |sink|
        sink.capture(&state.theory.parser, &state.theory.env);
    if (self.unknown_value_sink) |sink| sink.reset();
    try walk(self, allocator, &state);
    walked = true;
}

fn walk(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
) !void {
    if (state.proof) |*proof| {
        self.keep_checking = .{ .invalid_rules = &proof.invalid_rules };
    }
    defer self.keep_checking = null;
    parse_loop: while (true) {
        Common.prepareNextPublicStatement(
            self,
            &state.theory.parser,
            &state.theory.env,
        ) catch |err| {
            if (!recoverFromMm0ParseFailure(self, state, err)) return;
            continue :parse_loop;
        };
        try analyzeDrainAnchoredLocalProofItems(self, allocator, state);
        const header = state.theory.parser.peekNextPublicStmtHeader();
        const next_stmt = Common.nextPublicStatement(
            self,
            &state.theory.parser,
            &state.theory.env,
        ) catch |err| {
            // A theorem skipped here is dropped like one whose dependencies
            // failed: its proof block is passed over, not reported as extra.
            if (header) |skipped| if (skipped.kind == .theorem) {
                if (skipped.name) |name| try markAssertionInvalid(state, name);
            };
            switch (err) {
                // The gap named a proof-local term: report it and skip the
                // statement it anchors on. At end of stream the next round
                // has nothing left to report and ends the walk.
                error.LocalTermInMm0 => recordPrimaryGapFailure(self),
                else => if (!recoverFromMm0ParseFailure(self, state, err)) return,
            }
            continue :parse_loop;
        };
        const stmt = next_stmt orelse break;
        state.last_stmt = stmt;
        try visitTheorem(state, stmt);

        // Taken after the gap's obligations: dropped-annotation warnings
        // belong to the gap, not to the statement that follows, so a failing
        // statement must not roll them back.
        const warnings = WarningSnapshot.capture(self);

        // The statement just parsed claimed a `@vars` token. Report that
        // once and drop the variable, so the statement itself and every one
        // after it are checked as if the token had never been a variable.
        CompilerVars.validateSortVarCollisions(
            &state.theory.parser,
            &state.theory.sort_vars,
        ) catch |err| {
            recordPrimaryStatementFailure(self, stmt, err);
            CompilerVars.dropSortVarCollisions(
                &state.theory.parser,
                &state.theory.sort_vars,
            );
        };
        rejectLocalTermReferences(self, &state.theory.env, stmt) catch |err| {
            warnings.restore(self);
            recordPrimaryStatementFailure(self, stmt, err);
            if (stmt == .assertion) {
                try markAssertionInvalid(state, stmt.assertion.name);
            }
            continue;
        };

        switch (stmt) {
            .sort => |sort_stmt| try analyzeSortStatement(
                self,
                allocator,
                state,
                stmt,
                sort_stmt,
                warnings,
            ),
            .term => |term_stmt| try analyzeTermStatement(
                self,
                allocator,
                state,
                stmt,
                term_stmt,
                warnings,
            ),
            .assertion => |assertion| try analyzeAssertionStatement(
                self,
                allocator,
                state,
                stmt,
                assertion,
                warnings,
            ),
        }
    }

    CompilerVars.validateSortVarCollisions(
        &state.theory.parser,
        &state.theory.sort_vars,
    ) catch |err| {
        if (state.last_stmt) |stmt| {
            recordPrimaryStatementFailure(self, stmt, err);
            return;
        }
        self.setDiagnostic(Common.mm0ParserDiagnosticWithLocalNotes(
            &state.theory.parser,
            &state.theory.env,
            err,
        ));
        return err;
    };

    if (state.proof) |*proof| {
        try analyzeExtraProofBlocks(self, allocator, state, proof);
    }

    try Common.warnIdleAnnotations(self, allocator, &state.theory);
    if (Common.undeclaredLawDiagnostic(&state.theory)) |diag| {
        self.addPrimaryDiagnostic(diag);
    }
}

fn visitTheorem(state: *AnalysisState, stmt: MM0Stmt) !void {
    const visit = if (state.visit) |*found| found else return;
    if (stmt != .assertion) return;
    const assertion = stmt.assertion;
    const index = visit.theorems.get(assertion.name) orelse return;
    if (!Common.assertionDependenciesAvailable(&state.theory.env, assertion)) {
        return visit.reach(index, error.UnavailableDependency);
    }
    try visit.reach(index, BlockPoint{ .theory = &state.theory, .assertion = assertion });
}

fn visitLemma(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    block: TheoremBlock,
) !void {
    const visit = if (state.visit) |*found| found else return;
    if (block.kind != .lemma) return;
    const index = visit.lemmas.get(block.span.start) orelse return;
    const assertion = Common.parseLemmaAssertion(
        self,
        allocator,
        &state.theory.parser,
        block,
    ) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return visit.reach(index, err);
    };
    try visit.reach(index, BlockPoint{ .theory = &state.theory, .assertion = assertion });
}

/// The recovering form of `Common.drainAnchoredLocalProofItems`: a local
/// item that fails to parse is reported and passed over, and one that fails
/// to check is handled by `analyzeLocalProofItem`.
fn analyzeDrainAnchoredLocalProofItems(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
) !void {
    const proof = if (state.proof) |*actual| actual else return;
    const header = state.theory.parser.peekNextPublicStmtHeader() orelse return;
    // Only local items are read ahead: a theorem's block is parsed when its
    // theorem is reached, which reports what is wrong with it there.
    if (!proof.stream.nextLooksLocal()) return;

    var locals = std.ArrayListUnmanaged(TopLevelItem).empty;
    defer locals.deinit(allocator);

    while (true) {
        const found = Common.collectAnchoredLocalProofItems(
            allocator,
            header,
            &proof.stream,
            &locals,
        ) catch |err| {
            self.addPrimaryDiagnostic(CompilerDiag.proofParserDiagnostic(
                &proof.stream.parser,
                header.name,
                err,
            ));
            if (!proof.stream.parser.recoverToNextItemBoundary()) {
                proof.exhausted = true;
                proof.stream.putBackAll(locals.items);
                return;
            }
            continue;
        };
        switch (found) {
            .anchored => for (locals.items) |local| {
                try analyzeLocalProofItem(self, allocator, state, proof, local);
            },
            .unanchored => {},
            .exhausted => proof.exhausted = true,
        }
        return;
    }
}

fn analyzeLocalProofItem(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    proof: *ProofAnalysisState,
    item: TopLevelItem,
) !void {
    switch (item) {
        .block => |block| {
            try visitLemma(self, allocator, state, block);
            try analyzeLocalProofBlock(self, allocator, state, proof, block);
        },
        .def => |def| try analyzeLocalDefItem(
            self,
            allocator,
            state,
            proof,
            def,
        ),
        .notation => |notation| analyzeLocalNotationItem(
            self,
            state,
            proof,
            notation,
        ),
    }
}

fn analyzeLocalNotationItem(
    self: *CompilerContext,
    state: *AnalysisState,
    proof: *ProofAnalysisState,
    item: NotationItem,
) void {
    const warnings = WarningSnapshot.capture(self);
    processLocalNotationItem(
        self,
        &state.theory.parser,
        &state.theory.env,
        item,
    ) catch |err| {
        warnings.restore(self);
        // A def that failed to index has already been reported; notation on
        // it is a consequence, not a second mistake.
        if (proof.invalid_terms.contains(item.name)) {
            self.restoreDiagnostic(null);
            return;
        }
        const diag = self.getDiagnostic() orelse Diagnostic{
            .kind = .generic,
            .err = CompilerDiag.narrowDiagnosticError(err),
            .source = .proof,
            .name = item.name,
            .span = item.name_span,
        };
        self.restoreDiagnostic(null);
        self.addPrimaryDiagnostic(diag);
    };
}

/// A lemma stays in scope when its proof fails, like a theorem (see
/// `analyzeAssertionStatement`). One whose statement fails to parse or
/// register is dropped, and must not leave registry, @fresh or @view
/// entries behind: the failed rule's id goes to the next rule, which would
/// inherit them.
fn analyzeLocalProofBlock(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    proof: *ProofAnalysisState,
    block: TheoremBlock,
) !void {
    const theory = &state.theory;
    const warnings = WarningSnapshot.capture(self);
    const assertion = Common.parseLemmaAssertion(
        self,
        allocator,
        &theory.parser,
        block,
    ) catch |err| {
        warnings.restore(self);
        return dropLocalProofBlock(self, proof, block, err);
    };
    if (state.visit == null) {
        try analyzeProofBlock(self, allocator, theory, proof, assertion, block, block.header_span);
    }
    const snapshot = try AssertionRecoverySnapshot.capture(
        allocator,
        theory,
        block.annotations,
    );
    Common.registerLocalProofBlock(self, allocator, theory, assertion, block) catch |err| {
        warnings.restore(self);
        snapshot.restore(theory);
        return dropLocalProofBlock(self, proof, block, err);
    };
}

/// Check a theorem's or lemma's `block`, recording its failure as one of
/// its diagnostics; `fallback_span` places that failure when the check left
/// none. The block's diagnostics come out in the order of its lines: the
/// check holds back a failed line's error until the block ends, which would
/// put it after the open goals of later lines.
fn analyzeProofBlock(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    theory: *TheoryState,
    proof: *ProofAnalysisState,
    assertion: AssertionStmt,
    block: TheoremBlock,
    fallback_span: Span,
) !void {
    const mark = self.diagnostics.primaryMark();
    analyzeBlock(self, allocator, theory, assertion, block) catch |err| {
        if (err == error.AnalysisInterrupted) return err;
        recordPrimaryProofFailure(
            self,
            &proof.invalid_rules,
            CompilerDiag.theoremDiagnostic(
                assertion.name,
                fallback_span,
                .proof,
                CompilerDiag.narrowDiagnosticError(err),
            ),
        );
    };
    const added = self.diagnostics.primarySince(mark);
    if (added.len > 1) {
        const lines = (try block.withLines(allocator, self.proof_source.?)).lines;
        std.mem.sort(Diagnostic, added, lines, lineBefore);
    }
    self.diagnostics.primarySettled();
}

/// Whether `a` is on an earlier line than `b`; those on one line keep the
/// order they were reported in.
fn lineBefore(lines: []const ProofLine, a: Diagnostic, b: Diagnostic) bool {
    return lineOf(lines, a) < lineOf(lines, b);
}

/// How many of `lines` start at or before `diag`: 0 for the block's header.
/// A diagnostic with no place in the proof comes after every line.
fn lineOf(lines: []const ProofLine, diag: Diagnostic) usize {
    const span = diag.span orelse return std.math.maxInt(usize);
    if (diag.source != .proof) return std.math.maxInt(usize);
    var low: usize = 0;
    var high = lines.len;
    while (low < high) {
        const mid = low + (high - low) / 2;
        if (lines[mid].span.start <= span.start) low = mid + 1 else high = mid;
    }
    return low;
}

fn dropLocalProofBlock(
    self: *CompilerContext,
    proof: *ProofAnalysisState,
    block: TheoremBlock,
    err: anyerror,
) !void {
    recordPrimaryProofFailure(
        self,
        &proof.invalid_rules,
        CompilerDiag.proofBlockDiagnostic(
            block.name,
            block.header_span,
            CompilerDiag.narrowDiagnosticError(err),
        ),
    );
    try proof.invalid_rules.put(block.name, {});
}

fn analyzeLocalDefItem(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    proof: *ProofAnalysisState,
    def: DefItem,
) !void {
    const warnings = WarningSnapshot.capture(self);
    const snapshot = try TermRecoverySnapshot.capture(allocator, &state.theory, def.annotations);
    const parser_term_count = state.theory.parser.core.terms.items.len;

    processLocalDefItem(
        self,
        allocator,
        &state.theory.parser,
        &state.theory.env,
        &state.theory.registry,
        &state.theory.provider_states,
        def,
        null,
    ) catch |err| {
        warnings.restore(self);
        snapshot.restore(&state.theory);
        try Recovery.discardFailedLocalTerm(
            &state.theory.env,
            &state.theory.parser,
            parser_term_count,
            def.name,
        );
        try proof.invalid_terms.put(def.name, {});
        recordPrimaryLocalDefFailure(self, def, err);
        return;
    };
}

fn recordPrimaryLocalDefFailure(
    self: *CompilerContext,
    def: DefItem,
    err: anyerror,
) void {
    const diag = self.getDiagnostic() orelse Diagnostic{
        .kind = .generic,
        .err = CompilerDiag.narrowDiagnosticError(err),
        .source = .proof,
        .name = def.name,
        .span = def.name_span,
    };
    self.restoreDiagnostic(null);
    self.addPrimaryDiagnostic(diag);
}

fn analyzeSortStatement(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    stmt: MM0Stmt,
    sort_stmt: SortStmt,
    warnings: WarningSnapshot,
) !void {
    const sort_vars_snapshot = try Recovery.cloneSortVarRegistry(
        allocator,
        &state.theory.sort_vars,
    );
    Common.registerSort(
        self,
        &state.theory.parser,
        &state.theory.env,
        sort_stmt,
        &state.theory.sort_vars,
    ) catch |err| {
        warnings.restore(self);
        state.theory.sort_vars = sort_vars_snapshot;
        recordPrimaryStatementFailure(self, stmt, err);
    };
}

fn analyzeTermStatement(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    stmt: MM0Stmt,
    term_stmt: TermStmt,
    warnings: WarningSnapshot,
) !void {
    const snapshot = try TermRecoverySnapshot.capture(allocator, &state.theory, state.theory.parser.last_annotations);
    var actual_stmt = term_stmt;
    var proof_body_span: ?Span = null;

    if (term_stmt.is_def and term_stmt.body == null) {
        const filled = try analyzeFillPublicDefBody(self, state, term_stmt);
        if (filled == null) {
            warnings.restore(self);
            snapshot.restore(&state.theory);
            try snapshot.discardTerm(&state.theory.env, term_stmt);
            try state.invalid_terms.put(term_stmt.name, {});
            recordPrimaryStatementFailure(self, stmt, error.InvalidTerm);
            return;
        }
        actual_stmt = filled.?.stmt;
        proof_body_span = filled.?.body_span;
    }

    if (!Common.termDependenciesAvailable(&state.theory.env, actual_stmt)) {
        warnings.restore(self);
        snapshot.restore(&state.theory);
        try snapshot.discardTerm(&state.theory.env, actual_stmt);
        try state.invalid_terms.put(actual_stmt.name, {});
        return;
    }

    validateDefinitionBody(
        self,
        allocator,
        &state.theory.parser,
        &state.theory.env,
        actual_stmt,
        if (proof_body_span != null) .proof else .mm0,
        proof_body_span,
    ) catch |err| {
        warnings.restore(self);
        snapshot.restore(&state.theory);
        try snapshot.discardTerm(&state.theory.env, actual_stmt);
        try state.invalid_terms.put(actual_stmt.name, {});
        recordPrimaryStatementFailure(self, stmt, err);
        return;
    };

    Common.registerTerm(
        self,
        allocator,
        &state.theory.parser,
        &state.theory.env,
        &state.theory.registry,
        &state.theory.provider_states,
        actual_stmt,
        .mm0,
    ) catch |err| {
        warnings.restore(self);
        snapshot.restore(&state.theory);
        try snapshot.discardTerm(&state.theory.env, actual_stmt);
        try state.invalid_terms.put(actual_stmt.name, {});
        recordPrimaryStatementFailure(self, stmt, err);
    };
}

fn analyzeFillPublicDefBody(
    self: *CompilerContext,
    state: *AnalysisState,
    term_stmt: TermStmt,
) !?FilledPublicDef {
    const proof = if (state.proof) |*actual| actual else {
        self.setDiagnostic(CompilerDiag.missingPublicDefBodyDiagnostic(
            term_stmt.name,
            CompilerDiag.mathSpanToSpan(term_stmt.name_span),
        ));
        return null;
    };

    const item = proof.stream.next() catch |err| {
        self.setDiagnostic(CompilerDiag.proofParserDiagnostic(
            &proof.stream.parser,
            term_stmt.name,
            err,
        ));
        if (!proof.stream.parser.recoverToNextItemBoundary()) {
            proof.exhausted = true;
        }
        return null;
    } orelse {
        proof.exhausted = true;
        self.setDiagnostic(CompilerDiag.missingPublicDefBodyDiagnostic(
            term_stmt.name,
            CompilerDiag.mathSpanToSpan(term_stmt.name_span),
        ));
        return null;
    };

    switch (item) {
        .def => |def| {
            return Common.fillFromFillerDefItem(
                self,
                &state.theory.parser,
                term_stmt,
                def,
            ) catch null;
        },
        .block, .notation => {
            proof.stream.putBack(item);
            self.setDiagnostic(CompilerDiag.missingPublicDefBodyDiagnostic(
                term_stmt.name,
                CompilerDiag.mathSpanToSpan(term_stmt.name_span),
            ));
            return null;
        },
    }
}

fn analyzeAssertionStatement(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    stmt: MM0Stmt,
    assertion: AssertionStmt,
    warnings: WarningSnapshot,
) !void {
    if (!Common.assertionDependenciesAvailable(&state.theory.env, assertion)) {
        warnings.restore(self);
        try markAssertionInvalid(state, assertion.name);
        return;
    }

    if (state.proof) |*proof| {
        if (assertion.kind == .theorem and state.visit != null) {
            skipTheoremProof(proof, assertion);
        } else if (assertion.kind == .theorem) {
            // A theorem stays in scope whatever its proof did: later proofs
            // are checked against its statement, so no later check depends
            // on how this one came out (and the check memo need not know).
            const theorem_warnings = try analyzeTheoremProof(
                self,
                allocator,
                state,
                proof,
                assertion,
            );

            const snapshot = try AssertionRecoverySnapshot.capture(
                allocator,
                &state.theory,
                state.theory.parser.last_annotations,
            );
            Common.registerAssertion(
                self,
                allocator,
                &state.theory,
                assertion,
                .mm0,
            ) catch |err| {
                theorem_warnings.restore(self);
                snapshot.restore(&state.theory);
                try markAssertionInvalid(state, assertion.name);
                if (shouldSuppressAssertionMetadataFailure(
                    err,
                    state.theory.parser.last_annotations,
                    &state.invalid_assertions,
                )) {
                    // Drop what the annotation pass reported with it.
                    self.restoreDiagnostic(null);
                } else {
                    recordPrimaryStatementFailure(
                        self,
                        stmt,
                        err,
                    );
                }
                return;
            };
            return;
        }
    }

    const snapshot = try AssertionRecoverySnapshot.capture(
        allocator,
        &state.theory,
        state.theory.parser.last_annotations,
    );
    var no_proof_parser: ?ProofItemStream = null;
    processAssertion(
        self,
        allocator,
        &state.theory,
        &no_proof_parser,
        assertion,
        null,
    ) catch |err| {
        warnings.restore(self);
        snapshot.restore(&state.theory);
        snapshot.rollbackRule(&state.theory.env, assertion.name);
        try markAssertionInvalid(state, assertion.name);
        if (shouldSuppressAssertionMetadataFailure(
            err,
            state.theory.parser.last_annotations,
            &state.invalid_assertions,
        )) {
            // Drop what the annotation pass reported with it.
            self.restoreDiagnostic(null);
        } else {
            recordPrimaryStatementFailure(
                self,
                stmt,
                err,
            );
        }
        return;
    };
}

/// A walk to a block keeps every theorem before it in scope, proved or not:
/// the theorem's proof block is skipped unchecked when it comes next.
fn skipTheoremProof(proof: *ProofAnalysisState, assertion: AssertionStmt) void {
    const item = proof.stream.next() catch {
        // Skipped unchecked, malformed or not; recovering keeps every block
        // after it in reach.
        if (!proof.stream.parser.recoverToNextItemBoundary()) proof.exhausted = true;
        return;
    } orelse return;
    if (item == .block and item.block.kind == .theorem and
        std.mem.eql(u8, item.block.name, assertion.name)) return;
    proof.stream.putBack(item);
}

fn markAssertionInvalid(
    state: *AnalysisState,
    name: []const u8,
) !void {
    try state.invalid_assertions.put(name, {});
    if (state.proof) |*proof| {
        try proof.invalid_rules.put(name, {});
    }
}

/// Check `assertion`'s proof block, reporting what goes wrong. Returns the
/// warnings as they stood before the proof's lines were checked.
fn analyzeTheoremProof(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    proof: *ProofAnalysisState,
    assertion: AssertionStmt,
) !WarningSnapshot {
    const theory = &state.theory;
    const theorem_name_span = CompilerDiag.mathSpanToSpan(assertion.name_span);
    if (proof.stream_aborted) {
        return WarningSnapshot.capture(self);
    }
    if (proof.exhausted and proof.stream.pending.items.len == 0) {
        self.addPrimaryDiagnostic(CompilerDiag.missingProofBlockDiagnostic(
            assertion.name,
            theorem_name_span,
        ));
        return WarningSnapshot.capture(self);
    }

    var saw_parse_error = false;
    // A block no later theorem claims, held while the next item decides
    // what it is: an extra block when this theorem's own block follows,
    // and this theorem's block under a wrong name otherwise. Either way it
    // is reported once and consumed, not offered to every later theorem.
    var stray: ?TheoremBlock = null;
    while (true) {
        const item = proof.stream.next() catch |err| {
            if (stray) |extra| {
                self.addPrimaryDiagnostic(CompilerDiag.extraProofBlockDiagnostic(
                    extra.name,
                    extra.name_span,
                ));
                stray = null;
            }
            const suppressed = shouldSuppressProofParseFailure(
                &proof.stream.parser,
                &proof.invalid_rules,
            );
            if (!suppressed) {
                self.addPrimaryDiagnostic(
                    CompilerDiag.proofParserDiagnostic(
                        &proof.stream.parser,
                        assertion.name,
                        err,
                    ),
                );
                saw_parse_error = true;
            }
            if (!proof.stream.parser.recoverToNextItemBoundary()) {
                proof.exhausted = true;
                if (suppressed) {
                    self.addPrimaryDiagnostic(
                        CompilerDiag.missingProofBlockDiagnostic(
                            assertion.name,
                            theorem_name_span,
                        ),
                    );
                } else {
                    proof.stream_aborted = true;
                }
                return WarningSnapshot.capture(self);
            }
            continue;
        } orelse {
            proof.exhausted = true;
            if (saw_parse_error) {
                proof.stream_aborted = true;
            } else if (stray) |misnamed| {
                reportMisnamedBlock(self, assertion, misnamed);
            } else {
                self.addPrimaryDiagnostic(
                    CompilerDiag.missingProofBlockDiagnostic(
                        assertion.name,
                        theorem_name_span,
                    ),
                );
            }
            return WarningSnapshot.capture(self);
        };

        switch (item) {
            .def => |def| {
                if (stray) |misnamed| reportMisnamedBlock(self, assertion, misnamed);
                self.addPrimaryDiagnostic(
                    CompilerDiag.unexpectedProofDefDiagnostic(
                        def.name,
                        def.name_span,
                    ),
                );
                return WarningSnapshot.capture(self);
            },
            .notation => |notation| {
                if (stray) |misnamed| reportMisnamedBlock(self, assertion, misnamed);
                self.addPrimaryDiagnostic(
                    CompilerDiag.unexpectedProofDefDiagnostic(
                        notation.name,
                        notation.name_span,
                    ),
                );
                return WarningSnapshot.capture(self);
            },
            .block => |block| {
                if (block.kind == .lemma) {
                    try analyzeLocalProofBlock(self, allocator, state, proof, block);
                    continue;
                }

                if (!std.mem.eql(u8, block.name, assertion.name)) {
                    if (proof.invalid_rules.contains(block.name)) {
                        continue;
                    }
                    if (stray == null and !saw_parse_error and
                        !theory.parser.theoremFollows(block.name))
                    {
                        stray = block;
                        continue;
                    }
                    // The block is left for a later theorem. This theorem's
                    // own is the held one under a wrong name, or missing.
                    proof.stream.putBack(item);
                    if (!saw_parse_error) {
                        reportMisnamedBlock(self, assertion, stray orelse block);
                    }
                    return WarningSnapshot.capture(self);
                }
                if (stray) |extra| {
                    self.addPrimaryDiagnostic(CompilerDiag.extraProofBlockDiagnostic(
                        extra.name,
                        extra.name_span,
                    ));
                }

                // The theorem may fail, but the warnings its lines raised (a
                // line citing a failed one, `sorry!`) still stand.
                const warnings = WarningSnapshot.capture(self);
                try analyzeProofBlock(self, allocator, theory, proof, assertion, block, block.name_span);
                return warnings;
            },
        }
    }
}

fn reportMisnamedBlock(
    self: *CompilerContext,
    assertion: AssertionStmt,
    block: TheoremBlock,
) void {
    self.addPrimaryDiagnostic(CompilerDiag.theoremNameMismatchDiagnostic(
        assertion.name,
        block.name,
        block.name_span,
    ));
}

fn analyzeExtraProofBlocks(
    self: *CompilerContext,
    allocator: std.mem.Allocator,
    state: *AnalysisState,
    proof: *ProofAnalysisState,
) !void {
    if (proof.exhausted and proof.stream.pending.items.len == 0) return;

    while (true) {
        const item = proof.stream.next() catch |err| {
            if (!shouldSuppressProofParseFailure(
                &proof.stream.parser,
                &proof.invalid_rules,
            )) {
                self.addPrimaryDiagnostic(
                    CompilerDiag.proofParserDiagnostic(
                        &proof.stream.parser,
                        null,
                        err,
                    ),
                );
            }
            if (!proof.stream.parser.recoverToNextItemBoundary()) {
                return;
            }
            continue;
        } orelse return;

        // Trailing local items (lemmas, local defs) have nothing to anchor to
        // at end of stream, but they are self-contained; process them so they
        // are checked (and, on the compile path, emitted) rather than flagged.
        if (isLocalProofItem(item)) {
            try analyzeLocalProofItem(self, allocator, state, proof, item);
            continue;
        }

        switch (item) {
            .block => |block| {
                if (proof.invalid_rules.contains(block.name)) {
                    continue;
                }
                self.addPrimaryDiagnostic(CompilerDiag.extraProofBlockDiagnostic(
                    block.name,
                    block.name_span,
                ));
            },
            .def => |def| {
                if (proof.invalid_terms.contains(def.name)) {
                    continue;
                }
                self.addPrimaryDiagnostic(CompilerDiag.extraProofDefDiagnostic(
                    def.name,
                    def.name_span,
                ));
            },
            .notation => |notation| {
                if (proof.invalid_terms.contains(notation.name)) {
                    continue;
                }
                self.addPrimaryDiagnostic(CompilerDiag.extraProofDefDiagnostic(
                    notation.name,
                    notation.name_span,
                ));
            },
        }
    }
}

/// Report the `.mm0` parse failure the shared walk just set (falling back
/// to the parser's own diagnostic) and skip to the next statement. False
/// when the parser cannot find one.
fn recoverFromMm0ParseFailure(
    self: *CompilerContext,
    state: *AnalysisState,
    err: anyerror,
) bool {
    const parser = &state.theory.parser;
    const diag = self.getDiagnostic() orelse
        Common.mm0ParserDiagnosticWithLocalNotes(
            parser,
            &state.theory.env,
            CompilerDiag.narrowDiagnosticError(err),
        );
    self.restoreDiagnostic(null);
    self.addPrimaryDiagnostic(diag);
    parser.discardPendingAnnotations();
    parser.recoverToStatementBoundary() catch {
        return false;
    };
    return true;
}

/// Promote the diagnostic a gap obligation set (`nextPublicStatement`
/// always sets one for `error.LocalTermInMm0`).
fn recordPrimaryGapFailure(self: *CompilerContext) void {
    const diag = self.getDiagnostic().?;
    self.restoreDiagnostic(null);
    self.addPrimaryDiagnostic(diag);
}

fn recordPrimaryStatementFailure(
    self: *CompilerContext,
    stmt: MM0Stmt,
    err: anyerror,
) void {
    const diag = self.getDiagnostic() orelse
        CompilerDiag.mm0StatementDiagnostic(
            stmt,
            CompilerDiag.narrowDiagnosticError(err),
        );
    self.restoreDiagnostic(null);
    self.addPrimaryDiagnostic(diag);
}

fn recordPrimaryProofFailure(
    self: *CompilerContext,
    invalid_rules: *const InvalidRuleSet,
    fallback: CompilerDiag.Diagnostic,
) void {
    const diag = self.getDiagnostic() orelse fallback;
    self.restoreDiagnostic(null);
    const keep: KeepChecking = .{ .invalid_rules = invalid_rules };
    if (!keep.reports(diag)) return;
    self.addPrimaryDiagnostic(diag);
}

fn shouldSuppressProofParseFailure(
    proofs: *const ProofScriptParser,
    invalid_rules: *const InvalidRuleSet,
) bool {
    const block_name = proofs.diagnosticBlockName() orelse return false;
    return invalid_rules.contains(block_name);
}

fn shouldSuppressAssertionMetadataFailure(
    err: anyerror,
    annotations: []const []const u8,
    invalid_assertions: *const InvalidRuleSet,
) bool {
    if (err != error.UnknownFallbackRule) return false;

    for (annotations) |ann| {
        var iter = std.mem.tokenizeScalar(u8, ann, ' ');
        const directive = iter.next() orelse continue;
        if (!std.mem.eql(u8, directive, "@fallback")) continue;

        const target_name = iter.next() orelse continue;
        if (iter.next() != null) continue;
        if (invalid_assertions.contains(target_name)) return true;
    }
    return false;
}
