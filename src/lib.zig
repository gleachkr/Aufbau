const std = @import("std");

pub const Arg = @import("./trusted/args.zig").Arg;
pub const Compiler = @import("./frontend/compiler.zig").Compiler;
pub const ArenaAllocator = @import("./frontend/arena_allocator.zig").ArenaAllocator;
pub const ReclaimingAllocator = @import("./frontend/reclaiming_allocator.zig").ReclaimingAllocator;
pub const StatementSink =
    @import("./frontend/statement_sink.zig").StatementSink;
pub const UnknownValueSink = @import("./frontend/compiler.zig").UnknownValueSink;
pub const FoundCalls = @import("./frontend/compiler.zig").FoundCalls;
pub const CheckMemo = @import("./frontend/compiler/check_memo.zig").CheckMemo;
pub const AnalysisInterrupt =
    @import("./frontend/compiler/context.zig").AnalysisInterrupt;
pub const AnalysisProgress =
    @import("./frontend/compiler/context.zig").AnalysisProgress;
pub const CheckScope = @import("./frontend/compiler/context.zig").CheckScope;
pub const DebugConfig = @import("./frontend/debug.zig").DebugConfig;
pub const advertised_channel_list =
    @import("./frontend/debug.zig").advertised_channel_list;
const CompilerDiag = @import("./frontend/diag.zig");
pub const CompilerDiagnostic = CompilerDiag.Diagnostic;
pub const CompilerDiagnosticSeverity = CompilerDiag.DiagnosticSeverity;
pub const CompilerDiagnosticSource = CompilerDiag.DiagnosticSource;
pub const CompilerDiagnosticSpan = @import("./frontend/proof_script.zig").Span;
pub const CompilerDiagnosticPhase = CompilerDiag.DiagnosticPhase;
pub const CompilerDiagnosticNote = CompilerDiag.DiagnosticNote;
pub const CompilerNoteMessage = CompilerDiag.NoteMessage;
pub const compiler_note_name_separator = CompilerDiag.note_name_separator;
pub const CompilerRelatedLabel = CompilerDiag.RelatedLabel;
pub const CompilerLang = CompilerDiag.Lang;
pub const setCompilerLang = CompilerDiag.setLang;
pub const parseCompilerLang = CompilerDiag.parseLang;
pub const compilerNoteHeading = CompilerDiag.noteHeading;
pub const compilerRelatedHeading = CompilerDiag.relatedHeading;
pub const compilerDiagnosticSummary = CompilerDiag.diagnosticSummary;
pub const compilerErrorSummary = CompilerDiag.errorSummary;
pub const allocDiagnosticMessage = CompilerDiag.allocMessage;
pub const renderCompilerDiagnostic = CompilerDiag.renderDiagnostic;
pub const renderCompilerNoteMessage = CompilerDiag.renderNoteMessage;
pub const renderCompilerRelatedLabel = CompilerDiag.renderRelatedLabel;
pub const writeCompilerMissingCongruenceRuleSummary =
    CompilerDiag.writeMissingCongruenceRuleSummary;
pub const writeCompilerDepViolationSummary =
    CompilerDiag.writeDepViolationSummary;
pub const writeCompilerOmittedDiagnosticsSummary =
    CompilerDiag.writeOmittedDiagnosticsSummary;
pub const allocRender = @import("./frontend/text_util.zig").allocRender;
/// Test support: reads `tests/proof_cases/<stem>.<ext>`.
pub const readProofCase =
    @import("./frontend/tactic/fixture.zig").readProofCase;
/// Test support: the trusted MM0 parser and the compiler's in lockstep.
pub const ParserPair = @import("./frontend/parse_agreement.zig").ParserPair;
pub const checkSharedReader =
    @import("./frontend/parse_agreement.zig").checkSharedReader;
pub const Frontend = struct {
    pub const Env = @import("./frontend/env.zig");
    pub const Expr = @import("./frontend/expr.zig");
    /// The tree the compiler's MM0 parser builds.
    pub const ParsedExpr = @import("./frontend/parsed_expr.zig").Expr;
    pub const LspIndex = @import("./frontend/lsp/index.zig");
};

pub const CompilerSupport = struct {
    pub const Analyze = @import("./frontend/compiler/pipeline/analyze.zig");
    pub const CheckedIr = @import("./frontend/checked_ir.zig");
    pub const Context = @import("./frontend/compiler/context.zig");
    pub const DiagnosticSink =
        @import("./frontend/compiler/diagnostic_sink.zig");
    pub const Inference = @import("./frontend/compiler/inference.zig");
    pub const Metadata = @import("./frontend/compiler/metadata.zig");
    pub const Search = @import("./frontend/tactic.zig");
    /// The tactic providers this build was compiled with.
    pub const Tactics = @import("./frontend/tactics.zig");
    pub const SearchDriver = @import("./frontend/search_driver.zig");
    pub const Unpack = @import("./frontend/unpack.zig");
    pub const Views = @import("./frontend/views.zig");
};
pub const DefOps = @import("./frontend/def_ops.zig");
pub const Normalizer = @import("./frontend/normalizer.zig");
pub const PrettyPrint = @import("./frontend/pretty_print.zig");
pub const RewriteRegistry = @import("./frontend/rewrite_registry.zig");
pub const CrossChecker = @import("./trusted/check.zig").CrossChecker;
pub const Expr = @import("./trusted/expressions.zig").Expr;
pub const Header = @import("./trusted/headers.zig").Header;
pub const MAGIC = @import("./trusted/headers.zig").MAGIC;
pub const Heap = @import("./trusted/heap.zig").Heap;
pub const MathSpan = @import("./frontend/parse.zig").MathSpan;
pub const ArgInfo = @import("./trusted/parse.zig").ArgInfo;
pub const AssertionKind = @import("./trusted/parse.zig").AssertionKind;
pub const binderDepsToBoundArgDeps =
    @import("./trusted/parse.zig").binderDepsToBoundArgDeps;
pub const boundArgDepsToBinderDeps =
    @import("./frontend/parse.zig").boundArgDepsToBinderDeps;
pub const MM0Parser = @import("./frontend/parse_recovery.zig").MM0Parser;
pub const Mmb = @import("./trusted/mmb.zig").Mmb;
pub const Index = @import("./trusted/mmb.zig").Index;
pub const Proof = @import("./trusted/proof.zig");
pub const ProofScript = @import("./frontend/proof_script.zig");
pub const Imports = @import("./frontend/imports.zig");
pub const Sort = @import("./trusted/sorts.zig").Sort;
pub const Stack = @import("./trusted/stack.zig").Stack;
pub const Term = @import("./trusted/terms.zig").Term;
pub const Theorem = @import("./trusted/theorems.zig").Theorem;
pub const Verifier = @import("./trusted/verifier.zig").Verifier;

pub const VerificationSession = struct {
    allocator: std.mem.Allocator,
    parsed: Mmb,
    verifier: *Verifier,
    checker: *CrossChecker,

    pub fn init(
        allocator: std.mem.Allocator,
        mm0_src: []const u8,
        mmb_bytes: []const u8,
    ) !VerificationSession {
        const parsed = try Mmb.parse(allocator, mmb_bytes);
        return try initParsed(allocator, mm0_src, parsed);
    }

    pub fn initParsed(
        allocator: std.mem.Allocator,
        mm0_src: []const u8,
        parsed: Mmb,
    ) !VerificationSession {
        var session = VerificationSession{
            .allocator = allocator,
            .parsed = parsed,
            .verifier = undefined,
            .checker = undefined,
        };

        session.verifier = try Verifier.init(
            allocator,
            session.parsed.file_bytes,
            session.parsed.sort_table,
            session.parsed.term_table,
            session.parsed.theorem_table,
            session.parsed.index,
        );
        errdefer session.verifier.deinit(allocator);

        session.checker = try CrossChecker.init(mm0_src, allocator);
        errdefer session.checker.deinit(allocator);

        return session;
    }

    pub fn deinit(self: *VerificationSession) void {
        self.checker.deinit(self.allocator);
        self.verifier.deinit(self.allocator);
    }

    pub fn verify(self: *VerificationSession) !void {
        try self.verifier.verifyProofStream(
            self.parsed.header.p_proof,
            self.checker,
        );
    }
};

pub fn verifyPair(
    allocator: std.mem.Allocator,
    mm0_src: []const u8,
    mmb_bytes: []const u8,
) !void {
    var session = try VerificationSession.init(
        allocator,
        mm0_src,
        mmb_bytes,
    );
    defer session.deinit();

    try session.verify();
}
