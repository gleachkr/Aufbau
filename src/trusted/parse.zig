//! The kernel's MM0 parser: the statements of an `.mm0` file, as the
//! cross-checker compares them with the compiled proof. The compiler reads
//! the same files, and proofs besides, with its own parser
//! (`src/frontend/parse.zig`); nothing here depends on that one.
const std = @import("std");
const Arg = @import("./args.zig").Arg;
const Expr = @import("./expressions.zig").Expr;
const Sort = @import("./sorts.zig").Sort;

/// Highest parsing precedence. Atoms (variables, parenthesized groups) bind at
/// this level.
const MAX_PRECEDENCE = std.math.maxInt(u16);
/// Precedence of bare function application (`f a b`).
const APP_PRECEDENCE: u16 = 1024;
const MAX_SORTS: usize = @import("./constants.zig").MAX_SORTS;
const MAX_MATH_DEPTH = @import("./constants.zig").MAX_MATH_DEPTH;
const PROV_COERCION_IDX: usize = MAX_SORTS;

/// Every error this parser can raise. Declared explicitly — rather than
/// inferred — for two reasons: the recursive math-expression parser needs
/// explicit return types to break its inference cycles anyway, and the
/// declared set is the kernel's error contract, which the untrusted
/// diagnostic layer checks its message catalog against at compile time.
/// The kernel itself never renders these; it emits bare error codes.
pub const ParseError = error{
    AnonymousNotationBinder,
    ArgCountMismatch,
    ArgDependencyOnDummy,
    BinderTokenCollision,
    BoundVarInStrictSort,
    BoundnessMismatch,
    CoercionCycle,
    CoercionDiamond,
    CoercionDiamondToProvable,
    DependentDummyBinder,
    DummyInFreeSort,
    DummyOutsideDef,
    DummyNotationBinder,
    DuplicateAssertionName,
    DuplicateBinder,
    DuplicateHoleAnnotation,
    DuplicateHoleToken,
    DuplicateInfixToken,
    DuplicateUnknownAnnotation,
    DuplicateUnknownPrefix,
    UnknownPrefixCollision,
    DuplicateSort,
    DuplicateTermName,
    ExpectedBinaryOperator,
    ExpectedCloseParen,
    ExpectedFormula,
    ExpectedIdent,
    ExpectedKeyword,
    ExpectedMathStr,
    ExpectedMathToken,
    ExpectedNumber,
    ExpectedString,
    ExpectedUnaryOperator,
    HoleTokenNameCollision,
    IllegalWhitespace,
    InfixPrecOutOfRange,
    InvalidDependency,
    InvalidHoleAnnotation,
    InvalidUnknownAnnotation,
    InvalidNotationToken,
    InvalidNotationVariables,
    MathTooDeep,
    MultiCharacterDelimiter,
    NotProvable,
    NotationFirstTokenConflict,
    NotationMismatch,
    NotationTypeMismatch,
    NullCharacter,
    NumberOutOfRange,
    OutOfMemory,
    Overflow,
    PrecMismatch,
    PrecedenceAssocMismatch,
    PrecedenceMismatch,
    ResultDependencyOnDummy,
    SortMismatch,
    TermInPureSort,
    TooManyBoundVars,
    TooManySorts,
    TooManyTerms,
    TrailingMathTokens,
    UnexpectedChar,
    UnexpectedEOF,
    UnexpectedHypothesisBinder,
    UnexpectedKeyword,
    UnknownMathToken,
    UnknownSort,
    UnknownTerm,
    UnknownVariable,
    UnterminatedMathStr,
    UnterminatedString,
    VariableAfterHypothesis,
};

pub const MM0Stmt = union(enum) {
    sort: SortStmt,
    term: TermStmt,
    assertion: AssertionStmt,
};

pub const SortStmt = struct {
    name: []const u8,
    modifiers: Sort,
};

pub const AssertionKind = enum {
    axiom,
    theorem,
};

pub const TermStmt = struct {
    name: []const u8,
    args: []const ArgInfo,
    arg_exprs: []const *const Expr,
    ret_sort_name: []const u8,
    /// Result-type dependencies, indexed over the bound args in declaration
    /// order (the MMB return-Arg convention), not over all bound binders.
    ret_deps: u55 = 0,
    is_def: bool,
    body: ?*const Expr,
};

pub const AssertionStmt = struct {
    name: []const u8,
    args: []const ArgInfo,
    arg_exprs: []const *const Expr,
    hyps: []const *const Expr,
    concl: *const Expr,
    kind: AssertionKind,
};

pub const ArgInfo = struct {
    sort_name: []const u8,
    bound: bool,
    deps: u55,
};

/// See constants.zig: 55 dep-mask bits means at most 55 bound binders
/// (visible bound binders and hidden dummies together) per declaration.
pub const max_bound_vars = @import("./constants.zig").MAX_BOUND_VARS;

pub const BoundArgDeps = struct {
    /// Mask over the bound args only, in declaration order (MMB Arg space).
    deps: u55,
    /// Input bits that belong to no bound arg, i.e. dummy dependencies.
    dummy_deps: u55,
};

/// `ArgInfo.deps` masks index every bound binder of a declaration in source
/// order, hidden dummies included. MMB `Arg` masks (and `ret_deps`) instead
/// index only the bound args, because a replayed declaration allocates its
/// dummies after all of its args. Compress a binder-space mask into
/// bound-arg space; dependencies on dummies have no bound-arg bit and are
/// returned separately for the caller to reject.
pub fn binderDepsToBoundArgDeps(args: []const ArgInfo, deps: u55) BoundArgDeps {
    var out: u55 = 0;
    var pending = deps;
    var bound_arg_idx: u6 = 0;
    for (args) |arg| {
        if (!arg.bound) continue;
        if (pending & arg.deps != 0) {
            pending &= ~arg.deps;
            out |= @as(u55, 1) << bound_arg_idx;
        }
        bound_arg_idx += 1;
    }
    return .{ .deps = out, .dummy_deps = pending };
}

const TermEnv = struct {
    /// Dependencies over the bound args only, as in MMB.
    args: []const Arg,
    ret_sort: u7,
    /// Over the bound args only, like an MMB return `Arg`.
    ret_deps: u55,
};

const CoercionTag = enum(u8) {
    empty,
    one,
    trans,
    prov,
};

const CoercionRoute = struct {
    tag: CoercionTag = .empty,
    data: u32 = 0,
};

const PrefixLit = union(enum) {
    constant: []const u8,
    variable: PrefixVar,
};

const PrefixVar = struct {
    arg_index: usize,
    prec: u16,
};

const PrefixEnv = struct {
    term_id: u32,
    prec: u16,
    lits: []const PrefixLit,
};

const InfixEnv = struct {
    term_id: u32,
    prec: u16,
    right_assoc: bool,
};

const BinderKind = enum { term, def, assertion };

const TopLevelLead = enum {
    sort,
    term,
    def,
    axiom,
    theorem,
    delimiter,
    prefix,
    infixl,
    infixr,
    notation,
    coercion,
    unknown,
};

const BinderContext = struct {
    vars: std.StringHashMap(*const Expr),
    arg_infos: std.ArrayListUnmanaged(ArgInfo) = .empty,
    arg_exprs: std.ArrayListUnmanaged(*const Expr) = .empty,
    bound_names: std.ArrayListUnmanaged([]const u8) = .empty,

    fn init(allocator: std.mem.Allocator) BinderContext {
        return .{ .vars = std.StringHashMap(*const Expr).init(allocator) };
    }
};

const MathCursor = struct {
    src: []const u8,
    pos: usize = 0,
    left_delims: *const [256]bool,
    right_delims: *const [256]bool,
    lookahead: ?[]const u8 = null,
    // Nesting depth of `parseExpr`, which every recursive cycle of the math
    // parser passes through.
    depth: u32 = 0,

    fn skipWhitespace(self: *MathCursor) void {
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            if (ch == ' ' or ch == '\n' or ch == '\t' or ch == '\r') {
                self.pos += 1;
            } else break;
        }
    }

    fn readToken(self: *MathCursor) ?[]const u8 {
        self.skipWhitespace();
        if (self.pos >= self.src.len) return null;

        const start = self.pos;
        while (self.pos < self.src.len) {
            const ch = self.src[self.pos];
            self.pos += 1;
            if (self.left_delims[ch]) break;
            if (self.pos >= self.src.len) break;
            const next_ch = self.src[self.pos];
            if (next_ch == ' ' or next_ch == '\n' or next_ch == '\t' or
                next_ch == '\r')
            {
                break;
            }
            if (self.right_delims[next_ch]) break;
        }
        const end = self.pos;
        self.skipWhitespace();
        return self.src[start..end];
    }

    fn peek(self: *MathCursor) ?[]const u8 {
        if (self.lookahead == null) {
            self.lookahead = self.readToken();
        }
        return self.lookahead;
    }

    fn next(self: *MathCursor) ?[]const u8 {
        const token = self.peek();
        self.lookahead = null;
        return token;
    }
};

pub const MM0Parser = struct {
    src: []const u8,
    pos: usize,
    allocator: std.mem.Allocator,
    sort_names: std.StringHashMap(u8),
    term_names: std.StringHashMap(u32),
    // Names of the axioms and theorems declared so far.
    assertion_names: std.StringHashMap(void),
    sort_infos: std.ArrayListUnmanaged(Sort),
    terms: std.ArrayListUnmanaged(TermEnv),
    prefix_notations: std.StringHashMap(PrefixEnv),
    infix_notations: std.StringHashMap(InfixEnv),
    formula_markers: std.StringHashMap(void),
    // Global notation checks tracked as declarations are parsed.
    token_precs: std.StringHashMap(u16),
    infix_assoc: std.AutoHashMap(u16, bool),
    leading_tokens: std.StringHashMap(void),
    infixy_tokens: std.StringHashMap(void),
    // For each source sort, store either a direct coercion, a transitive
    // hop through another sort, or a route to the provable target slot.
    coercion_table: [MAX_SORTS][MAX_SORTS + 1]CoercionRoute,
    left_delims: [256]bool,
    right_delims: [256]bool,

    pub fn init(src: []const u8, allocator: std.mem.Allocator) MM0Parser {
        return .{
            .src = src,
            .pos = 0,
            .allocator = allocator,
            .sort_names = std.StringHashMap(u8).init(allocator),
            .term_names = std.StringHashMap(u32).init(allocator),
            .assertion_names = std.StringHashMap(void).init(allocator),
            .sort_infos = .empty,
            .terms = .empty,
            .prefix_notations = std.StringHashMap(PrefixEnv).init(allocator),
            .infix_notations = std.StringHashMap(InfixEnv).init(allocator),
            .formula_markers = std.StringHashMap(void).init(allocator),
            .token_precs = std.StringHashMap(u16).init(allocator),
            .infix_assoc = std.AutoHashMap(u16, bool).init(allocator),
            .leading_tokens = std.StringHashMap(void).init(allocator),
            .infixy_tokens = std.StringHashMap(void).init(allocator),
            .coercion_table = std.mem.zeroes(
                [MAX_SORTS][MAX_SORTS + 1]CoercionRoute,
            ),
            .left_delims = @splat(false),
            .right_delims = @splat(false),
        };
    }

    /// Fails on a byte MM0 does not allow (`scanToStatementEnd`) from
    /// `pos` through the `;` that ends the next statement. MM0 whitespace
    /// is only ' ' and '\n' (specs/mm0.md), and mm0-c rejects the others.
    /// The spec lets a comment hold a NUL, but mm0-c refuses one anywhere
    /// in its input, so this verifier does too. Each statement is checked
    /// here before it is parsed.
    ///
    /// Every byte is checked because no statement's parse reads past the
    /// `;` found here: `;` only ever ends a statement, the parser skips
    /// math strings, strings and comments as `scanToStatementEnd` does,
    /// and a parse stops at its `;` (`expectStatementEnd`), so the next
    /// check starts where this statement ended.
    fn checkWhitechars(self: *MM0Parser) WhitecharError!void {
        var end = self.pos;
        const ch = scanToStatementEnd(self.src, &end).illegal orelse return;
        return if (ch == 0) error.NullCharacter else error.IllegalWhitespace;
    }

    const WhitecharError = error{ IllegalWhitespace, NullCharacter };

    /// The next public statement, or null at the end of the file. Notation
    /// and coercion declarations before it are processed on the way, so
    /// later math strings are parsed with the correct grammar.
    pub fn next(self: *MM0Parser) ParseError!?MM0Stmt {
        while (true) {
            try self.checkWhitechars();
            self.skipWhitespaceAndComments();
            if (self.pos >= self.src.len) return null;

            const word = self.peekIdent() orelse return error.UnexpectedChar;
            switch (classifyLead(word)) {
                .sort => return .{ .sort = try self.parseSortStmt() },
                .term => return .{ .term = try self.parseTermStmt(false) },
                .def => return .{ .term = try self.parseTermStmt(true) },
                .axiom => return .{ .assertion = try self.parseAssertionStmt(.axiom) },
                .theorem => return .{ .assertion = try self.parseAssertionStmt(.theorem) },
                .delimiter => try self.parseDelimiterStmt(),
                .prefix => try self.parseSimpleNotationStmt(.prefix),
                .infixl => try self.parseSimpleNotationStmt(.infixl),
                .infixr => try self.parseSimpleNotationStmt(.infixr),
                .notation => if (!try self.parseBareNotationMarker()) {
                    try self.parseGeneralNotationStmt();
                },
                .coercion => try self.parseCoercionStmt(),
                .unknown => return error.UnexpectedKeyword,
            }
        }
    }

    fn parseSortStmt(self: *MM0Parser) !SortStmt {
        var modifiers = Sort{};
        while (true) {
            self.skipWhitespaceAndComments();
            const word = self.peekIdent() orelse return error.ExpectedIdent;
            if (std.mem.eql(u8, word, "pure")) {
                _ = self.consumeIdent();
                modifiers.pure = true;
            } else if (std.mem.eql(u8, word, "strict")) {
                _ = self.consumeIdent();
                modifiers.strict = true;
            } else if (std.mem.eql(u8, word, "provable")) {
                _ = self.consumeIdent();
                modifiers.provable = true;
            } else if (std.mem.eql(u8, word, "free")) {
                _ = self.consumeIdent();
                modifiers.free = true;
            } else if (std.mem.eql(u8, word, "sort")) {
                _ = self.consumeIdent();
                const name = try self.consumeRequiredIdent();
                try self.expectStatementEnd();
                if (self.sort_names.contains(name)) return error.DuplicateSort;
                const sort_id = try self.nextSortId();
                try self.sort_names.put(name, sort_id);
                try self.sort_infos.append(self.allocator, modifiers);
                if (modifiers.provable) {
                    try self.registerProvableSort(sort_id);
                }
                return .{
                    .name = name,
                    .modifiers = modifiers,
                };
            } else {
                return error.UnexpectedKeyword;
            }
        }
    }

    fn parseTermStmt(self: *MM0Parser, is_def: bool) !TermStmt {
        _ = self.consumeIdent();
        const name = try self.consumeRequiredIdent();

        var ctx = BinderContext.init(self.allocator);
        self.skipWhitespaceAndComments();
        try self.parseBinders(&ctx, if (is_def) .def else .term);

        try self.expect(':');
        // Sorts, terms and assertions are separate namespaces; the formal
        // spec (examples/mm0.mm0, `TermOk`) wants a term or def name unused.
        if (self.term_names.contains(name)) return error.DuplicateTermName;
        const ret_info = try self.parseTermType(&ctx);
        const ret_sort_name = ret_info.sort_name;
        const ret_sort = try self.lookupSortId(ret_sort_name);
        // mm0.md: no `term` (or `def`) may target a `pure` sort.
        if (self.sort_infos.items[ret_sort].pure) return error.TermInPureSort;

        var body: ?*const Expr = null;
        self.skipWhitespaceAndComments();
        if (is_def and self.peek() == '=') {
            self.pos += 1;
            const math = try self.readMathString();
            const expr = try self.parseMathString(math, &ctx.vars);
            body = try self.coerceExpr(expr, ret_sort);
        }

        self.skipWhitespaceAndComments();
        try self.expectStatementEnd();

        const arg_slice = try ctx.arg_infos.toOwnedSlice(self.allocator);
        const arg_exprs = try ctx.arg_exprs.toOwnedSlice(self.allocator);

        // `parseSortExpr` yields dependency bits over all bound binders in
        // declaration order, dummies included. The result type may only
        // depend on bound *args*, and MMB indexes its return-Arg deps over
        // those, so remap and reject anything left over (a dummy).
        const remapped = binderDepsToBoundArgDeps(arg_slice, ret_info.deps);
        if (remapped.dummy_deps != 0) return error.ResultDependencyOnDummy;
        // The same holds for each argument type, e.g. `(.y: s) (a: wff y)`.
        for (arg_slice) |arg| {
            if (binderDepsToBoundArgDeps(arg_slice, arg.deps).dummy_deps != 0) {
                return error.ArgDependencyOnDummy;
            }
        }
        const ret_deps = remapped.deps;
        const term_id = try self.nextTermId();
        const term_args = try self.buildTermArgs(arg_slice);
        try self.terms.append(self.allocator, .{
            .args = term_args,
            .ret_sort = ret_sort,
            .ret_deps = ret_deps,
        });
        try self.term_names.put(name, term_id);

        return .{
            .name = name,
            .args = arg_slice,
            .arg_exprs = arg_exprs,
            .ret_sort_name = ret_sort_name,
            .ret_deps = ret_deps,
            .is_def = is_def,
            .body = body,
        };
    }

    fn parseAssertionStmt(self: *MM0Parser, kind: AssertionKind) !AssertionStmt {
        _ = self.consumeIdent();
        const name = try self.consumeRequiredIdent();

        var ctx = BinderContext.init(self.allocator);
        var hyps_rev: std.ArrayListUnmanaged(*const Expr) = .empty;
        self.skipWhitespaceAndComments();
        try self.parseBindersWithHyps(&ctx, &hyps_rev, .assertion);

        try self.expect(':');
        // The formal spec keeps no assertion names, but mm0-c and mm0-rs
        // reject a repeated one, and a verifier may accept less.
        if (self.assertion_names.contains(name)) return error.DuplicateAssertionName;
        const concl = try self.parseAssertionTail(&ctx, &hyps_rev);

        self.skipWhitespaceAndComments();
        if (self.peek() == '=') {
            try self.skipToSemicolon();
        } else {
            try self.expectStatementEnd();
        }
        try self.assertion_names.put(name, {});

        return .{
            .name = name,
            .args = try ctx.arg_infos.toOwnedSlice(self.allocator),
            .arg_exprs = try ctx.arg_exprs.toOwnedSlice(self.allocator),
            .hyps = try hyps_rev.toOwnedSlice(self.allocator),
            .concl = concl,
            .kind = kind,
        };
    }

    fn parseAssertionTail(
        self: *MM0Parser,
        ctx: *BinderContext,
        hyps_rev: *std.ArrayListUnmanaged(*const Expr),
    ) !*const Expr {
        while (true) {
            self.skipWhitespaceAndComments();
            if (self.peek() == '$') {
                const formula = try self.parseFormulaMathString(&ctx.vars);
                self.skipWhitespaceAndComments();
                if (self.peek() == '>') {
                    self.pos += 1;
                    try hyps_rev.append(self.allocator, formula);
                    continue;
                }
                return formula;
            }

            // Arrow-tail face of the same mm0-c rule (parser.c:466): once a
            // hypothesis has appeared — as a binder or an earlier tail
            // formula — only formulas may follow.
            if (hyps_rev.items.len != 0) return error.VariableAfterHypothesis;

            const arg = try self.parseSortExpr(ctx.bound_names.items);
            const expr = try self.makeVariable(arg.sort_name, arg.bound, arg.deps);
            try ctx.arg_infos.append(self.allocator, arg);
            try ctx.arg_exprs.append(self.allocator, expr);
            self.skipWhitespaceAndComments();
            if (self.peek() != '>') return error.ExpectedFormula;
            self.pos += 1;
        }
    }

    fn parseBinders(
        self: *MM0Parser,
        ctx: *BinderContext,
        kind: BinderKind,
    ) !void {
        var ignore_hyps: std.ArrayListUnmanaged(*const Expr) = .empty;
        try self.parseBindersWithHyps(ctx, &ignore_hyps, kind);
        if (ignore_hyps.items.len != 0) return error.UnexpectedHypothesisBinder;
    }

    fn parseBindersWithHyps(
        self: *MM0Parser,
        ctx: *BinderContext,
        hyps_rev: *std.ArrayListUnmanaged(*const Expr),
        kind: BinderKind,
    ) !void {
        while (self.peek() == '(' or self.peek() == '{') {
            const is_bound = self.src[self.pos] == '{';
            const close: u8 = if (is_bound) '}' else ')';
            self.pos += 1;
            self.skipWhitespaceAndComments();

            var names: std.ArrayListUnmanaged([]const u8) = .empty;
            var is_dummy_buf: std.ArrayListUnmanaged(bool) = .empty;
            while (true) {
                self.skipWhitespaceAndComments();
                if (self.peek() == ':') break;
                const is_dummy = self.peek() == '.';
                if (is_dummy) self.pos += 1;
                const ident = try self.consumeRequiredIdent();
                // mm0-c: "dummies are only allowed in defs".
                if (is_dummy and kind != .def) return error.DummyOutsideDef;
                // A binder whose name is also a declared math token is
                // ambiguous: inside a math string that token is lexed as the
                // constant/operator, so the binder becomes unreferenceable and
                // the file is non-portable (mm0-c resolves it to the constant
                // and rejects).
                if (self.token_precs.contains(ident)) return error.BinderTokenCollision;
                try names.append(self.allocator, ident);
                try is_dummy_buf.append(self.allocator, is_dummy);
            }
            self.pos += 1;
            self.skipWhitespaceAndComments();

            if (!is_bound and kind == .assertion and self.peek() == '$') {
                const hyp = try self.parseFormulaMathString(&ctx.vars);
                self.skipWhitespaceAndComments();
                try self.expect(close);
                for (names.items) |_| {
                    try hyps_rev.append(self.allocator, hyp);
                }
                self.skipWhitespaceAndComments();
                continue;
            }

            // mm0-c requires every hypothesis to come after all variable
            // binders ("hypotheses must follow variables", parser.c:414);
            // accepting the interleaved form here would produce .mm0 files
            // other verifiers reject.
            if (hyps_rev.items.len != 0) return error.VariableAfterHypothesis;

            const arg = try self.parseBinderType(ctx.bound_names.items, is_bound);
            self.skipWhitespaceAndComments();
            try self.expect(close);

            const sort = self.sort_infos.items[try self.lookupSortId(arg.sort_name)];
            for (names.items, is_dummy_buf.items) |name, is_dummy| {
                // mm0-c: "variable shadowing is not allowed".
                if (!std.mem.eql(u8, name, "_") and ctx.vars.contains(name)) {
                    return error.DuplicateBinder;
                }
                // mm0-c: "dummies should not have dependencies". A dummy
                // gets its own bit; listed deps would be silently dropped.
                // (A curly group's `arg.deps` is its own bit, not a list.)
                if (is_dummy and !is_bound and arg.deps != 0) return error.DependentDummyBinder;
                const treat_as_bound = is_bound or is_dummy;
                if (treat_as_bound and
                    ctx.bound_names.items.len >= max_bound_vars)
                {
                    return error.TooManyBoundVars;
                }
                // mm0.md sort modifiers: a `strict` sort has no bound or
                // dummy variables, and a `free` sort has no dummies.
                if (treat_as_bound and sort.strict) return error.BoundVarInStrictSort;
                if (is_dummy and sort.free) return error.DummyInFreeSort;
                const actual_arg = if (treat_as_bound)
                    ArgInfo{
                        .sort_name = arg.sort_name,
                        .bound = true,
                        .deps = @as(u55, 1) << @intCast(ctx.bound_names.items.len),
                    }
                else
                    arg;
                const expr = try self.makeVariable(
                    actual_arg.sort_name,
                    actual_arg.bound,
                    actual_arg.deps,
                );
                if (treat_as_bound) {
                    try ctx.bound_names.append(self.allocator, name);
                }
                if (!std.mem.eql(u8, name, "_")) {
                    try ctx.vars.put(name, expr);
                }
                if (!is_dummy) {
                    try ctx.arg_infos.append(self.allocator, actual_arg);
                    try ctx.arg_exprs.append(self.allocator, expr);
                }
            }
            self.skipWhitespaceAndComments();
        }
    }

    fn parseBinderType(
        self: *MM0Parser,
        bound_names: []const []const u8,
        is_bound: bool,
    ) !ArgInfo {
        self.skipWhitespaceAndComments();
        const sort = try self.consumeRequiredIdent();
        _ = try self.lookupSortId(sort);
        if (is_bound) {
            const bv_index = bound_names.len;
            if (bv_index >= max_bound_vars) return error.TooManyBoundVars;
            return .{
                .sort_name = sort,
                .bound = true,
                .deps = @as(u55, 1) << @intCast(bv_index),
            };
        }

        var deps: u55 = 0;
        while (true) {
            self.skipWhitespaceAndComments();
            const ch = self.peek();
            if (ch == ')' or ch == '}' or ch == 0) break;
            const dep_name = self.consumeIdent() orelse break;
            deps |= try lookupBoundDep(bound_names, dep_name);
        }
        return .{ .sort_name = sort, .bound = false, .deps = deps };
    }

    fn parseSortExpr(
        self: *MM0Parser,
        bound_names: []const []const u8,
    ) !ArgInfo {
        self.skipWhitespaceAndComments();
        const sort = try self.consumeRequiredIdent();
        _ = try self.lookupSortId(sort);

        var deps: u55 = 0;
        while (true) {
            self.skipWhitespaceAndComments();
            const ch = self.peek();
            if (ch == '>' or ch == ';' or ch == '=' or ch == ')' or
                ch == '}' or ch == 0)
                break;
            const dep_name = try self.consumeRequiredIdent();
            deps |= try lookupBoundDep(bound_names, dep_name);
        }

        return .{ .sort_name = sort, .bound = false, .deps = deps };
    }

    fn parseTermType(self: *MM0Parser, ctx: *BinderContext) !ArgInfo {
        var current = try self.parseSortExpr(ctx.bound_names.items);
        while (true) {
            self.skipWhitespaceAndComments();
            if (self.peek() != '>') break;
            self.pos += 1;
            const expr = try self.makeVariable(current.sort_name, current.bound, current.deps);
            try ctx.arg_infos.append(self.allocator, current);
            try ctx.arg_exprs.append(self.allocator, expr);
            current = try self.parseSortExpr(ctx.bound_names.items);
        }
        return current;
    }

    fn parseDelimiterStmt(self: *MM0Parser) !void {
        _ = self.consumeIdent();
        const left_or_both = try self.readMathString();
        self.skipWhitespaceAndComments();
        if (self.peek() == ';') {
            try self.registerDelimiters(left_or_both, true, true);
            self.pos += 1;
            return;
        }
        const right = try self.readMathString();
        try self.registerDelimiters(left_or_both, true, false);
        try self.registerDelimiters(right, false, true);
        self.skipWhitespaceAndComments();
        try self.expectStatementEnd();
    }

    fn parseSimpleNotationStmt(
        self: *MM0Parser,
        kind: enum { prefix, infixl, infixr },
    ) !void {
        _ = self.consumeIdent();
        self.skipWhitespaceAndComments();
        const name = try self.consumeRequiredIdent();
        const term_id = try self.lookupTermId(name);
        const term = self.terms.items[term_id];

        self.skipWhitespaceAndComments();
        try self.expect(':');
        const token = try self.readConstantToken();
        self.skipWhitespaceAndComments();
        const kw = try self.consumeRequiredIdent();
        if (!std.mem.eql(u8, kw, "prec")) return error.ExpectedKeyword;
        const prec = try self.parsePrecedence();
        self.skipWhitespaceAndComments();
        try self.expectStatementEnd();

        try self.registerTokenPrec(token, prec);

        switch (kind) {
            .prefix => {
                try self.registerLeadingToken(token);
                var lits: std.ArrayListUnmanaged(PrefixLit) = .empty;
                if (term.args.len > 0) {
                    for (term.args, 0..) |_, idx| {
                        try lits.append(self.allocator, .{ .variable = .{
                            .arg_index = idx,
                            .prec = if (idx + 1 == term.args.len) prec else MAX_PRECEDENCE,
                        } });
                    }
                    // The final argument parses at the operator's own
                    // precedence, so this level is right-associative; an
                    // infixl at the same level would make the grammar
                    // ambiguous (mm0-c parser.c:728).
                    try self.registerInfixAssoc(prec, true);
                }
                const lit_slice = try lits.toOwnedSlice(self.allocator);
                try self.prefix_notations.put(token, .{
                    .term_id = term_id,
                    .prec = prec,
                    .lits = lit_slice,
                });
            },
            .infixl, .infixr => {
                try self.registerInfixyToken(token);
                if (term.args.len != 2) return error.ExpectedBinaryOperator;
                if (prec >= MAX_PRECEDENCE - 1) return error.InfixPrecOutOfRange;
                try self.registerInfixAssoc(prec, kind == .infixr);
                try self.registerInfixNotation(term_id, token, prec, kind == .infixr);
            },
        }
    }

    fn parseBareNotationMarker(self: *MM0Parser) !bool {
        const saved_pos = self.pos;
        _ = self.consumeIdent();
        self.skipWhitespaceAndComments();
        if (self.peek() != '"') {
            self.pos = saved_pos;
            return false;
        }
        const token = try self.readQuotedString();
        self.skipWhitespaceAndComments();
        try self.expectStatementEnd();
        try self.formula_markers.put(token, {});
        return true;
    }

    fn parseGeneralNotationStmt(self: *MM0Parser) !void {
        _ = self.consumeIdent();
        self.skipWhitespaceAndComments();
        const name = try self.consumeRequiredIdent();
        const term_id = try self.lookupTermId(name);
        const term = self.terms.items[term_id];
        // mm0-c reads these binders as the term's own (`binders`), so each
        // must have the term's type for its argument: the same sort and
        // boundness, depending on the same earlier bound binders.
        var var_names = std.StringHashMap(usize).init(self.allocator);
        var bound_names: std.ArrayListUnmanaged([]const u8) = .empty;
        var arg_index: usize = 0;
        while (self.peek() == '(' or self.peek() == '{') {
            const is_bound = self.src[self.pos] == '{';
            const close: u8 = if (is_bound) '}' else ')';
            self.pos += 1;
            self.skipWhitespaceAndComments();

            var names: std.ArrayListUnmanaged([]const u8) = .empty;
            while (true) {
                self.skipWhitespaceAndComments();
                if (self.peek() == ':') break;
                const is_dummy = self.peek() == '.';
                if (is_dummy) self.pos += 1;
                const ident = try self.consumeRequiredIdent();
                if (is_dummy) return error.DummyNotationBinder;
                if (std.mem.eql(u8, ident, "_")) return error.AnonymousNotationBinder;
                try names.append(self.allocator, ident);
            }
            self.pos += 1;
            const arg = try self.parseBinderType(bound_names.items, is_bound);
            const sort = try self.lookupSortId(arg.sort_name);
            self.skipWhitespaceAndComments();
            try self.expect(close);
            for (names.items) |binder| {
                if (var_names.contains(binder)) return error.DuplicateBinder;
                if (arg_index >= term.args.len) return error.InvalidNotationVariables;
                const want = term.args[arg_index];
                if (want.bound != is_bound or want.sort != sort) return error.NotationTypeMismatch;
                // A bound binder's own bit. Every earlier bound binder
                // matched a bound arg of the term, which has at most
                // `max_bound_vars`, so the shift fits.
                const deps = if (is_bound)
                    @as(u55, 1) << @intCast(bound_names.items.len)
                else
                    arg.deps;
                if (want.deps != deps) return error.NotationTypeMismatch;
                if (is_bound) try bound_names.append(self.allocator, binder);
                try var_names.put(binder, arg_index);
                arg_index += 1;
            }
        }

        self.skipWhitespaceAndComments();
        try self.expect(':');
        self.skipWhitespaceAndComments();
        const ret = try self.parseSortExpr(bound_names.items);
        if (try self.lookupSortId(ret.sort_name) != term.ret_sort or
            ret.deps != term.ret_deps)
        {
            return error.NotationTypeMismatch;
        }
        self.skipWhitespaceAndComments();
        try self.expect('=');

        if (arg_index != term.args.len) return error.InvalidNotationVariables;
        const arg_coverage = try self.allocator.alloc(bool, term.args.len);
        defer self.allocator.free(arg_coverage);
        @memset(arg_coverage, false);

        const first = try self.parsePrecConstant();
        // Only the first constant is a leading token. Later constants become
        // infixy only when they immediately follow a variable.
        try self.registerTokenPrec(first.token, first.prec);
        try self.registerLeadingToken(first.token);
        var lits: std.ArrayListUnmanaged(PrefixLit) = .empty;
        var pending_var_index: ?usize = null;
        while (true) {
            self.skipWhitespaceAndComments();
            if (self.peek() == ';') break;
            if (self.peek() == '(') {
                const cnst = try self.parsePrecConstant();
                try self.registerTokenPrec(cnst.token, cnst.prec);
                try lits.append(self.allocator, .{ .constant = cnst.token });
                if (pending_var_index) |idx| {
                    if (cnst.prec >= MAX_PRECEDENCE - 1) return error.InfixPrecOutOfRange;
                    try self.registerInfixyToken(cnst.token);
                    lits.items[idx].variable.prec = cnst.prec + 1;
                    pending_var_index = null;
                }
            } else {
                const ident = try self.consumeRequiredIdent();
                const mapped = var_names.get(ident) orelse return error.UnknownVariable;
                if (mapped >= arg_coverage.len or arg_coverage[mapped]) {
                    return error.InvalidNotationVariables;
                }
                arg_coverage[mapped] = true;
                try lits.append(self.allocator, .{ .variable = .{
                    .arg_index = mapped,
                    .prec = MAX_PRECEDENCE,
                } });
                pending_var_index = lits.items.len - 1;
            }
        }
        if (pending_var_index) |idx| {
            lits.items[idx].variable.prec = first.prec;
            // A trailing variable slot parses at the notation's own
            // precedence, so this level is right-associative, exactly as
            // for prefix operators (mm0-c parser.c:801).
            try self.registerInfixAssoc(first.prec, true);
        }
        for (arg_coverage) |seen| {
            if (!seen) return error.InvalidNotationVariables;
        }

        try self.expectStatementEnd();
        const lit_slice = try lits.toOwnedSlice(self.allocator);
        try self.prefix_notations.put(first.token, .{
            .term_id = term_id,
            .prec = first.prec,
            .lits = lit_slice,
        });
    }

    fn parseCoercionStmt(self: *MM0Parser) !void {
        _ = self.consumeIdent();
        self.skipWhitespaceAndComments();
        const name = try self.consumeRequiredIdent();
        const term_id = try self.lookupTermId(name);
        const term = self.terms.items[term_id];
        if (term.args.len != 1) return error.ExpectedUnaryOperator;

        self.skipWhitespaceAndComments();
        try self.expect(':');
        self.skipWhitespaceAndComments();
        const src = try self.lookupSortId(try self.consumeRequiredIdent());
        self.skipWhitespaceAndComments();
        try self.expect('>');
        self.skipWhitespaceAndComments();
        const dst = try self.lookupSortId(try self.consumeRequiredIdent());
        self.skipWhitespaceAndComments();
        try self.expectStatementEnd();

        try self.registerCoercion(src, dst, term_id);
    }

    fn registerInfixNotation(
        self: *MM0Parser,
        term_id: u32,
        token: []const u8,
        prec: u16,
        right_assoc: bool,
    ) !void {
        // Two `infixl`/`infixr` declarations of one token would generate two
        // productions differing only in the term constructor, so a math string
        // using it has two parses. mm0-rs rejects the collision.
        // Interior `notation` constants are not affected: they stay reusable,
        // because they are matched positionally rather than dispatched on.
        if (self.infix_notations.contains(token)) return error.DuplicateInfixToken;
        try self.infix_notations.put(token, .{
            .term_id = term_id,
            .prec = prec,
            .right_assoc = right_assoc,
        });
    }

    fn parseFormulaMathString(
        self: *MM0Parser,
        vars: *const std.StringHashMap(*const Expr),
    ) ParseError!*const Expr {
        const math = try self.readMathString();
        return try self.coerceExprToProvable(try self.parseMathString(math, vars));
    }

    fn parseMathString(
        self: *MM0Parser,
        math: []const u8,
        vars: *const std.StringHashMap(*const Expr),
    ) ParseError!*const Expr {
        var cursor = MathCursor{
            .src = math,
            .left_delims = &self.left_delims,
            .right_delims = &self.right_delims,
        };
        const expr = try self.parseExpr(&cursor, vars, 0);
        if (cursor.peek() != null) return error.TrailingMathTokens;
        return expr;
    }

    fn parseExpr(
        self: *MM0Parser,
        cursor: *MathCursor,
        vars: *const std.StringHashMap(*const Expr),
        min_prec: u16,
    ) ParseError!*const Expr {
        if (cursor.depth >= MAX_MATH_DEPTH) return error.MathTooDeep;
        cursor.depth += 1;
        defer cursor.depth -= 1;
        var lhs = try self.parsePrefixExpr(cursor, vars, min_prec);
        while (true) {
            const token = cursor.peek() orelse break;
            const infix = self.infix_notations.get(token) orelse break;
            if (infix.prec < min_prec) break;
            _ = cursor.next();
            const rhs_prec = if (infix.right_assoc)
                infix.prec
            else
                try std.math.add(u16, infix.prec, 1);
            const rhs = try self.parseExpr(cursor, vars, rhs_prec);
            lhs = try self.applyTerm(infix.term_id, &.{ lhs, rhs });
        }
        return lhs;
    }

    fn parsePrefixExpr(
        self: *MM0Parser,
        cursor: *MathCursor,
        vars: *const std.StringHashMap(*const Expr),
        min_prec: u16,
    ) ParseError!*const Expr {
        // A formula marker is skipped by looping, not recursing, so every
        // recursive cycle of the math parser passes through `parseExpr`'s
        // depth guard.
        while (true) {
            const token = cursor.next() orelse return error.ExpectedMathToken;
            if (std.mem.eql(u8, token, "(")) {
                const expr = try self.parseExpr(cursor, vars, 0);
                const close = cursor.next() orelse return error.ExpectedCloseParen;
                if (!std.mem.eql(u8, close, ")")) return error.ExpectedCloseParen;
                return expr;
            }

            if (vars.get(token)) |expr| return expr;

            if (self.formula_markers.contains(token)) continue;

            if (self.prefix_notations.get(token)) |prefix| {
                if (prefix.prec < min_prec) return error.PrecMismatch;
                return try self.parsePrefixNotation(cursor, vars, prefix);
            }

            if (self.term_names.get(token)) |term_id| {
                const term = self.terms.items[term_id];
                if (term.args.len == 0) return try self.applyTerm(term_id, &.{});
                if (APP_PRECEDENCE < min_prec) return error.PrecMismatch;
                var args: std.ArrayListUnmanaged(*const Expr) = .empty;
                for (term.args) |_| {
                    const arg = try self.parseExpr(cursor, vars, MAX_PRECEDENCE);
                    try args.append(self.allocator, arg);
                }
                return try self.applyTerm(term_id, args.items);
            }

            return error.UnknownMathToken;
        }
    }

    fn parsePrefixNotation(
        self: *MM0Parser,
        cursor: *MathCursor,
        vars: *const std.StringHashMap(*const Expr),
        prefix: PrefixEnv,
    ) ParseError!*const Expr {
        const term = self.terms.items[prefix.term_id];
        const args = try self.allocator.alloc(?*const Expr, term.args.len);
        defer self.allocator.free(args);
        @memset(args, null);
        for (prefix.lits) |lit| {
            switch (lit) {
                .constant => |expected| {
                    const actual = cursor.next() orelse return error.ExpectedMathToken;
                    if (!std.mem.eql(u8, actual, expected)) return error.NotationMismatch;
                },
                .variable => |info| {
                    const parsed = try self.parseExpr(cursor, vars, info.prec);
                    if (info.arg_index >= args.len or args[info.arg_index] != null) {
                        return error.InvalidNotationVariables;
                    }
                    args[info.arg_index] = parsed;
                },
            }
        }
        const filled_args = try self.allocator.alloc(*const Expr, term.args.len);
        defer self.allocator.free(filled_args);
        for (args, 0..) |arg, idx| {
            filled_args[idx] = arg orelse return error.InvalidNotationVariables;
        }
        return try self.applyTerm(prefix.term_id, filled_args);
    }

    fn applyTerm(
        self: *MM0Parser,
        term_id: u32,
        raw_args: []const *const Expr,
    ) ParseError!*const Expr {
        const term = self.terms.items[term_id];
        if (raw_args.len != term.args.len) return error.ArgCountMismatch;

        var args = try self.allocator.alloc(*const Expr, raw_args.len);
        var deps: u55 = 0;
        for (raw_args, term.args, 0..) |expr, arg, idx| {
            const coerced = try self.coerceExpr(expr, arg.sort);
            if (arg.bound and !coerced.bound()) return error.BoundnessMismatch;
            args[idx] = coerced;
            deps |= coerced.deps();
        }

        const node = try self.allocator.create(Expr);
        node.* = .{ .term = .{
            .sort = term.ret_sort,
            .deps = deps,
            .id = term_id,
            .args = args,
        } };
        return node;
    }

    fn coerceExpr(
        self: *MM0Parser,
        expr: *const Expr,
        target: u7,
    ) ParseError!*const Expr {
        return try self.followCoercionRoute(expr, target, error.SortMismatch);
    }

    fn coerceExprToProvable(
        self: *MM0Parser,
        expr: *const Expr,
    ) ParseError!*const Expr {
        return try self.followCoercionRoute(
            expr,
            PROV_COERCION_IDX,
            error.NotProvable,
        );
    }

    fn followCoercionRoute(
        self: *MM0Parser,
        expr: *const Expr,
        target_idx: usize,
        empty_err: ParseError,
    ) ParseError!*const Expr {
        // The table stores either a direct term application, a transitive
        // hop via another sort, or the special provable target slot.
        if (target_idx < MAX_SORTS and expr.sort() == target_idx) return expr;

        const row = &self.coercion_table[expr.sort()];
        const route = row[target_idx];
        switch (route.tag) {
            .empty => return empty_err,
            .prov => return expr,
            .one => return try self.applyTerm(route.data, &.{expr}),
            .trans => {
                const via: u7 = @intCast(route.data);
                const mid = try self.followCoercionRoute(expr, via, empty_err);
                return try self.followCoercionRoute(mid, target_idx, empty_err);
            },
        }
    }

    fn makeVariable(
        self: *MM0Parser,
        sort_name: []const u8,
        bound: bool,
        deps: u55,
    ) ParseError!*const Expr {
        const sort = try self.lookupSortId(sort_name);
        const expr = try self.allocator.create(Expr);
        expr.* = .{ .variable = .{ .sort = sort, .bound = bound, .deps = deps } };
        return expr;
    }

    fn buildTermArgs(self: *MM0Parser, infos: []const ArgInfo) ![]const Arg {
        const args = try self.allocator.alloc(Arg, infos.len);
        for (infos, 0..) |info, idx| {
            const sort = try self.lookupSortId(info.sort_name);
            args[idx] = .{
                .deps = binderDepsToBoundArgDeps(infos, info.deps).deps,
                .reserved = 0,
                .sort = sort,
                .bound = info.bound,
            };
        }
        return args;
    }

    fn registerDelimiters(
        self: *MM0Parser,
        math: []const u8,
        set_left: bool,
        set_right: bool,
    ) !void {
        var pos: usize = 0;
        while (pos < math.len) {
            while (pos < math.len) : (pos += 1) {
                const ch = math[pos];
                if (ch != ' ' and ch != '\n' and ch != '\t' and ch != '\r') break;
            }
            if (pos >= math.len) break;
            const ch = math[pos];
            pos += 1;
            if (pos < math.len) {
                const next_ch = math[pos];
                if (next_ch != ' ' and next_ch != '\n' and next_ch != '\t' and next_ch != '\r') {
                    return error.MultiCharacterDelimiter;
                }
            }
            if (set_left) self.left_delims[ch] = true;
            if (set_right) self.right_delims[ch] = true;
        }
    }

    fn parsePrecConstant(self: *MM0Parser) !struct { token: []const u8, prec: u16 } {
        self.skipWhitespaceAndComments();
        try self.expect('(');
        const token = try self.readConstantToken();
        self.skipWhitespaceAndComments();
        try self.expect(':');
        const prec = try self.parsePrecedence();
        self.skipWhitespaceAndComments();
        try self.expect(')');
        return .{ .token = token, .prec = prec };
    }

    fn readConstantToken(self: *MM0Parser) ![]const u8 {
        const math = try self.readMathString();
        const trimmed = std.mem.trim(u8, math, " \n\t\r");
        if (trimmed.len == 0) return error.ExpectedMathToken;
        for (trimmed) |ch| {
            if (ch == ' ' or ch == '\n' or ch == '\t' or ch == '\r') return error.ExpectedMathToken;
        }
        if (std.mem.eql(u8, trimmed, "(") or std.mem.eql(u8, trimmed, ")")) {
            return error.InvalidNotationToken;
        }
        return trimmed;
    }

    fn parsePrecedence(self: *MM0Parser) !u16 {
        self.skipWhitespaceAndComments();
        const word = self.peekIdent();
        if (word) |ident| {
            if (std.mem.eql(u8, ident, "max")) {
                _ = self.consumeIdent();
                return MAX_PRECEDENCE;
            }
        }
        return try self.consumeNumber();
    }

    fn nextSortId(self: *MM0Parser) !u8 {
        if (self.sort_infos.items.len >= MAX_SORTS) return error.TooManySorts;
        return @intCast(self.sort_infos.items.len);
    }

    fn registerTokenPrec(self: *MM0Parser, token: []const u8, prec: u16) !void {
        if (self.token_precs.get(token)) |old_prec| {
            if (old_prec != prec) return error.PrecedenceMismatch;
            return;
        }
        try self.token_precs.put(token, prec);
    }

    fn registerInfixAssoc(
        self: *MM0Parser,
        prec: u16,
        right_assoc: bool,
    ) !void {
        if (self.infix_assoc.get(prec)) |old_assoc| {
            if (old_assoc != right_assoc) return error.PrecedenceAssocMismatch;
            return;
        }
        try self.infix_assoc.put(prec, right_assoc);
    }

    fn registerLeadingToken(self: *MM0Parser, token: []const u8) !void {
        // Spec rule: a notation's first token cannot also be used as a
        // prefix token or any infixy token.
        if (self.leading_tokens.contains(token) or
            self.infixy_tokens.contains(token))
        {
            return error.NotationFirstTokenConflict;
        }
        try self.leading_tokens.put(token, {});
    }

    fn registerInfixyToken(self: *MM0Parser, token: []const u8) !void {
        // Infixy tokens may be reused as infixy, but never as a notation's
        // first token.
        if (self.leading_tokens.contains(token)) return error.NotationFirstTokenConflict;
        if (self.infixy_tokens.contains(token)) return;
        try self.infixy_tokens.put(token, {});
    }

    fn registerProvableSort(self: *MM0Parser, sort_id: u8) !void {
        const direct = &self.coercion_table[sort_id][PROV_COERCION_IDX];
        if (direct.tag == .empty) {
            direct.* = .{ .tag = .prov };
        }
    }

    fn registerCoercion(
        self: *MM0Parser,
        src: u7,
        dst: u7,
        term_id: u32,
    ) !void {
        // Maintain the transitive closure incrementally. Every filled slot in
        // coercion_table[s][t] represents the unique route from s to t.
        var lhs: usize = 0;
        while (lhs < self.sort_infos.items.len) : (lhs += 1) {
            if (self.coercion_table[lhs][src].tag == .empty) continue;
            if (lhs == dst) return error.CoercionCycle;
            const route = &self.coercion_table[lhs][dst];
            if (route.tag != .empty) return error.CoercionDiamond;
            route.* = .{ .tag = .trans, .data = src };
        }

        if (src == dst) return error.CoercionCycle;
        const direct = &self.coercion_table[src][dst];
        if (direct.tag != .empty) return error.CoercionDiamond;
        direct.* = .{ .tag = .one, .data = term_id };

        var rhs: usize = 0;
        while (rhs < self.sort_infos.items.len) : (rhs += 1) {
            if (self.coercion_table[dst][rhs].tag == .empty) continue;
            if (src == rhs) return error.CoercionCycle;
            const route = &self.coercion_table[src][rhs];
            if (route.tag != .empty) return error.CoercionDiamond;
            route.* = .{ .tag = .trans, .data = dst };
        }

        if (self.coercion_table[dst][PROV_COERCION_IDX].tag != .empty) {
            const prov = &self.coercion_table[src][PROV_COERCION_IDX];
            if (prov.tag != .empty) return error.CoercionDiamondToProvable;
            prov.* = .{ .tag = .trans, .data = dst };
        }
    }

    fn lookupSortId(self: *MM0Parser, sort_name: []const u8) !u7 {
        const sort_id = self.sort_names.get(sort_name) orelse return error.UnknownSort;
        return @intCast(sort_id);
    }

    fn lookupTermId(self: *MM0Parser, name: []const u8) !u32 {
        return self.term_names.get(name) orelse error.UnknownTerm;
    }

    fn nextTermId(self: *MM0Parser) !u32 {
        return std.math.cast(u32, self.terms.items.len) orelse error.TooManyTerms;
    }

    /// The dependency bit of `name` in a type's dependency list: it must
    /// name a bound binder declared earlier (mm0-c: "expecting variable",
    /// "expecting bound variable"). A blank `_` binder has no name.
    fn lookupBoundDep(
        bound_names: []const []const u8,
        name: []const u8,
    ) error{InvalidDependency}!u55 {
        if (!std.mem.eql(u8, name, "_")) {
            for (bound_names, 0..) |bound_name, idx| {
                if (std.mem.eql(u8, bound_name, name)) {
                    return @as(u55, 1) << @intCast(idx);
                }
            }
        }
        return error.InvalidDependency;
    }

    fn readQuotedString(self: *MM0Parser) ![]const u8 {
        self.skipWhitespaceAndComments();
        if (self.peek() != '"') return error.ExpectedString;
        self.pos += 1;
        const start = self.pos;
        while (self.pos < self.src.len and self.src[self.pos] != '"') {
            self.pos += 1;
        }
        if (self.pos >= self.src.len) return error.UnterminatedString;
        const text = self.src[start..self.pos];
        self.pos += 1;
        self.skipWhitespaceAndComments();
        return text;
    }

    fn readMathString(self: *MM0Parser) ![]const u8 {
        self.skipWhitespaceAndComments();
        if (self.peek() != '$') return error.ExpectedMathStr;
        self.pos += 1;
        const start = self.pos;
        while (self.pos < self.src.len and self.src[self.pos] != '$') {
            self.pos += 1;
        }
        if (self.pos >= self.src.len) return error.UnterminatedMathStr;
        const math = self.src[start..self.pos];
        self.pos += 1;
        self.skipWhitespaceAndComments();
        return math;
    }

    fn peek(self: *MM0Parser) u8 {
        if (self.pos >= self.src.len) return 0;
        return self.src[self.pos];
    }

    fn peekIdent(self: *MM0Parser) ?[]const u8 {
        const start = self.pos;
        var end = start;
        if (end >= self.src.len or !isIdentStart(self.src[end])) return null;
        end += 1;
        while (end < self.src.len and isIdentChar(self.src[end])) end += 1;
        return self.src[start..end];
    }

    fn consumeIdent(self: *MM0Parser) ?[]const u8 {
        const ident = self.peekIdent() orelse return null;
        self.pos += ident.len;
        self.skipWhitespaceAndComments();
        return ident;
    }

    fn consumeRequiredIdent(self: *MM0Parser) ![]const u8 {
        self.skipWhitespaceAndComments();
        return self.consumeIdent() orelse error.ExpectedIdent;
    }

    fn consumeNumber(self: *MM0Parser) !u16 {
        self.skipWhitespaceAndComments();
        if (self.pos >= self.src.len or !std.ascii.isDigit(self.src[self.pos])) {
            return error.ExpectedNumber;
        }
        var value: u32 = 0;
        while (self.pos < self.src.len and std.ascii.isDigit(self.src[self.pos])) {
            value = value * 10 + (self.src[self.pos] - '0');
            if (value > std.math.maxInt(u16)) return error.NumberOutOfRange;
            self.pos += 1;
        }
        self.skipWhitespaceAndComments();
        return @intCast(value);
    }

    fn expect(self: *MM0Parser, ch: u8) !void {
        if (self.peek() != ch) return error.UnexpectedChar;
        self.pos += 1;
        self.skipWhitespaceAndComments();
    }

    /// Consumes the `;` that ends a statement and nothing after it: the
    /// whitespace and comments that follow belong to the next statement,
    /// and `checkWhitechars` checks them with it.
    fn expectStatementEnd(self: *MM0Parser) !void {
        if (self.peek() != ';') return error.UnexpectedChar;
        self.pos += 1;
    }

    fn skipWhitespaceAndComments(self: *MM0Parser) void {
        scanWhitespaceAndComments(self.src, &self.pos);
    }

    fn skipToSemicolon(self: *MM0Parser) !void {
        const end = scanToStatementEnd(self.src, &self.pos);
        if (end.terminated) return;
        if (end.open_math) return error.UnterminatedMathStr;
        return error.UnexpectedEOF;
    }
};

fn classifyLead(word: []const u8) TopLevelLead {
    if (std.mem.eql(u8, word, "pure") or
        std.mem.eql(u8, word, "strict") or
        std.mem.eql(u8, word, "provable") or
        std.mem.eql(u8, word, "free") or
        std.mem.eql(u8, word, "sort"))
    {
        return .sort;
    }
    if (std.mem.eql(u8, word, "term")) return .term;
    if (std.mem.eql(u8, word, "def")) return .def;
    if (std.mem.eql(u8, word, "axiom")) return .axiom;
    if (std.mem.eql(u8, word, "theorem")) return .theorem;
    if (std.mem.eql(u8, word, "delimiter")) return .delimiter;
    if (std.mem.eql(u8, word, "prefix")) return .prefix;
    if (std.mem.eql(u8, word, "infixl")) return .infixl;
    if (std.mem.eql(u8, word, "infixr")) return .infixr;
    if (std.mem.eql(u8, word, "notation")) return .notation;
    if (std.mem.eql(u8, word, "coercion")) return .coercion;
    return .unknown;
}

fn scanWhitespaceAndComments(src: []const u8, pos: *usize) void {
    while (pos.* < src.len) {
        const ch = src[pos.*];
        if (ch == ' ' or ch == '\t' or ch == '\n' or ch == '\r') {
            pos.* += 1;
        } else if (ch == '-' and pos.* + 1 < src.len and src[pos.* + 1] == '-') {
            pos.* += 2;
            while (pos.* < src.len and src[pos.*] != '\n') {
                pos.* += 1;
            }
        } else break;
    }
}

/// How the statement `scanToStatementEnd` walked over ends.
const StatementEnd = struct {
    /// The first byte on the way that MM0 does not allow: a NUL anywhere,
    /// or a tab or carriage return outside a comment.
    illegal: ?u8 = null,
    /// Whether a `;` ended it, rather than the end of the source.
    terminated: bool = false,
    /// Whether the source ends inside a math string.
    open_math: bool = false,
};

/// Advances `pos` past the `;` that ends the statement at `pos`, or to the
/// end of `src`. Inside a `$...$` math string, a `"..."` string or a `--`
/// comment, `;` ends nothing.
fn scanToStatementEnd(src: []const u8, pos: *usize) StatementEnd {
    var end: StatementEnd = .{};
    var quote: ?u8 = null;
    var comment = false;
    while (pos.* < src.len) {
        const ch = src[pos.*];
        pos.* += 1;
        if (ch == 0 or (!comment and (ch == '\t' or ch == '\r'))) {
            end.illegal = end.illegal orelse ch;
        }
        if (comment) {
            if (ch == '\n') comment = false;
        } else if (quote) |q| {
            if (ch == q) quote = null;
        } else switch (ch) {
            '$', '"' => quote = ch,
            '-' => comment = pos.* < src.len and src[pos.*] == '-',
            ';' => {
                end.terminated = true;
                return end;
            },
            else => {},
        }
    }
    end.open_math = quote == '$';
    return end;
}

fn isIdentStart(ch: u8) bool {
    return std.ascii.isAlphabetic(ch) or ch == '_';
}

fn isIdentChar(ch: u8) bool {
    return std.ascii.isAlphanumeric(ch) or ch == '_';
}
