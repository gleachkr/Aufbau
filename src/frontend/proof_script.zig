const std = @import("std");

pub const Span = struct {
    start: usize,
    end: usize,
};

pub const MathString = struct {
    text: []const u8,
    span: Span,
};

pub const ArgBinding = struct {
    name: []const u8,
    name_span: Span,
    formula: MathString,
    span: Span,
};

/// One `name: INTEGER` entry in the argument list of a search placeholder
/// or a tactic call (`auto? (depth: 8, budget: 6)`). Purely syntactic here:
/// which names are meaningful, and what their values mean, is the search
/// layer's business (`tactic/tunables.zig`). Real rule applications do not
/// accept this form: they keep the strict `name := $ math $` grammar.
pub const SearchParam = struct {
    name: []const u8,
    name_span: Span,
    value: u64,
    value_span: Span,
    span: Span,
};

pub const HypRef = struct {
    /// 1-based position for `#N` refs; 0 (unused) when `name` is set.
    index: usize,
    /// Set for `#name` refs; resolved against the theorem's hypothesis
    /// binder names at check time.
    name: ?[]const u8 = null,
    span: Span,
};

pub const HypResolution = union(enum) {
    /// 0-based index into the theorem's hypothesis list.
    index: usize,
    unknown,
    /// The referenced name matches more than one hypothesis binder.
    ambiguous,
};

/// Resolve a hypothesis ref against a theorem's hypothesis binder names
/// (aligned with its hypothesis list; null entries are arrow-form
/// hypotheses, which have no name).
pub fn resolveHypRef(
    hyp_names: []const ?[]const u8,
    hyp_count: usize,
    hyp: HypRef,
) HypResolution {
    if (hyp.name) |name| {
        var found: ?usize = null;
        for (hyp_names, 0..) |maybe_name, idx| {
            const candidate = maybe_name orelse continue;
            if (!std.mem.eql(u8, candidate, name)) continue;
            if (found != null) return .ambiguous;
            found = idx;
        }
        const idx = found orelse return .unknown;
        return .{ .index = idx };
    }
    if (hyp.index == 0 or hyp.index > hyp_count) return .unknown;
    return .{ .index = hyp.index - 1 };
}

pub const LineRef = struct {
    label: []const u8,
    span: Span,
};

pub const RuleApplication = struct {
    rule_name: []const u8,
    rule_span: Span,
    binding_list_span: ?Span = null,
    arg_bindings: []const ArgBinding = &.{},
    /// The parameters of a search placeholder or a tactic call
    /// (`auto? (depth: 8)`); always empty on other applications.
    search_params: []const SearchParam = &.{},
    refs_span: ?Span = null,
    refs: []const Ref = &.{},
    span: Span,

    pub fn ruleApplicationSpan(self: RuleApplication) Span {
        return self.binding_list_span orelse self.rule_span;
    }

    pub fn refsOrRuleSpan(self: RuleApplication) Span {
        return self.refs_span orelse self.rule_span;
    }

    pub fn bindingSpan(
        self: RuleApplication,
        binder_name: ?[]const u8,
    ) ?Span {
        const name = binder_name orelse return null;
        for (self.arg_bindings) |binding| {
            if (std.mem.eql(u8, binding.name, name)) {
                return binding.span;
            }
        }
        return null;
    }
};

pub const Ref = union(enum) {
    hyp: HypRef,
    line: LineRef,
    application: RuleApplication,
};

pub const ProofLine = struct {
    label: []const u8,
    label_span: Span,
    assertion: MathString,
    application: RuleApplication,
    span: Span,
    /// Set only by a lenient parse (`Parser.initLenient`), on a line whose
    /// rule application failed to parse: the label and — usually — the
    /// assertion are real, and `application` is a placeholder standing at the
    /// point of failure. Consumers that resolve the rule must skip these; the
    /// strict parse the compiler runs never produces one.
    incomplete: bool = false,
    /// The parse failure behind an `incomplete` line, so consumers that
    /// report diagnostics (the analyze path) can name the same error the
    /// strict parse would have. Null on complete lines.
    parse_err: ?ParseError = null,

    pub fn ruleApplicationSpan(self: ProofLine) Span {
        return self.application.ruleApplicationSpan();
    }

    pub fn refsOrRuleSpan(self: ProofLine) Span {
        return self.application.refsOrRuleSpan();
    }
};

/// Labels for the lines an edit adds above line `base`: `<base>_1`,
/// `<base>_2`, ..., skipping any the block's lines use. Allocates from the
/// allocator it is given and frees nothing, so give it an arena.
pub const FreshLabels = struct {
    base: []const u8,
    /// The labels of the block's lines. Copies share them.
    used: std.StringHashMapUnmanaged(void) = .empty,
    counter: usize = 0,

    pub fn init(
        allocator: std.mem.Allocator,
        base: []const u8,
        block_lines: []const ProofLine,
    ) !FreshLabels {
        var self: FreshLabels = .{ .base = base };
        for (block_lines) |line| try self.used.put(allocator, line.label, {});
        return self;
    }

    pub fn next(self: *FreshLabels, allocator: std.mem.Allocator) ![]const u8 {
        while (true) {
            self.counter += 1;
            const label = try std.fmt.allocPrint(allocator, "{s}_{d}", .{ self.base, self.counter });
            if (!self.used.contains(label)) return label;
        }
    }
};

/// Every error the proof-script parser can raise. Declared explicitly (not
/// inferred) so the compiler's diagnostic error catalog can be checked to
/// cover it at compile time.
pub const ParseError = error{
    OutOfMemory,
    ExpectedBlockUnderline,
    ExpectedBy,
    ExpectedDefEquals,
    ExpectedIdentifier,
    ExpectedLineEnd,
    ExpectedMathString,
    ExpectedNumber,
    ExpectedProofBlock,
    ExpectedSemicolon,
    NumberOutOfRange,
    UnexpectedCharacter,
    UnterminatedMathString,
    InlineProofTooDeep,
};

/// Deepest nesting of reference lists (`r [s [t []]]`) the proof parser
/// accepts. The parser and every walker of the parsed reference tree recurse
/// once per level, so this bounds their stack use and turns a pathological
/// line into a parse error instead of a stack overflow. Checking an inline
/// proof costs far more stack per level than parsing it; the checker guards
/// that separately (`check/apply.zig`). Proofs found by search nest below 20.
pub const max_inline_depth = 1024;

pub const BlockKind = enum {
    theorem,
    lemma,
};

pub const ProofBlock = struct {
    kind: BlockKind,
    name: []const u8,
    name_span: Span,
    header_span: Span,
    header_tail: []const u8 = "",
    header_tail_span: Span = .{ .start = 0, .end = 0 },
    annotations: []const []const u8 = &.{},
    underline_span: ?Span,
    lines: []const ProofLine,
    span: Span,
    /// Where the body ends. It starts at the header's end and runs through
    /// the last line, without the trivia before the next item.
    body_end: usize,
    /// Whether every line parsed and the body ends a physical line, so that
    /// its text alone decides its lines (see `KnownBodies`).
    self_contained: bool,
    /// The hash of a body whose lines are not kept: one the parser passed
    /// over (`Parser.known_bodies`), or one `withoutLines` left out.
    /// `lines` is then empty; `withLines` parses them.
    known_body: ?u64 = null,

    /// The body's text in `src`, the text the block was parsed from.
    pub fn bodyText(self: ProofBlock, src: []const u8) []const u8 {
        return src[self.header_span.end..self.body_end];
    }

    /// The body as a parser may be told of it (`KnownBodies`): its length
    /// and the hash of its text in `src`.
    pub fn body(self: ProofBlock, src: []const u8) KnownBodies.Body {
        const text = self.bodyText(src);
        return .{
            .len = text.len,
            .hash = self.known_body orelse KnownBodies.bodyHash(text),
        };
    }

    /// The block without its lines, for `withLines` to parse again. `src` is
    /// the text the block was parsed from.
    pub fn withoutLines(self: ProofBlock, src: []const u8) ProofBlock {
        var bare = self;
        bare.lines = &.{};
        bare.known_body = self.body(src).hash;
        return bare;
    }

    /// A block whose lines were not kept, with its lines. `src` is the text
    /// the block was parsed from.
    pub fn withLines(
        self: ProofBlock,
        allocator: std.mem.Allocator,
        src: []const u8,
    ) std.mem.Allocator.Error!ProofBlock {
        if (self.known_body == null) return self;
        var parser = Parser.initLenient(allocator, src);
        parser.pos = self.underline_span.?.end;
        var full = self;
        full.lines = (parser.parseProofLines() catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            // A lenient parser keeps what it can of a broken line.
            else => unreachable,
        }).lines;
        full.known_body = null;
        return full;
    }

    /// Whether `offset` is in the body or at its end. The end counts because
    /// a line takes the offset its newline ends at, which is also where a
    /// next block with no blank line before it starts. Two bodies have a
    /// header between them, so no offset touches both.
    pub fn bodyTouches(self: ProofBlock, offset: usize) bool {
        return offset >= self.header_span.end and offset <= self.body_end;
    }
};

/// The block of `src` whose body touches `offset`, parsed leniently: the
/// one whose lines can take `offset`.
pub fn blockTouching(
    allocator: std.mem.Allocator,
    src: []const u8,
    offset: usize,
) std.mem.Allocator.Error!?ProofBlock {
    var parser = Parser.initLenient(allocator, src);
    while (try parser.nextBlockRecovering()) |block| {
        if (block.bodyTouches(offset)) return block;
    }
    return null;
}

/// Where a parser of `src` stands when it comes to read `block`, a block
/// of `src`: past the block before it.
pub fn blockReadFrom(
    allocator: std.mem.Allocator,
    src: []const u8,
    block: ProofBlock,
) std.mem.Allocator.Error!usize {
    var parser = Parser.initLenient(allocator, src);
    var from: usize = 0;
    while (try parser.nextBlockRecovering()) |before| {
        if (before.span.start >= block.span.start) break;
        from = parser.pos;
    }
    return from;
}

/// Recognises the bodies of blocks parsed before, so that the parser can
/// pass over them.
pub const KnownBodies = struct {
    ctx: *anyopaque,
    /// The self-contained body (`ProofBlock.self_contained`) that follows
    /// the block header at `header` in `src`.
    findFn: *const fn (ctx: *anyopaque, src: []const u8, header: Span) ?Body,

    pub const Body = struct {
        len: usize,
        /// `bodyHash` of the body's text.
        hash: u64,
    };

    /// The hash a body is known by (`ProofBlock.known_body`).
    pub fn bodyHash(body: []const u8) u64 {
        return std.hash.Wyhash.hash(0, body);
    }
};

pub const DefItem = struct {
    name: []const u8,
    name_span: Span,
    header_tail: ?[]const u8 = null,
    header_tail_span: ?Span = null,
    body: MathString,
    annotations: []const []const u8 = &.{},
    span: Span,

    /// A def item whose header tail declares a full signature — it has a
    /// top-level `: sort` return annotation — is a proof-local definition.
    /// A tail of bare binder groups (`def name (.d: obj) = $ ... $`) is a
    /// public body filler declaring extra hidden dummies, and a `null` tail
    /// is a plain filler.
    pub fn isLocalDef(self: DefItem) bool {
        const tail = self.header_tail orelse return false;
        var depth: usize = 0;
        for (tail) |ch| switch (ch) {
            '(', '{' => depth += 1,
            ')', '}' => depth -|= 1,
            ':' => if (depth == 0) return true,
            else => {},
        };
        return false;
    }
};

/// A proof-side notation declaration: `prefix`, `infixl`, `infixr`, or
/// general `notation`, written exactly as in an `.mm0` file (semicolon
/// included) and handed to the MM0 parser unchanged. It may only name a
/// proof-local definition; the compiler enforces that.
pub const NotationItem = struct {
    keyword: []const u8,
    /// The term the declaration names.
    name: []const u8,
    name_span: Span,
    /// The statement text, keyword through `;`.
    text: []const u8,
    annotations: []const []const u8 = &.{},
    span: Span,
};

pub const TopLevelItem = union(enum) {
    block: ProofBlock,
    def: DefItem,
    notation: NotationItem,
};

pub fn isNotationKeyword(ident: []const u8) bool {
    return std.mem.eql(u8, ident, "prefix") or
        std.mem.eql(u8, ident, "infixl") or
        std.mem.eql(u8, ident, "infixr") or
        std.mem.eql(u8, ident, "notation");
}

pub const TheoremBlock = ProofBlock;

pub const Parser = struct {
    allocator: std.mem.Allocator,
    src: []const u8,
    pos: usize = 0,
    current_block_name: ?[]const u8 = null,
    current_block_name_span: ?Span = null,
    last_error_span: ?Span = null,
    last_header_tail_span: ?Span = null,
    /// Reference lists open around the current position.
    inline_depth: usize = 0,
    /// Keep going after a proof line fails to parse, retaining whatever prefix
    /// of it did parse. See `initLenient`.
    lenient: bool = false,
    /// Set by a caller that rarely needs a known block's lines.
    known_bodies: ?KnownBodies = null,

    pub fn init(allocator: std.mem.Allocator, src: []const u8) Parser {
        return .{
            .allocator = allocator,
            .src = src,
        };
    }

    /// A parser that recovers per proof line instead of abandoning the block.
    /// A half-typed line is the normal state of a file being edited, and under
    /// the strict parser it costs the reader every completion, hover, and
    /// outline entry in the block — not just on that line. Editor-facing
    /// consumers parse leniently and skip `ProofLine.incomplete` lines where
    /// they need a rule; everything that checks or compiles a proof stays
    /// strict, so a broken line is still an error there.
    pub fn initLenient(allocator: std.mem.Allocator, src: []const u8) Parser {
        return .{
            .allocator = allocator,
            .src = src,
            .lenient = true,
        };
    }

    pub fn nextItem(self: *Parser) ParseError!?TopLevelItem {
        self.current_block_name = null;
        self.current_block_name_span = null;
        self.last_error_span = null;
        self.last_header_tail_span = null;
        const annotations = try self.skipBlockTriviaAndCaptureAnnotations();
        if (self.pos >= self.src.len) return null;

        const item_start = self.pos;
        const ident_start = self.pos;
        const ident = try self.parseIdentifier();
        if (std.mem.eql(u8, ident, "def") and self.startsDefHeader()) {
            return .{ .def = try self.parseDefItem(item_start, annotations) };
        }
        if (std.mem.eql(u8, ident, "lemma") and self.startsLemmaHeader()) {
            return .{ .block = try self.parseLemmaBlock(
                item_start,
                annotations,
            ) };
        }
        if (isNotationKeyword(ident) and self.startsDefHeader()) {
            return .{ .notation = try self.parseNotationItem(
                item_start,
                ident,
                annotations,
            ) };
        }
        return .{ .block = try self.parseTheoremBlock(
            item_start,
            ident,
            ident_start,
            annotations,
        ) };
    }

    /// The next proof block, where a local def or notation item is an
    /// error. Production walkers use `nextItem` or
    /// `nextBlockRecovering`; tests use this to read a fixture's
    /// blocks.
    pub fn nextBlock(self: *Parser) ParseError!?ProofBlock {
        const item = (try self.nextItem()) orelse return null;
        return switch (item) {
            .block => |block| block,
            .def, .notation => error.ExpectedProofBlock,
        };
    }

    /// The next proof block (theorem or lemma), for editor-facing walkers
    /// that only care about proof lines (targeting, enumeration). A local
    /// def or notation item is not an error, just something without lines,
    /// and a malformed item is skipped to the next item header, as the
    /// analysis walk does, so one broken header does not hide every block
    /// after it.
    pub fn nextBlockRecovering(self: *Parser) error{OutOfMemory}!?ProofBlock {
        while (true) {
            const item = self.nextItem() catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    if (!self.recoverToNextItemBoundary()) return null;
                    continue;
                },
            } orelse return null;
            switch (item) {
                .block => |block| return block,
                .def, .notation => continue,
            }
        }
    }

    pub fn diagnosticSpan(self: *const Parser) ?Span {
        if (self.last_error_span) |span| {
            if (span.start < span.end or self.current_block_name_span == null) {
                return span;
            }
        }
        return self.current_block_name_span orelse self.last_error_span;
    }

    pub fn diagnosticBlockName(self: *const Parser) ?[]const u8 {
        return self.current_block_name;
    }

    /// Whether the next item starts like a proof-local one (a lemma, a local
    /// def, a notation item), read off its first line without parsing it.
    pub fn nextItemLooksLocal(self: *const Parser) bool {
        const src = self.src;
        var pos = self.pos;
        while (pos < src.len) {
            while (pos < src.len and
                (src[pos] == ' ' or src[pos] == '\t' or src[pos] == '\r' or
                    src[pos] == '\n'))
            {
                pos += 1;
            }
            if (pos + 1 < src.len and src[pos] == '-' and src[pos + 1] == '-') {
                while (pos < src.len and src[pos] != '\n') pos += 1;
                continue;
            }
            break;
        }
        const word_start = pos;
        while (pos < src.len and isIdentChar(src[pos])) pos += 1;
        const word = src[word_start..pos];
        if (std.mem.eql(u8, word, "lemma")) return true;
        if (isNotationKeyword(word)) {
            // A notation item names its term on the same line; a theorem block
            // that happens to be called `prefix` has nothing after the name.
            while (pos < src.len and (src[pos] == ' ' or src[pos] == '\t')) pos += 1;
            return pos < src.len and isIdentChar(src[pos]);
        }
        if (!std.mem.eql(u8, word, "def")) return false;

        while (pos < src.len and (src[pos] == ' ' or src[pos] == '\t')) pos += 1;
        while (pos < src.len and isIdentChar(src[pos])) pos += 1;
        const tail_start = pos;
        while (pos < src.len and src[pos] != '=' and src[pos] != '\n') pos += 1;
        if (pos >= src.len or src[pos] != '=') return false;
        return std.mem.trim(u8, src[tail_start..pos], " \t\r").len != 0;
    }

    pub fn recoverToNextItemBoundary(self: *Parser) bool {
        self.current_block_name = null;
        self.current_block_name_span = null;
        if (self.pos < self.src.len) {
            self.pos = self.nextLineStart(self.pos);
        }
        while (self.pos < self.src.len) {
            const line_start = self.pos;
            if (self.lineLooksLikeItemHeader(line_start)) {
                return true;
            }
            self.pos = self.nextLineStart(line_start);
        }
        return false;
    }

    fn startsLemmaHeader(self: *Parser) bool {
        var i = self.pos;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        return i < self.src.len and isIdentStart(self.src[i]);
    }

    fn startsDefHeader(self: *Parser) bool {
        var i = self.pos;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        return i < self.src.len and isIdentStart(self.src[i]);
    }

    fn parseTheoremBlock(
        self: *Parser,
        block_start: usize,
        name: []const u8,
        name_start: usize,
        annotations: []const []const u8,
    ) !ProofBlock {
        self.setCurrentBlockContext(name, name_start);
        try self.expectLineEnd();
        const header_span = Span{
            .start = block_start,
            .end = self.pos,
        };
        const underline_span = try self.parseRequiredUnderlineLine();
        const body = try self.parseBody(header_span);
        return .{
            .kind = .theorem,
            .name = name,
            .name_span = .{
                .start = name_start,
                .end = name_start + name.len,
            },
            .header_span = header_span,
            .annotations = annotations,
            .underline_span = underline_span,
            .lines = body.lines,
            .span = .{
                .start = block_start,
                .end = self.pos,
            },
            .body_end = body.end,
            .self_contained = body.self_contained,
            .known_body = body.known,
        };
    }

    fn parseLemmaBlock(
        self: *Parser,
        block_start: usize,
        annotations: []const []const u8,
    ) !ProofBlock {
        self.skipHorizontalSpace();
        const name_start = self.pos;
        const name = try self.parseIdentifier();
        self.setCurrentBlockContext(name, name_start);
        const tail = try self.parseLemmaHeaderTail();
        const tail_span = self.last_header_tail_span orelse Span{
            .start = self.pos,
            .end = self.pos,
        };
        try self.expectLineEnd();
        const header_span = Span{
            .start = block_start,
            .end = self.pos,
        };
        const underline_span = try self.parseRequiredUnderlineLine();
        const body = try self.parseBody(header_span);
        return .{
            .kind = .lemma,
            .name = name,
            .name_span = .{
                .start = name_start,
                .end = name_start + name.len,
            },
            .header_span = header_span,
            .header_tail = tail,
            .header_tail_span = tail_span,
            .annotations = annotations,
            .underline_span = underline_span,
            .lines = body.lines,
            .span = .{
                .start = block_start,
                .end = self.pos,
            },
            .body_end = body.end,
            .self_contained = body.self_contained,
            .known_body = body.known,
        };
    }

    fn parseDefItem(
        self: *Parser,
        item_start: usize,
        annotations: []const []const u8,
    ) !DefItem {
        self.skipHorizontalSpace();
        const name_start = self.pos;
        const name = try self.parseIdentifier();
        self.setCurrentBlockContext(name, name_start);

        const header_tail_start = self.pos;
        try self.skipUntilDefEquals();
        var header_tail_end = self.pos;
        while (header_tail_end > header_tail_start and
            isHorizontalSpace(self.src[header_tail_end - 1]))
        {
            header_tail_end -= 1;
        }
        const header_tail_raw = self.src[header_tail_start..header_tail_end];
        const header_tail = std.mem.trimStart(u8, header_tail_raw, " \t\r");
        const trimmed_start = header_tail_end - header_tail.len;

        try self.expect('=');
        const body = try self.parseMathString();
        try self.expectLineEnd();

        return .{
            .name = name,
            .name_span = .{
                .start = name_start,
                .end = name_start + name.len,
            },
            .header_tail = if (header_tail.len == 0) null else header_tail,
            .header_tail_span = if (header_tail.len == 0)
                null
            else
                .{ .start = trimmed_start, .end = header_tail_end },
            .body = body,
            .annotations = annotations,
            .span = .{
                .start = item_start,
                .end = self.pos,
            },
        };
    }

    /// `KEYWORD name ... ;` — the statement is kept verbatim for the MM0
    /// parser, so this only finds its end: the first `;` outside a math
    /// string or comment. General notations may span lines, but a line
    /// that opens another item ends the search: the `;` is missing, and
    /// stopping there keeps that item recoverable instead of swallowing it.
    fn parseNotationItem(
        self: *Parser,
        item_start: usize,
        keyword: []const u8,
        annotations: []const []const u8,
    ) !NotationItem {
        self.skipHorizontalSpace();
        const name_start = self.pos;
        const name = try self.parseIdentifier();
        self.setCurrentBlockContext(name, name_start);

        var content_end = self.pos;
        while (true) {
            if (self.pos >= self.src.len) {
                return self.recordErrorAtSpan(
                    error.ExpectedSemicolon,
                    self.tokenSpanAt(content_end),
                );
            }
            const ch = self.src[self.pos];
            if (ch == '$') {
                try self.skipMathStringFrom(self.pos);
                content_end = self.pos;
                continue;
            }
            if (self.lineStartsComment(self.pos)) {
                self.skipLineComment();
                continue;
            }
            if (ch == '\n') {
                const next_start = self.pos + 1;
                if (self.lineStartsAnnotation(next_start) or
                    self.lineStartsItemHeaderLead(next_start))
                {
                    // `pos` stays on this newline so recovery lands on the
                    // item that follows.
                    return self.recordErrorAtSpan(
                        error.ExpectedSemicolon,
                        self.tokenSpanAt(content_end),
                    );
                }
            }
            self.pos += 1;
            if (!isHorizontalSpace(ch) and ch != '\n' and ch != '\r') {
                content_end = self.pos;
            }
            if (ch == ';') break;
        }
        const text = self.src[item_start..self.pos];
        try self.expectLineEnd();

        return .{
            .keyword = keyword,
            .name = name,
            .name_span = .{
                .start = name_start,
                .end = name_start + name.len,
            },
            .text = text,
            .annotations = annotations,
            .span = .{
                .start = item_start,
                .end = self.pos,
            },
        };
    }

    /// Advance past the math string opening at `math_start`.
    fn skipMathStringFrom(self: *Parser, math_start: usize) !void {
        self.pos = math_start + 1;
        while (self.pos < self.src.len and self.src[self.pos] != '$') {
            self.pos += 1;
        }
        if (self.pos >= self.src.len) {
            return self.recordErrorAtSpan(
                error.UnterminatedMathString,
                .{
                    .start = math_start,
                    .end = @min(math_start + 1, self.src.len),
                },
            );
        }
        self.pos += 1;
    }

    fn skipUntilDefEquals(self: *Parser) !void {
        while (self.pos < self.src.len) {
            if (self.src[self.pos] == '$') {
                try self.skipMathStringFrom(self.pos);
                continue;
            }
            if (self.src[self.pos] == '=') return;
            if (self.src[self.pos] == '\n') {
                return self.recordErrorAtPos(error.ExpectedDefEquals);
            }
            self.pos += 1;
        }
        return self.recordErrorAtPos(error.ExpectedDefEquals);
    }

    const ParsedBody = struct {
        lines: []const ProofLine,
        end: usize,
        self_contained: bool,
        known: ?u64,
    };

    /// The proof lines after the underline just read, whose block's header
    /// is `header`.
    fn parseBody(self: *Parser, header: Span) !ParsedBody {
        if (self.known_bodies) |known| {
            if (known.findFn(known.ctx, self.src, header)) |body| {
                const end = header.end + body.len;
                if (self.bodyEndsAt(end)) {
                    self.pos = self.skipProofLineTriviaFrom(end);
                    return .{
                        .lines = &.{},
                        .end = end,
                        .self_contained = true,
                        .known = body.hash,
                    };
                }
            }
        }
        const underline_end = self.pos;
        const parsed = try self.parseProofLines();
        const end = if (parsed.lines.len == 0)
            underline_end
        else
            parsed.lines[parsed.lines.len - 1].span.end;
        return .{
            .lines = parsed.lines,
            .end = end,
            .self_contained = parsed.clean and self.src[end - 1] == '\n',
            .known = null,
        };
    }

    /// Whether a self-contained body that ends at `end` would end there if
    /// it were parsed. Its lines read no further than their own ends but
    /// for one token, which could open the last line's bindings or refs.
    fn bodyEndsAt(self: *Parser, end: usize) bool {
        const saved = self.pos;
        defer self.pos = saved;
        self.pos = end;
        if (self.nextProofTokenIsApplicationDelimiter()) return false;
        self.pos = self.skipProofLineTriviaFrom(end);
        return !self.lineStartsProofLine();
    }

    const ParsedLines = struct {
        lines: []const ProofLine,
        /// No line failed to parse.
        clean: bool,
    };

    fn parseProofLines(self: *Parser) !ParsedLines {
        self.pos = self.skipProofLineTriviaFrom(self.pos);
        var lines = std.ArrayListUnmanaged(ProofLine).empty;
        var clean = true;
        while (true) {
            const line_start = self.skipProofLineTriviaFrom(self.pos);
            self.pos = line_start;
            if (self.pos >= self.src.len) break;
            if (!self.lineStartsProofLine()) break;
            // Start each lenient attempt with no recorded error, so a failure
            // that never reaches `recordErrorAt*` cannot inherit the previous
            // line's span.
            if (self.lenient) self.last_error_span = null;
            const line = self.parseProofLine() catch |err| {
                if (!self.lenient or err == error.OutOfMemory) return err;
                clean = false;
                const failure = self.last_error_span orelse
                    self.tokenSpanAt(self.pos);
                self.recoverToNextProofLine(line_start);
                const partial = self.partialProofLine(line_start, failure, err) catch |partial_err| {
                    if (partial_err == error.OutOfMemory) return partial_err;
                    // Recovery has already run, so dropping just this line
                    // still costs the reader less than dropping the block.
                    continue;
                };
                try lines.append(self.allocator, partial);
                continue;
            };
            try lines.append(self.allocator, line);
        }
        return .{
            .lines = try lines.toOwnedSlice(self.allocator),
            .clean = clean,
        };
    }

    /// Rebuild what a failed proof line still tells us. `parseProofLine` reads
    /// label, assertion, then application, and it is the application you are
    /// in the middle of typing — so by the time it fails the label and goal
    /// are usually both there, and both are worth keeping: later lines refer
    /// to the label, and the goal is what hover and the search tactics read.
    /// Called after `recoverToNextProofLine`, so `self.pos` is where parsing
    /// will resume — the line's claim is clamped to it below.
    fn partialProofLine(
        self: *Parser,
        line_start: usize,
        failure: Span,
        parse_err: ParseError,
    ) !ProofLine {
        const resume_pos = self.pos;
        const saved_error = self.last_error_span;
        defer {
            self.pos = resume_pos;
            self.last_error_span = saved_error;
        }

        self.pos = line_start;
        self.skipHorizontalSpace();
        const label_start = self.pos;
        // `lineStartsProofLine` gated the caller, so the label and its colon
        // should both be there — but that reads a predicate defined far from
        // here, so failing is handled (the caller drops the line) rather than
        // asserted.
        const label = try self.parseIdentifier();
        self.skipHorizontalSpace();
        try self.expect(':');
        const assertion_start = self.pos;
        const empty_assertion = MathString{
            .text = "",
            .span = .{ .start = assertion_start, .end = assertion_start },
        };
        // Hold the goal to this line. An unterminated `$` runs on to the next
        // line's, which would hand hover a goal spliced out of two lines —
        // worse than admitting we do not know it.
        const own_line_end = self.lineEnd(line_start);
        const assertion = blk: {
            const parsed = self.parseMathString() catch break :blk empty_assertion;
            if (parsed.span.end > own_line_end) break :blk empty_assertion;
            break :blk parsed;
        };

        // Claim through the physical line the failure sits on — a wrapped line
        // is exactly the case where the failure is further down — but never
        // into the line recovery resumed at, which belongs to someone else.
        var line_end = @min(
            self.lineEnd(@max(line_start, failure.start)),
            @max(own_line_end, resume_pos),
        );
        while (line_end > line_start and
            (self.src[line_end - 1] == '\n' or
                isHorizontalSpace(self.src[line_end - 1])))
        {
            line_end -= 1;
        }
        return .{
            .label = label,
            .label_span = .{
                .start = label_start,
                .end = label_start + label.len,
            },
            .assertion = assertion,
            .application = .{
                .rule_name = "",
                .rule_span = failure,
                .span = failure,
            },
            .span = .{ .start = line_start, .end = line_end },
            .incomplete = true,
            .parse_err = parse_err,
        };
    }

    /// Resync after a broken proof line, so it costs only itself. Resuming at
    /// the very next line would end the block on any line the parser cannot
    /// read as a proof line — including the broken line's own continuation —
    /// so scan for the next line that starts one, stopping at the item header
    /// that ends the block.
    fn recoverToNextProofLine(self: *Parser, failed_line_start: usize) void {
        self.pos = self.nextLineStart(failed_line_start);
        while (self.pos < self.src.len) {
            const line_start = self.pos;
            if (self.lineStartsItemHeaderLead(line_start)) break;
            if (self.lineStartsProofLine()) break;
            self.pos = self.nextLineStart(line_start);
        }
    }

    fn parseProofLine(self: *Parser) !ProofLine {
        const start = self.pos;
        self.skipHorizontalSpace();
        const label_start = self.pos;
        const label = try self.parseIdentifier();
        const label_span = Span{
            .start = label_start,
            .end = label_start + label.len,
        };
        self.skipHorizontalSpace();
        try self.expect(':');
        const assertion = try self.parseMathString();
        try self.expectProofBy();
        const application = try self.parseRuleApplication();
        try self.expectLineEnd();
        return .{
            .label = label,
            .label_span = label_span,
            .assertion = assertion,
            .application = application,
            .span = .{
                .start = start,
                .end = self.pos,
            },
        };
    }

    /// `text`, a rule application as it is written after `by`. Its spans are
    /// offsets in `text`.
    pub fn applicationOf(allocator: std.mem.Allocator, text: []const u8) ParseError!RuleApplication {
        var parser = Parser.init(allocator, text);
        return parser.parseRuleApplication();
    }

    fn parseRuleApplication(self: *Parser) ParseError!RuleApplication {
        self.skipProofWhitespace();
        const rule_start = self.pos;
        if (try self.parseOpenGoal()) |name| {
            return try self.parseRuleApplicationAfterName(rule_start, name);
        }
        var rule_name = try self.parseIdentifier();
        // A search placeholder, or a tactic call or `sorry!`.
        if (self.peek() == '?' or self.peek() == '!') {
            self.pos += 1;
            rule_name = self.src[rule_start..self.pos];
        }
        return try self.parseRuleApplicationAfterName(rule_start, rule_name);
    }

    /// An open goal, `?`, at the current position: the marker's source text,
    /// or null when the next character is not `?`. A name straight after the
    /// `?` is rejected, not read as `?` and then a separate token.
    fn parseOpenGoal(self: *Parser) ParseError!?[]const u8 {
        if (self.peek() != '?') return null;
        const start = self.pos;
        self.pos += 1;
        if (isIdentChar(self.peek())) {
            return self.recordErrorAtPos(error.UnexpectedCharacter);
        }
        return self.src[start..self.pos];
    }

    fn parseRuleApplicationAfterName(
        self: *Parser,
        rule_start: usize,
        rule_name: []const u8,
    ) ParseError!RuleApplication {
        const rule_span = Span{
            .start = rule_start,
            .end = rule_start + rule_name.len,
        };

        var arg_bindings: []const ArgBinding = &.{};
        var search_params: []const SearchParam = &.{};
        var binding_list_span: ?Span = null;
        if (self.consumeOptionalProofDelimiter('(')) |binding_start| {
            if (isSearchPlaceholderRuleName(rule_name) or isTacticCallName(rule_name)) {
                const parsed = try self.parsePlaceholderBindings();
                arg_bindings = parsed.bindings;
                search_params = parsed.params;
            } else {
                arg_bindings = try self.parseArgBindings();
            }
            try self.expectProof(')');
            binding_list_span = .{
                .start = binding_start,
                .end = self.pos,
            };
        }

        var refs: []const Ref = &.{};
        var refs_span: ?Span = null;
        if (self.consumeOptionalProofDelimiter('[')) |refs_start| {
            if (self.inline_depth >= max_inline_depth) {
                return self.recordErrorAtSpan(error.InlineProofTooDeep, .{
                    .start = refs_start,
                    .end = refs_start + 1,
                });
            }
            self.inline_depth += 1;
            defer self.inline_depth -= 1;
            refs = try self.parseRefs();
            try self.expectProof(']');
            refs_span = .{
                .start = refs_start,
                .end = self.pos,
            };
        }
        return .{
            .rule_name = rule_name,
            .rule_span = rule_span,
            .binding_list_span = binding_list_span,
            .arg_bindings = arg_bindings,
            .search_params = search_params,
            .refs_span = refs_span,
            .refs = refs,
            .span = .{
                .start = rule_start,
                .end = if (refs_span) |span|
                    span.end
                else if (binding_list_span) |span|
                    span.end
                else
                    rule_span.end,
            },
        };
    }

    fn parseArgBindings(self: *Parser) ![]const ArgBinding {
        var bindings = std.ArrayListUnmanaged(ArgBinding).empty;
        self.skipProofWhitespace();
        if (self.peek() == ')') {
            return try bindings.toOwnedSlice(self.allocator);
        }
        while (true) {
            const start = self.pos;
            const name = try self.parseIdentifier();
            const name_span = Span{
                .start = start,
                .end = start + name.len,
            };
            self.skipHorizontalSpace();
            try self.expect(':');
            try self.expect('=');
            const formula = try self.parseMathString();
            try bindings.append(self.allocator, .{
                .name = name,
                .name_span = name_span,
                .formula = formula,
                .span = .{
                    .start = start,
                    .end = formula.span.end,
                },
            });
            self.skipProofWhitespace();
            if (self.peek() != ',') break;
            self.pos += 1;
            self.skipProofWhitespace();
        }
        return try bindings.toOwnedSlice(self.allocator);
    }

    const PlaceholderBindings = struct {
        bindings: []const ArgBinding,
        params: []const SearchParam,
    };

    /// The argument list of a search placeholder (`auto? (...)`): each entry
    /// is either an ordinary `name := $ math $` binding or a `name: INTEGER`
    /// search parameter. Real rule applications never come through here, so
    /// their strict `:=` grammar (and its error spans) is untouched.
    fn parsePlaceholderBindings(self: *Parser) !PlaceholderBindings {
        var bindings = std.ArrayListUnmanaged(ArgBinding).empty;
        var params = std.ArrayListUnmanaged(SearchParam).empty;
        self.skipProofWhitespace();
        if (self.peek() == ')') {
            return .{
                .bindings = try bindings.toOwnedSlice(self.allocator),
                .params = try params.toOwnedSlice(self.allocator),
            };
        }
        while (true) {
            const start = self.pos;
            const name = try self.parseIdentifier();
            const name_span = Span{
                .start = start,
                .end = start + name.len,
            };
            self.skipHorizontalSpace();
            try self.expect(':');
            if (self.peek() == '=') {
                self.pos += 1;
                const formula = try self.parseMathString();
                try bindings.append(self.allocator, .{
                    .name = name,
                    .name_span = name_span,
                    .formula = formula,
                    .span = .{
                        .start = start,
                        .end = formula.span.end,
                    },
                });
            } else {
                self.skipHorizontalSpace();
                const value_start = self.pos;
                const value = try self.parseNumber();
                try params.append(self.allocator, .{
                    .name = name,
                    .name_span = name_span,
                    .value = value,
                    .value_span = .{
                        .start = value_start,
                        .end = self.pos,
                    },
                    .span = .{
                        .start = start,
                        .end = self.pos,
                    },
                });
            }
            self.skipProofWhitespace();
            if (self.peek() != ',') break;
            self.pos += 1;
            self.skipProofWhitespace();
        }
        return .{
            .bindings = try bindings.toOwnedSlice(self.allocator),
            .params = try params.toOwnedSlice(self.allocator),
        };
    }

    fn parseRefs(self: *Parser) ![]const Ref {
        var refs = std.ArrayListUnmanaged(Ref).empty;
        self.skipProofWhitespace();
        if (self.peek() == ']') {
            return try refs.toOwnedSlice(self.allocator);
        }
        while (true) {
            try refs.append(self.allocator, try self.parseRef());
            self.skipProofWhitespace();
            if (self.peek() != ',') break;
            self.pos += 1;
            self.skipProofWhitespace();
        }
        return try refs.toOwnedSlice(self.allocator);
    }

    fn parseRef(self: *Parser) !Ref {
        self.skipProofWhitespace();
        const start = self.pos;
        if (self.peek() == '#') {
            self.pos += 1;
            self.skipHorizontalSpace();
            if (std.ascii.isDigit(self.peek())) {
                const index = try self.parseNumber();
                return .{ .hyp = .{
                    .index = index,
                    .span = .{
                        .start = start,
                        .end = self.pos,
                    },
                } };
            }
            const name = try self.parseIdentifier();
            return .{ .hyp = .{
                .index = 0,
                .name = name,
                .span = .{
                    .start = start,
                    .end = self.pos,
                },
            } };
        }
        if (try self.parseOpenGoal()) |name| {
            return .{
                .application = try self.parseRuleApplicationAfterName(
                    start,
                    name,
                ),
            };
        }
        var label = try self.parseIdentifier();
        // `sorry!` is a line-level justification only: a reference slot has
        // no stated goal to admit, so `[sorry!]` fails on the `!`.
        if (self.peek() == '?' or
            (self.peek() == '!' and !std.mem.eql(u8, label, sorry_base)))
        {
            self.pos += 1;
            label = self.src[start..self.pos];
            return .{
                .application = try self.parseRuleApplicationAfterName(
                    start,
                    label,
                ),
            };
        }
        const label_end = self.pos;
        if (self.nextProofTokenIsApplicationDelimiter()) {
            return .{
                .application = try self.parseRuleApplicationAfterName(
                    start,
                    label,
                ),
            };
        }
        return .{ .line = .{
            .label = label,
            .span = .{
                .start = start,
                .end = label_end,
            },
        } };
    }

    fn nextProofTokenIsApplicationDelimiter(self: *Parser) bool {
        const saved = self.pos;
        defer self.pos = saved;
        self.skipProofWhitespace();
        return self.peek() == '(' or self.peek() == '[';
    }

    fn parseMathString(self: *Parser) !MathString {
        self.skipProofWhitespace();
        if (self.peek() != '$') {
            return self.recordErrorAtPos(error.ExpectedMathString);
        }
        const start = self.pos;
        self.pos += 1;
        const math_start = self.pos;
        while (self.pos < self.src.len and self.src[self.pos] != '$') {
            self.pos += 1;
        }
        if (self.pos >= self.src.len) {
            return self.recordErrorAtSpan(error.UnterminatedMathString, .{
                .start = start,
                .end = @min(start + 1, self.src.len),
            });
        }
        const text = self.src[math_start..self.pos];
        self.pos += 1;
        return .{
            .text = text,
            .span = .{
                .start = start,
                .end = self.pos,
            },
        };
    }

    fn parseLemmaHeaderTail(self: *Parser) ![]const u8 {
        self.skipHorizontalSpace();
        const start = self.pos;
        while (self.pos < self.src.len) {
            if (self.src[self.pos] == '$') {
                const math_start = self.pos;
                self.pos += 1;
                while (self.pos < self.src.len and self.src[self.pos] != '$') {
                    self.pos += 1;
                }
                if (self.pos >= self.src.len) {
                    return self.recordErrorAtSpan(
                        error.UnterminatedMathString,
                        .{
                            .start = math_start,
                            .end = @min(math_start + 1, self.src.len),
                        },
                    );
                }
                self.pos += 1;
                continue;
            }
            if (self.pos + 1 < self.src.len and
                self.src[self.pos] == '-' and
                self.src[self.pos + 1] == '-')
            {
                break;
            }
            if (self.src[self.pos] == '\n') {
                const next_start = self.pos + 1;
                if (self.lineIsUnderline(next_start)) break;
            }
            self.pos += 1;
        }
        var end = self.pos;
        while (end > start and
            (isHorizontalSpace(self.src[end - 1]) or
                self.src[end - 1] == '\n'))
        {
            end -= 1;
        }
        self.last_header_tail_span = .{ .start = start, .end = end };
        return self.src[start..end];
    }

    fn parseRequiredUnderlineLine(self: *Parser) !Span {
        const start = self.pos;
        if (!self.lineIsUnderline(start)) {
            return self.recordErrorAtSpan(
                error.ExpectedBlockUnderline,
                self.underlineDiagnosticSpan(start),
            );
        }
        self.pos = self.lineEnd(start);
        self.consumeNewline();
        return .{
            .start = start,
            .end = self.pos,
        };
    }

    fn lineStartsProofLine(self: *Parser) bool {
        var i = self.pos;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        if (i >= self.src.len or !isIdentStart(self.src[i])) return false;
        i += 1;
        while (i < self.src.len and isIdentChar(self.src[i])) : (i += 1) {}
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        return i < self.src.len and self.src[i] == ':';
    }

    fn parseIdentifier(self: *Parser) ![]const u8 {
        self.skipHorizontalSpace();
        const start = self.pos;
        if (start >= self.src.len or !isIdentStart(self.src[start])) {
            return self.recordErrorAtPos(error.ExpectedIdentifier);
        }
        self.pos += 1;
        while (self.pos < self.src.len and isIdentChar(self.src[self.pos])) {
            self.pos += 1;
        }
        return self.src[start..self.pos];
    }

    fn parseNumber(self: *Parser) !usize {
        self.skipHorizontalSpace();
        if (self.pos >= self.src.len or
            !std.ascii.isDigit(self.src[self.pos]))
        {
            return self.recordErrorAtPos(error.ExpectedNumber);
        }
        var value: usize = 0;
        while (self.pos < self.src.len and
            std.ascii.isDigit(self.src[self.pos]))
        {
            value = std.math.mul(usize, value, 10) catch
                return self.recordErrorAtPos(error.NumberOutOfRange);
            value = std.math.add(
                usize,
                value,
                self.src[self.pos] - '0',
            ) catch return self.recordErrorAtPos(error.NumberOutOfRange);
            self.pos += 1;
        }
        return value;
    }

    fn expectProofBy(self: *Parser) !void {
        self.skipProofWhitespace();
        const start = self.pos;
        const actual = try self.parseIdentifier();
        if (!std.mem.eql(u8, actual, "by")) {
            return self.recordErrorAtSpan(error.ExpectedBy, .{
                .start = start,
                .end = start + actual.len,
            });
        }
    }

    fn expect(self: *Parser, ch: u8) !void {
        self.skipHorizontalSpace();
        if (self.peek() != ch) {
            return self.recordErrorAtPos(error.UnexpectedCharacter);
        }
        self.pos += 1;
    }

    fn expectProof(self: *Parser, ch: u8) !void {
        self.skipProofWhitespace();
        if (self.peek() != ch) {
            return self.recordErrorAtPos(error.UnexpectedCharacter);
        }
        self.pos += 1;
    }

    fn expectLineEnd(self: *Parser) !void {
        self.skipHorizontalSpace();
        self.skipLineComment();
        if (self.pos >= self.src.len) return;
        if (self.src[self.pos] != '\n') {
            return self.recordErrorAtPos(error.ExpectedLineEnd);
        }
        self.consumeNewline();
    }

    fn consumeNewline(self: *Parser) void {
        if (self.pos < self.src.len and self.src[self.pos] == '\n') {
            self.pos += 1;
        }
    }

    fn peek(self: *Parser) u8 {
        if (self.pos >= self.src.len) return 0;
        return self.src[self.pos];
    }

    fn skipLineComment(self: *Parser) void {
        if (self.pos + 1 < self.src.len and
            self.src[self.pos] == '-' and
            self.src[self.pos + 1] == '-')
        {
            while (self.pos < self.src.len and self.src[self.pos] != '\n') : (self.pos += 1) {}
        }
    }

    fn skipHorizontalSpace(self: *Parser) void {
        while (self.pos < self.src.len and
            isHorizontalSpace(self.src[self.pos]))
        {
            self.pos += 1;
        }
    }

    fn skipProofWhitespace(self: *Parser) void {
        while (true) {
            self.skipHorizontalSpace();
            if (self.pos + 1 < self.src.len and
                self.src[self.pos] == '-' and
                self.src[self.pos + 1] == '-')
            {
                while (self.pos < self.src.len and
                    self.src[self.pos] != '\n')
                {
                    self.pos += 1;
                }
                continue;
            }
            if (self.pos < self.src.len and self.src[self.pos] == '\n') {
                self.pos += 1;
                continue;
            }
            break;
        }
    }

    fn consumeOptionalProofDelimiter(
        self: *Parser,
        ch: u8,
    ) ?usize {
        const saved = self.pos;
        self.skipProofWhitespace();
        if (self.peek() == ch) {
            const start = self.pos;
            self.pos += 1;
            return start;
        }
        self.pos = saved;
        return null;
    }

    fn skipBlankLines(self: *Parser) void {
        self.pos = self.skipBlankLinesFrom(self.pos);
    }

    fn skipProofLineTriviaFrom(
        self: *Parser,
        start: usize,
    ) usize {
        var i = start;
        while (true) {
            const line_start = i;
            while (i < self.src.len and isHorizontalSpace(self.src[i])) {
                i += 1;
            }
            if (i >= self.src.len) return i;
            if (self.lineStartsComment(i)) {
                if (self.lineStartsAnnotation(i)) return line_start;
                i = self.nextLineStart(i);
                continue;
            }
            if (self.src[i] != '\n') return line_start;
            i += 1;
        }
    }

    fn skipBlockTriviaAndCaptureAnnotations(
        self: *Parser,
    ) ![]const []const u8 {
        var annotations = std.ArrayListUnmanaged([]const u8).empty;
        while (true) {
            const line_start = self.pos;
            self.skipHorizontalSpace();
            if (self.pos >= self.src.len) break;
            if (self.src[self.pos] == '\n') {
                self.pos += 1;
                continue;
            }
            if (!self.lineStartsComment(self.pos)) {
                self.pos = line_start;
                break;
            }
            if (self.lineStartsAnnotation(self.pos)) {
                // Blank `--|` lines are kept as paragraph breaks in the
                // item's doc comment; directive consumers skip them.
                try annotations.append(
                    self.allocator,
                    self.annotationTextFromLine(self.pos),
                );
            }
            self.pos = self.nextLineStart(self.pos);
        }
        return try annotations.toOwnedSlice(self.allocator);
    }

    fn skipBlankLinesFrom(self: *Parser, start: usize) usize {
        var i = start;
        while (true) {
            const line_start = i;
            while (i < self.src.len and isHorizontalSpace(self.src[i])) {
                i += 1;
            }
            if (i >= self.src.len) return i;
            if (i + 1 < self.src.len and
                self.src[i] == '-' and
                self.src[i + 1] == '-')
            {
                while (i < self.src.len and self.src[i] != '\n') : (i += 1) {}
                if (i < self.src.len) i += 1;
                continue;
            }
            if (self.src[i] != '\n') return line_start;
            i += 1;
        }
    }

    fn lineStartsComment(self: *const Parser, start: usize) bool {
        return start + 1 < self.src.len and
            self.src[start] == '-' and
            self.src[start + 1] == '-';
    }

    fn lineStartsAnnotation(self: *const Parser, start: usize) bool {
        return start + 2 < self.src.len and
            self.src[start] == '-' and
            self.src[start + 1] == '-' and
            self.src[start + 2] == '|';
    }

    fn annotationTextFromLine(
        self: *const Parser,
        start: usize,
    ) []const u8 {
        var text_start = start + 3;
        const line_end = self.lineEnd(start);
        while (text_start < line_end and
            isHorizontalSpace(self.src[text_start]))
        {
            text_start += 1;
        }
        var text_end = line_end;
        while (text_end > text_start and
            (isHorizontalSpace(self.src[text_end - 1]) or
                self.src[text_end - 1] == '\r'))
        {
            text_end -= 1;
        }
        return self.src[text_start..text_end];
    }

    fn lineLooksLikeItemHeader(
        self: *Parser,
        line_start: usize,
    ) bool {
        if (!self.lineStartsItemHeaderLead(line_start)) return false;
        self.pos = line_start;
        return true;
    }

    fn lineStartsItemHeaderLead(
        self: *const Parser,
        line_start: usize,
    ) bool {
        var i = line_start;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        if (i >= self.src.len or self.src[i] == '\n') return false;
        if (i + 1 < self.src.len and
            self.src[i] == '-' and
            self.src[i + 1] == '-')
        {
            return false;
        }
        const ident_start = i;
        if (!isIdentStart(self.src[ident_start])) return false;
        i += 1;
        while (i < self.src.len and isIdentChar(self.src[i])) : (i += 1) {}
        const ident = self.src[ident_start..i];
        if (std.mem.eql(u8, ident, "def")) {
            return self.lineLooksLikeDefHeader(i);
        }
        if (std.mem.eql(u8, ident, "lemma")) {
            return self.lineLooksLikeLemmaHeader(i);
        }
        // A block may be named after a notation keyword, so a line that
        // does not read as a notation header still gets the block check.
        if (isNotationKeyword(ident) and self.lineLooksLikeNotationHeader(i)) {
            return true;
        }
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        const header_ok = i >= self.src.len or
            self.src[i] == '\n' or
            (i + 1 < self.src.len and
                self.src[i] == '-' and
                self.src[i + 1] == '-');
        if (!header_ok) return false;
        const next_start = self.nextLineStart(line_start);
        return next_start < self.src.len and self.lineIsUnderline(next_start);
    }

    fn lineLooksLikeDefHeader(
        self: *const Parser,
        after_keyword: usize,
    ) bool {
        var i = after_keyword;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        if (i >= self.src.len or !isIdentStart(self.src[i])) return false;
        i += 1;
        while (i < self.src.len and isIdentChar(self.src[i])) : (i += 1) {}

        while (i < self.src.len) {
            if (self.src[i] == '$') {
                i += 1;
                while (i < self.src.len and self.src[i] != '$') : (i += 1) {}
                if (i >= self.src.len) return false;
                i += 1;
                continue;
            }
            if (i + 1 < self.src.len and
                self.src[i] == '-' and
                self.src[i + 1] == '-')
            {
                return false;
            }
            if (self.src[i] == '=') return true;
            if (self.src[i] == '\n') return false;
            i += 1;
        }
        return false;
    }

    /// Keyword followed by the named term on the same line. (A theorem block
    /// named `prefix` has nothing after the name.)
    fn lineLooksLikeNotationHeader(
        self: *const Parser,
        after_keyword: usize,
    ) bool {
        var i = after_keyword;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        return i < self.src.len and isIdentStart(self.src[i]);
    }

    fn lineLooksLikeLemmaHeader(
        self: *const Parser,
        after_keyword: usize,
    ) bool {
        var i = after_keyword;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        if (i >= self.src.len or !isIdentStart(self.src[i])) return false;
        i += 1;
        while (i < self.src.len and isIdentChar(self.src[i])) : (i += 1) {}

        var saw_colon = false;
        while (i < self.src.len) {
            if (self.src[i] == '$') {
                i += 1;
                while (i < self.src.len and self.src[i] != '$') : (i += 1) {}
                if (i >= self.src.len) return false;
                i += 1;
                continue;
            }
            if (i + 1 < self.src.len and
                self.src[i] == '-' and
                self.src[i + 1] == '-')
            {
                const next_start = self.nextLineStart(i);
                return saw_colon and
                    next_start < self.src.len and
                    self.lineIsUnderline(next_start);
            }
            if (self.src[i] == ':') saw_colon = true;
            if (self.src[i] == '\n') {
                const next_start = i + 1;
                if (self.lineIsUnderline(next_start)) return saw_colon;
            }
            i += 1;
        }
        return false;
    }

    fn lineIsUnderline(self: *const Parser, line_start: usize) bool {
        var i = line_start;
        while (i < self.src.len and isHorizontalSpace(self.src[i])) : (i += 1) {}
        const line_end = self.lineEnd(i);
        const trimmed = std.mem.trimEnd(
            u8,
            self.src[i..line_end],
            " \t\r",
        );
        if (trimmed.len < 3) return false;
        for (trimmed) |ch| {
            if (ch != '-') return false;
        }
        return true;
    }

    fn lineEnd(self: *const Parser, start: usize) usize {
        var i = start;
        while (i < self.src.len and self.src[i] != '\n') : (i += 1) {}
        return i;
    }

    fn nextLineStart(self: *const Parser, start: usize) usize {
        var i = self.lineEnd(start);
        if (i < self.src.len) i += 1;
        return i;
    }

    fn setCurrentBlockContext(
        self: *Parser,
        name: []const u8,
        name_start: usize,
    ) void {
        self.current_block_name = name;
        self.current_block_name_span = .{
            .start = name_start,
            .end = name_start + name.len,
        };
    }

    fn recordErrorAtPos(self: *Parser, err: ParseError) ParseError {
        self.last_error_span = self.tokenSpanAt(self.pos);
        return err;
    }

    fn recordErrorAtSpan(
        self: *Parser,
        err: ParseError,
        span: Span,
    ) ParseError {
        self.last_error_span = span;
        return err;
    }

    fn tokenSpanAt(self: *const Parser, pos_raw: usize) Span {
        const start = @min(pos_raw, self.src.len);
        const end = if (start < self.src.len) start + 1 else start;
        return .{
            .start = start,
            .end = end,
        };
    }

    fn underlineDiagnosticSpan(self: *const Parser, start: usize) Span {
        const clamped_start = @min(start, self.src.len);
        const line_end = self.lineEnd(clamped_start);
        if (line_end > clamped_start) {
            return .{
                .start = clamped_start,
                .end = line_end,
            };
        }
        return self.tokenSpanAt(clamped_start);
    }
};

fn isHorizontalSpace(ch: u8) bool {
    return ch == ' ' or ch == '\t' or ch == '\r';
}

fn isIdentStart(ch: u8) bool {
    return std.ascii.isAlphabetic(ch) or ch == '_';
}

const isIdentChar = @import("./idents.zig").isIdentChar;

/// The admitted-line justification, `by sorry!`: the line is accepted as a
/// proof of its goal with no rule, and the MMB carries a `Sorry` opcode at
/// that line. The `!` is not an identifier character, so a theory cannot
/// declare a rule of this name.
pub const sorry_base = "sorry";
pub const sorry_name = sorry_base ++ "!";

pub fn isSorryRuleName(name: []const u8) bool {
    return std.mem.eql(u8, name, sorry_name);
}

/// An open goal, `by ?` or `[?]` in a reference slot: a step still to be
/// proved. Analysis admits it and reports its goal; a compile refuses it.
/// `?` is not an identifier character, so no rule can have this name.
pub const open_goal_name = "?";

pub fn isOpenGoalRuleName(name: []const u8) bool {
    return std.mem.eql(u8, name, open_goal_name);
}

/// A tactic marker, `name?`: a search that a host runs and replaces by the
/// proof it finds (`tactic/api.zig`). Any identifier may stand
/// before the `?`; which names are tactics is the host's registry's to say.
/// `?` is not an identifier character, so no rule can have such a name.
pub fn isSearchPlaceholderRuleName(name: []const u8) bool {
    return name.len > 1 and name[name.len - 1] == '?';
}

/// A tactic call, `name!`: the tactic whose marker is `name?`, run by the
/// check of its line, which goes on with the proof the tactic finds
/// (`tactic/call.zig`). `!` is not an identifier character, so no rule can
/// have such a name. `sorry!` is not a call.
pub fn isTacticCallName(name: []const u8) bool {
    return name.len > 1 and name[name.len - 1] == '!' and !isSorryRuleName(name);
}

pub fn applicationHasTacticCall(application: RuleApplication) bool {
    if (isTacticCallName(application.rule_name)) return true;
    for (application.refs) |ref| switch (ref) {
        .application => |child| if (applicationHasTacticCall(child)) return true,
        .hyp, .line => {},
    };
    return false;
}

/// The first open goal in `application`, itself or an inline application
/// nested in its references, in source order.
pub fn findOpenGoal(application: RuleApplication) ?RuleApplication {
    if (isOpenGoalRuleName(application.rule_name)) return application;
    for (application.refs) |ref| {
        switch (ref) {
            .application => |child| {
                if (findOpenGoal(child)) |found| return found;
            },
            .hyp, .line => {},
        }
    }
    return null;
}

pub fn applicationHasSearchPlaceholder(application: RuleApplication) bool {
    if (isSearchPlaceholderRuleName(application.rule_name)) return true;
    for (application.refs) |ref| {
        switch (ref) {
            .application => |child| {
                if (applicationHasSearchPlaceholder(child)) return true;
            },
            .hyp, .line => {},
        }
    }
    return false;
}

pub fn containsLabel(labels: []const []const u8, label: []const u8) bool {
    for (labels) |candidate| {
        if (std.mem.eql(u8, candidate, label)) return true;
    }
    return false;
}

/// The first reference in `application`, inline applications included,
/// to a line labelled in `labels`.
pub fn findLineRef(
    application: RuleApplication,
    labels: []const []const u8,
) ?LineRef {
    for (application.refs) |ref| {
        switch (ref) {
            .line => |line| if (containsLabel(labels, line.label)) return line,
            .application => |child| {
                if (findLineRef(child, labels)) |line| return line;
            },
            .hyp => {},
        }
    }
    return null;
}
