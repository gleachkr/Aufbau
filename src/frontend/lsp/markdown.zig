const std = @import("std");
const parse = @import("../parse_recovery.zig");
const proof_script = @import("../proof_script.zig");
const source = @import("source.zig");
const Types = @import("types.zig");
const text_util = @import("../text_util.zig");

const BinderDecl = Types.BinderDecl;
const DeclarationKind = Types.DeclarationKind;
const SourceSpan = source.SourceSpan;
const trimMathWhitespace = source.trimMathWhitespace;

/// A partly inferred expression shows its unknowns, so it needs no caption
/// of its own.
pub fn inferredHoleMarkdown(
    allocator: std.mem.Allocator,
    expression: []const u8,
) ![]const u8 {
    return try std.fmt.allocPrint(allocator, "```mm0\n$ {s} $\n```", .{expression});
}

pub fn sortMarkdown(
    allocator: std.mem.Allocator,
    sort: parse.SortStmt,
    annotations: []const []const u8,
) ![]const u8 {
    return text_util.allocRender(
        allocator,
        writeSortMarkdown,
        .{ sort, annotations },
    );
}

fn writeSortMarkdown(
    writer: *std.Io.Writer,
    sort: parse.SortStmt,
    annotations: []const []const u8,
) !void {
    try writer.writeAll("```mm0\n");
    try writeAnnotationLines(writer, annotations);
    try writeSortModifiers(writer, sort.modifiers);
    try writer.print("sort {s};\n```", .{sort.name});
    try writeDocComment(writer, annotations);
}

/// `body` is a definition's body math string, without its delimiters.
pub fn termMarkdown(
    allocator: std.mem.Allocator,
    body: ?[]const u8,
    term: parse.TermStmt,
    annotations: []const []const u8,
) ![]const u8 {
    return text_util.allocRender(
        allocator,
        writeTermMarkdown,
        .{ body, term, annotations },
    );
}

fn writeTermMarkdown(
    writer: *std.Io.Writer,
    body_source: ?[]const u8,
    term: parse.TermStmt,
    annotations: []const []const u8,
) !void {
    try writer.writeAll("```mm0\n");
    try writeAnnotationLines(writer, annotations);
    try writer.print("{s} {s}", .{
        if (term.is_def) "def" else "term",
        term.name,
    });
    try writeCompactArgList(writer, term.arg_names, term.args);
    try writer.print(": {s}", .{term.ret_sort_name});
    try writeDeps(writer, term.ret_deps, term.arg_names, term.args, term.args.len);
    if (term.is_def) {
        if (body_source) |body| {
            try writer.writeAll(" =\n");
            try writeMathLine(writer, "  ", body);
        } else {
            try writer.writeAll(" = …");
        }
    }
    try writer.writeAll(";\n```");
    try writeDocComment(writer, annotations);
}

/// `stmt` is the assertion's statement in `text`.
pub fn assertionMarkdown(
    allocator: std.mem.Allocator,
    text: []const u8,
    stmt: SourceSpan,
    assertion: parse.AssertionStmt,
    annotations: []const []const u8,
) ![]const u8 {
    return text_util.allocRender(
        allocator,
        writeAssertionMarkdown,
        .{ allocator, text, stmt, assertion, annotations },
    );
}

fn writeAssertionMarkdown(
    writer: *std.Io.Writer,
    allocator: std.mem.Allocator,
    text: []const u8,
    stmt: SourceSpan,
    assertion: parse.AssertionStmt,
    annotations: []const []const u8,
) !void {
    const kind: DeclarationKind = switch (assertion.kind) {
        .axiom => .axiom,
        .theorem => .theorem,
    };
    try writer.writeAll("```mm0\n");
    try writeAnnotationLines(writer, annotations);
    try writer.print("{s} {s}", .{ kind.label(), assertion.name });
    try writeCompactArgList(writer, assertion.arg_names, assertion.args);
    try writer.writeAll(":\n");

    const math_strings = try source.mathStringsBeforeByte(
        allocator,
        text,
        stmt,
        '=',
    );
    defer allocator.free(math_strings);
    const expected = assertion.hyps.len + 1;
    if (math_strings.len >= expected) {
        for (math_strings[0..assertion.hyps.len]) |hyp| {
            try writeMathLine(writer, "  ", hyp.text);
            try writer.writeAll(" >\n");
        }
        try writeMathLine(
            writer,
            "  ",
            math_strings[assertion.hyps.len].text,
        );
        try writer.writeAll(";\n```");
    } else {
        try writer.writeAll("  …;\n```");
    }
    try writeDocComment(writer, annotations);
}

pub fn lemmaMarkdown(
    allocator: std.mem.Allocator,
    block: proof_script.ProofBlock,
) ![]const u8 {
    return text_util.allocRender(allocator, writeLemmaMarkdown, .{block});
}

fn writeLemmaMarkdown(
    writer: *std.Io.Writer,
    block: proof_script.ProofBlock,
) !void {
    try writer.writeAll("```auf\n");
    try writeAnnotationLines(writer, block.annotations);
    try writer.print("lemma {s}", .{block.name});
    if (block.header_tail.len != 0) {
        try writer.print(" {s}", .{block.header_tail});
    }
    try writer.writeAll("\n```");
    try writeDocComment(writer, block.annotations);
}

/// A proof line as a reference to it shows it: its assertion.
pub fn proofLineMarkdown(
    allocator: std.mem.Allocator,
    line: proof_script.ProofLine,
) ![]const u8 {
    return try std.fmt.allocPrint(
        allocator,
        "```mm0\n${s}$\n```",
        .{line.assertion.text},
    );
}

/// The other way to refer to a hypothesis than the one hovered: its
/// position for a name, its name for a position.
pub const OtherHypRef = union(enum) {
    index: usize,
    name: []const u8,
};

/// A hypothesis as a reference to it, or its name in a signature, shows it:
/// its formula (`text`, when it is not already beside the cursor) and the
/// other way to refer to it. With neither known, the hover only says what
/// the token is.
pub fn hypRefMarkdown(
    allocator: std.mem.Allocator,
    text: ?[]const u8,
    other: ?OtherHypRef,
) ![]const u8 {
    return text_util.allocRender(
        allocator,
        writeHypRefMarkdown,
        .{ text, other },
    );
}

fn writeHypRefMarkdown(
    writer: *std.Io.Writer,
    text: ?[]const u8,
    other: ?OtherHypRef,
) !void {
    if (text) |formula| try writer.print("```mm0\n${s}$\n```", .{formula});
    if (other) |ref| {
        if (text != null) try writer.writeAll("\n\n");
        switch (ref) {
            .index => |index| try writer.print("Hypothesis `#{d}`.", .{index}),
            .name => |name| try writer.print("Hypothesis `#{s}`.", .{name}),
        }
    } else if (text == null) {
        try writer.writeAll("Hypothesis.");
    }
}

pub fn sortVarMarkdown(
    allocator: std.mem.Allocator,
    sort_name: []const u8,
) ![]const u8 {
    return try std.fmt.allocPrint(
        allocator,
        "`@vars` dummy of sort `{s}`.",
        .{sort_name},
    );
}

/// A binder as its declaration writes it: `{x: obj}`, `(a: wff x)`,
/// `(.d: obj)`.
pub fn binderMarkdown(
    allocator: std.mem.Allocator,
    binder: BinderDecl,
) ![]const u8 {
    return text_util.allocRender(allocator, writeBinderMarkdown, .{binder});
}

fn writeBinderMarkdown(writer: *std.Io.Writer, binder: BinderDecl) !void {
    const braces = binder.bound and !binder.dummy;
    try writer.print("```mm0\n{s}{s}{s}: {s}", .{
        if (braces) "{" else "(",
        if (binder.dummy) "." else "",
        binder.name,
        binder.sort_name,
    });
    for (binder.deps) |dep| try writer.print(" {s}", .{dep});
    try writer.print("{s}\n```", .{if (braces) "}" else ")"});
}

/// Hover text for the `sorry!` justification, which resolves to no rule.
pub const sorry_markdown =
    \\`sorry!` admits this line: the goal is accepted without a proof.
    \\
    \\The rest of the block is checked as usual and later lines may cite
    \\this one, but the theorem is not verified — the compiler reports a
    \\warning here, and the verifier rejects the output.
;

/// Hover text for a tactic call, `name!`, which resolves to no rule.
pub const tactic_call_markdown =
    \\A tactic call: the compiler runs the search each time it checks this
    \\line, and goes on with the proof found.
    \\
    \\To see that proof, write `?` for the `!` and ask for code actions.
;

/// Hover text for an open goal, `?`, which resolves to no rule.
pub const open_goal_markdown =
    \\`?` is an open goal: this step is still to be proved.
    \\
    \\Its goal is taken as given, so the rest of the proof checks against
    \\it, but the proof does not compile until every open goal is replaced
    \\by a rule application.
;

/// The hover of a named unknown the check has no value for.
pub fn namedUnknownMarkdown(
    allocator: std.mem.Allocator,
    sort: []const u8,
) ![]const u8 {
    return try std.fmt.allocPrint(
        allocator,
        "Named unknown of sort `{s}`, not yet fixed.",
        .{sort},
    );
}

// The error hovers name nothing the cursor is on: the token is the one
// hovered, and the rule or block it belongs to is on the same line.
pub const unknown_rule_markdown = "Unknown rule.";
pub const unknown_line_markdown = "Unknown proof line.";
pub const unknown_hyp_markdown = "Unknown hypothesis.";
pub const unknown_named_hyp_markdown = "Unknown hypothesis: no hypothesis binder has this name.";
pub const ambiguous_hyp_markdown = "Ambiguous hypothesis: the name matches more than one hypothesis.";
pub const unknown_binding_markdown = "Unknown binder: the rule has no binder of this name.";

fn writeSortModifiers(writer: anytype, modifiers: anytype) !void {
    if (modifiers.strict) try writer.writeAll("strict ");
    if (modifiers.provable) try writer.writeAll("provable ");
    if (modifiers.pure) try writer.writeAll("pure ");
    if (modifiers.free) try writer.writeAll("free ");
}

/// A declaration's hover is the declaration in a code fence with its
/// `@directive` annotations, then the doc comment as markdown prose. A `--|` line is a directive when it starts with `@` and
/// doc text otherwise (the mm0-rs doc-comment convention, which the MM0 spec
/// calls a "special comment"); the two are interleaved freely in the source
/// and split here.
fn isDirective(annotation: []const u8) bool {
    return annotation.len != 0 and annotation[0] == '@';
}

/// The declaration's directives, one `--| …` line each, exactly as they
/// precede it in the source. They are part of what the declaration means
/// (`@rewrite` makes an axiom a rewrite rule, `@view`/`@recover` decide how
/// a rule's binders get inferred), so the hover shows them in full rather
/// than summarising their names.
fn writeAnnotationLines(
    writer: anytype,
    annotations: []const []const u8,
) !void {
    for (annotations) |annotation| {
        if (!isDirective(annotation)) continue;
        try writer.print("--| {s}\n", .{annotation});
    }
}

/// The doc comment, appended after the code fence as markdown paragraphs.
/// Consecutive prose lines form one paragraph; a blank `--|` line separates
/// paragraphs. Leading, trailing, and repeated blanks are dropped.
fn writeDocComment(
    writer: anytype,
    annotations: []const []const u8,
) !void {
    var wrote_any = false;
    var pending_break = false;
    for (annotations) |annotation| {
        if (isDirective(annotation)) continue;
        if (annotation.len == 0) {
            pending_break = wrote_any;
            continue;
        }
        try writer.writeAll(if (!wrote_any or pending_break) "\n\n" else "\n");
        try writer.writeAll(annotation);
        wrote_any = true;
        pending_break = false;
    }
}

fn writeMathLine(
    writer: anytype,
    indent: []const u8,
    math: []const u8,
) !void {
    const trimmed = trimMathWhitespace(math);
    try writer.print("{s}$ ", .{indent});
    var pos: usize = 0;
    while (pos < trimmed.len) {
        const nl = std.mem.indexOfScalar(u8, trimmed[pos..], '\n');
        const line_end = if (nl) |rel| pos + rel else trimmed.len;
        if (pos != 0) try writer.print("\n{s}  ", .{indent});
        try writer.writeAll(std.mem.trim(u8, trimmed[pos..line_end], " \t\r"));
        if (nl == null) break;
        pos = line_end + 1;
    }
    try writer.writeAll(" $");
}

fn writeCompactArgList(
    writer: anytype,
    names: []const ?[]const u8,
    args: []const parse.ArgInfo,
) !void {
    var i: usize = 0;
    while (i < args.len) {
        var end = i + 1;
        while (end < args.len and canGroupArgs(names, args, i, end)) {
            end += 1;
        }
        try writeArgGroup(writer, names, args, i, end);
        i = end;
    }
}

fn canGroupArgs(
    names: []const ?[]const u8,
    args: []const parse.ArgInfo,
    first: usize,
    next: usize,
) bool {
    if (first >= names.len or next >= names.len) return false;
    if (names[first] == null or names[next] == null) return false;
    const a = args[first];
    const b = args[next];
    if (a.bound != b.bound) return false;
    if (!std.mem.eql(u8, a.sort_name, b.sort_name)) return false;
    if (a.bound) return true;
    return a.deps == b.deps;
}

fn writeArgGroup(
    writer: anytype,
    names: []const ?[]const u8,
    args: []const parse.ArgInfo,
    start: usize,
    end: usize,
) !void {
    const arg = args[start];
    const open: u8 = if (arg.bound) '{' else '(';
    const close: u8 = if (arg.bound) '}' else ')';
    try writer.print(" {c}", .{open});
    for (start..end) |idx| {
        if (idx != start) try writer.writeAll(" ");
        if (idx < names.len) {
            if (names[idx]) |name| {
                try writer.writeAll(name);
            } else {
                try writer.writeAll("_");
            }
        } else {
            try writer.writeAll("_");
        }
    }
    try writer.print(": {s}", .{arg.sort_name});
    if (!arg.bound) {
        try writeDeps(writer, arg.deps, names, args, start);
    }
    try writer.print("{c}", .{close});
}

fn writeDeps(
    writer: anytype,
    deps: u55,
    names: []const ?[]const u8,
    args: []const parse.ArgInfo,
    before: usize,
) !void {
    if (deps == 0) return;
    var bound_slot: usize = 0;
    var idx: usize = 0;
    while (idx < before) : (idx += 1) {
        if (!args[idx].bound) continue;
        const bit = @as(u55, 1) << @intCast(bound_slot);
        bound_slot += 1;
        if ((deps & bit) == 0) continue;
        if (idx >= names.len) continue;
        const name = names[idx] orelse continue;
        try writer.print(" {s}", .{name});
    }
}
