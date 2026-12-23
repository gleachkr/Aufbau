//! Math text cut into tokens, for the compiler's MM0 parser (`parse.zig`).
//!
//! A proof repeats itself: lines differ from the ones above in a corner, and
//! long terms are copied from line to line. One `MathReader` may read all
//! texts of a proof block. It then looks up what a token means once, and the
//! parser reads each parenthesized group once. That holds only while tokens
//! keep their meaning, so a reader must not outlive a declaration of a term
//! or notation, and all its texts are parsed with the same variables.
//! (Variables may be added, as `@vars` tokens are, before the text that first
//! names them is parsed.)
const std = @import("std");
const Expr = @import("./parsed_expr.zig").Expr;
const ExprId = @import("./expr.zig").ExprId;
const parse = @import("./parse.zig");

/// What a token stands for in math text.
pub const Meaning = struct {
    /// At the start of an expression.
    lead: Lead,
    /// After an operand.
    infix: ?parse.InfixEnv,
};

pub const Lead = union(enum) {
    variable: *const Expr,
    hole: struct {
        sort: u7,
        named: bool,
    },
    /// A formula marker, which is skipped.
    marker,
    prefix: parse.PrefixEnv,
    term: u32,
    unknown,
};

pub const Token = struct {
    start: usize,
    end: usize,
    /// For a `(`, the index of the `)` that matches it, or 0 if none does.
    close: u32 = 0,
    /// Index into `MathReader.words`, or into `MathReader.groups` for a `(`
    /// that is matched. Null when it was not looked up: for a `(` that is
    /// not, and for the tokens inside a group known already.
    id: ?u32 = null,
};

pub const Word = struct {
    text: []const u8,
    /// Null until the parser first asks.
    meaning: ?Meaning = null,
};

pub const Group = struct {
    /// Null until it is parsed, and always for a group with a hole: each
    /// hole is its own.
    expr: ?*const Expr = null,
    /// How many levels the parser nests inside it.
    depth: u32 = 0,
};

pub const MathReader = struct {
    allocator: std.mem.Allocator,
    text: []const u8 = "",
    tokens: std.ArrayListUnmanaged(Token) = .empty,
    /// Whether the text last parsed has a hole.
    holey: bool = false,
    /// The `(` tokens not yet closed while a text is cut.
    open: std.ArrayListUnmanaged(u32) = .empty,
    words: std.ArrayListUnmanaged(Word) = .empty,
    word_ids: std.StringHashMapUnmanaged(u32) = .empty,
    groups: std.ArrayListUnmanaged(Group) = .empty,
    /// By text, parentheses included.
    group_ids: std.StringHashMapUnmanaged(u32) = .empty,
    /// The expressions in `groups`, each with its interned form once it has
    /// one (`TheoremContext.internRead`).
    interned: std.AutoHashMapUnmanaged(*const Expr, ?ExprId) = .empty,

    /// The texts read must outlive the reader.
    pub fn init(allocator: std.mem.Allocator) MathReader {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *MathReader) void {
        self.tokens.deinit(self.allocator);
        self.open.deinit(self.allocator);
        self.words.deinit(self.allocator);
        self.word_ids.deinit(self.allocator);
        self.groups.deinit(self.allocator);
        self.group_ids.deinit(self.allocator);
        self.interned.deinit(self.allocator);
    }

    /// Make `text` the text to parse.
    pub fn cut(
        self: *MathReader,
        text: []const u8,
        left_delims: *const [256]bool,
        right_delims: *const [256]bool,
    ) std.mem.Allocator.Error!void {
        self.text = text;
        self.tokens.clearRetainingCapacity();
        self.open.clearRetainingCapacity();
        var pos: usize = 0;
        while (nextToken(text, &pos, left_delims, right_delims)) |token| {
            const at: u32 = @intCast(self.tokens.items.len);
            if (token.end - token.start == 1) switch (text[token.start]) {
                '(' => try self.open.append(self.allocator, at),
                ')' => if (self.open.pop()) |start| {
                    self.tokens.items[start].close = at;
                },
                else => {},
            };
            try self.tokens.append(self.allocator, token);
        }

        const first_new = self.groups.items.len;
        var at: usize = 0;
        while (at < self.tokens.items.len) : (at += 1) {
            const token = &self.tokens.items[at];
            if (!self.isOpen(token.*)) {
                _ = try self.word(token);
            } else if (token.close != 0) {
                const group = try self.group_ids.getOrPut(
                    self.allocator,
                    text[token.start..self.tokens.items[token.close].end],
                );
                if (!group.found_existing) {
                    errdefer self.group_ids.removeByPtr(group.key_ptr);
                    group.value_ptr.* = @intCast(self.groups.items.len);
                    try self.groups.append(self.allocator, .{});
                }
                const id = group.value_ptr.*;
                token.id = id;
                // The words inside are looked up already if the group was
                // parsed before, or stands earlier in this text.
                if (self.groups.items[id].expr != null or
                    (group.found_existing and id >= first_new)) at = token.close;
            }
        }
    }

    /// Whether `token` is a `(`.
    pub fn isOpen(self: *const MathReader, token: Token) bool {
        return token.end - token.start == 1 and self.text[token.start] == '(';
    }

    pub fn tokenText(self: *const MathReader, token: Token) []const u8 {
        return self.text[token.start..token.end];
    }

    /// The entry of `token`, which is no `(`. Valid until the next call.
    pub fn word(self: *MathReader, token: *Token) std.mem.Allocator.Error!*Word {
        if (token.id == null) {
            const text = self.tokenText(token.*);
            const entry = try self.word_ids.getOrPut(self.allocator, text);
            if (!entry.found_existing) {
                errdefer self.word_ids.removeByPtr(entry.key_ptr);
                entry.value_ptr.* = @intCast(self.words.items.len);
                try self.words.append(self.allocator, .{ .text = text });
            }
            token.id = entry.value_ptr.*;
        }
        return &self.words.items[token.id.?];
    }

    /// Keep the expression a parse has read for group `id`.
    pub fn keepGroup(self: *MathReader, id: u32, group: Group) std.mem.Allocator.Error!void {
        // A variable is as quick to intern as to look up.
        if (group.expr.?.* == .term) try self.interned.put(self.allocator, group.expr.?, null);
        self.groups.items[id] = group;
    }
};

/// The next token of `text` at or after `pos`, which moves past it.
pub fn nextToken(
    text: []const u8,
    pos: *usize,
    left_delims: *const [256]bool,
    right_delims: *const [256]bool,
) ?Token {
    while (pos.* < text.len and isWhitespace(text[pos.*])) pos.* += 1;
    if (pos.* >= text.len) return null;

    const start = pos.*;
    while (true) {
        const ch = text[pos.*];
        pos.* += 1;
        if (left_delims[ch] or pos.* >= text.len) break;
        const next_ch = text[pos.*];
        if (isWhitespace(next_ch) or right_delims[next_ch]) break;
    }
    return .{ .start = start, .end = pos.* };
}

fn isWhitespace(ch: u8) bool {
    return ch == ' ' or ch == '\n' or ch == '\t' or ch == '\r';
}
