const std = @import("std");
const TheoremContext = @import("../expr.zig").TheoremContext;
const ExprId = @import("../expr.zig").ExprId;
const Expr = @import("../parsed_expr.zig").Expr;
const MM0Parser = @import("../parse_recovery.zig").MM0Parser;
const MathReader = @import("../parse_recovery.zig").MathReader;
const Sort = @import("../../trusted/sorts.zig").Sort;
const Idents = @import("../idents.zig");

const annotationMatchesTag = Idents.annotationMatchesTag;

const NameExprMap = std.StringHashMap(*const Expr);

pub const SortVarDecl = struct {
    sort_name: []const u8,
    sort_id: u8,
    /// How many were declared before it, of any sort.
    rank: u32,
};

pub const SortVarPool = struct {
    sort_name: []const u8,
    sort_id: u8,
    tokens: std.ArrayListUnmanaged([]const u8) = .empty,

    pub fn deinit(
        self: *SortVarPool,
        allocator: std.mem.Allocator,
    ) void {
        self.tokens.deinit(allocator);
    }
};

pub const SortVarRegistry = struct {
    /// Every token of a proof line is looked up here and most are not found,
    /// which in a `StringHashMap` as full as it may get (80%) takes a dozen
    /// steps.
    const TokenMap = std.HashMap([]const u8, SortVarDecl, std.hash_map.StringContext, 50);

    allocator: std.mem.Allocator,
    tokens: TokenMap,
    pools: std.StringHashMap(SortVarPool),
    declared: u32 = 0,

    pub fn init(allocator: std.mem.Allocator) SortVarRegistry {
        return .{
            .allocator = allocator,
            .tokens = TokenMap.init(allocator),
            .pools = std.StringHashMap(SortVarPool).init(allocator),
        };
    }

    pub fn deinit(self: *SortVarRegistry) void {
        var pool_iter = self.pools.valueIterator();
        while (pool_iter.next()) |pool| {
            pool.deinit(self.allocator);
        }
        self.pools.deinit();
        self.tokens.deinit();
    }

    pub fn count(self: *const SortVarRegistry) usize {
        return self.tokens.count();
    }

    pub fn getTokenDecl(
        self: *const SortVarRegistry,
        token: []const u8,
    ) ?SortVarDecl {
        return self.tokens.get(token);
    }

    pub fn getPool(
        self: *const SortVarRegistry,
        sort_name: []const u8,
    ) ?SortVarPool {
        return self.pools.get(sort_name);
    }

    fn remove(self: *SortVarRegistry, token: []const u8) void {
        const decl = (self.tokens.fetchRemove(token) orelse return).value;
        const pool = self.pools.getPtr(decl.sort_name) orelse return;
        for (pool.tokens.items, 0..) |pooled, index| {
            if (!std.mem.eql(u8, pooled, token)) continue;
            _ = pool.tokens.orderedRemove(index);
            return;
        }
    }

    fn append(
        self: *SortVarRegistry,
        token: []const u8,
        sort_name: []const u8,
        sort_id: u8,
    ) !void {
        try self.tokens.put(token, .{ .sort_name = sort_name, .sort_id = sort_id, .rank = self.declared });
        self.declared += 1;
        const gop = try self.pools.getOrPut(sort_name);
        if (!gop.found_existing) {
            gop.value_ptr.* = .{ .sort_name = sort_name, .sort_id = sort_id };
        }
        try gop.value_ptr.tokens.append(self.allocator, token);
    }
};

/// Read the `@vars` annotations of a sort. `at` follows the annotation
/// being read, so an error can be reported there.
pub fn processSortVarAnnotations(
    parser: *const MM0Parser,
    sort_name: []const u8,
    sort_modifiers: Sort,
    annotations: []const []const u8,
    sort_vars: *SortVarRegistry,
    at: *usize,
) !void {
    const vars_tag = "@vars";

    for (annotations, 0..) |ann, idx| {
        if (!annotationMatchesTag(ann, vars_tag)) continue;
        at.* = idx;

        if (sort_modifiers.strict) return error.VarsStrictSort;
        if (sort_modifiers.free) return error.VarsFreeSort;

        const sort_id = parser.core.sort_names.get(sort_name) orelse {
            return error.UnknownSort;
        };

        const tail = std.mem.trim(u8, ann[vars_tag.len..], " \t\r\n");
        if (tail.len == 0) return error.InvalidVarsAnnotation;

        var iter = std.mem.tokenizeAny(u8, tail, " \t\r\n");
        while (iter.next()) |token| {
            try validateTokenHasNoSyntaxCollision(parser, token);
            if (sort_vars.getTokenDecl(token) != null) {
                return error.DuplicateVarsToken;
            }
            try sort_vars.append(token, sort_name, sort_id);
        }
    }
}

pub fn validateSortVarCollisions(
    parser: *const MM0Parser,
    sort_vars: *const SortVarRegistry,
) !void {
    var iter = sort_vars.tokens.iterator();
    while (iter.next()) |entry| {
        try validateTokenHasNoSyntaxCollision(parser, entry.key_ptr.*);
    }
}

/// Forget every `@vars` token that `validateSortVarCollisions` would reject,
/// once the analysis has reported the collision: the term or notation keeps
/// the token, and later statements are checked without the variable.
pub fn dropSortVarCollisions(
    parser: *const MM0Parser,
    sort_vars: *SortVarRegistry,
) void {
    while (firstSortVarCollision(parser, sort_vars)) |token| {
        sort_vars.remove(token);
    }
}

fn firstSortVarCollision(
    parser: *const MM0Parser,
    sort_vars: *const SortVarRegistry,
) ?[]const u8 {
    var iter = sort_vars.tokens.keyIterator();
    while (iter.next()) |token| {
        validateTokenHasNoSyntaxCollision(parser, token.*) catch return token.*;
    }
    return null;
}

/// Cut `math` for `reader`, and give `theorem` a variable for each `@vars`
/// token of it that it does not name yet, so that it can be parsed. Only a
/// word the reader has no meaning for can need one, and most of those are no
/// `@vars` token. (A theorem's own variable is never a hole token: the parser
/// refuses such a binder.)
pub fn readMath(
    parser: *const MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    sort_vars: *const SortVarRegistry,
    reader: *MathReader,
    math: []const u8,
) !void {
    try parser.cutMath(reader, math);
    if (sort_vars.count() == 0) return;
    for (reader.tokens.items) |token| {
        if (reader.isOpen(token)) continue;
        const word = reader.words.items[token.id orelse continue];
        if (word.meaning != null) continue;
        const decl = sort_vars.getTokenDecl(word.text) orelse continue;
        if (theorem_vars.contains(word.text)) continue;
        if (hasSyntaxCollision(parser, word.text)) continue;
        if (parser.isRegisteredHoleToken(word.text)) {
            return error.HoleTokenNameCollision;
        }
        try theorem.ensureNamedDummyParserVar(
            parser.core.allocator,
            theorem_vars,
            word.text,
            decl.sort_name,
            decl.sort_id,
            decl.rank,
        );
    }
}

fn validateTokenHasNoSyntaxCollision(
    parser: *const MM0Parser,
    token: []const u8,
) !void {
    if (parser.isRegisteredHoleToken(token)) {
        return error.HoleTokenNameCollision;
    }
    if (hasSyntaxCollision(parser, token)) return error.VarsTokenCollision;
}

fn hasSyntaxCollision(parser: *const MM0Parser, token: []const u8) bool {
    return parser.core.term_names.contains(token) or
        parser.core.formula_markers.contains(token) or
        parser.core.prefix_notations.contains(token) or
        parser.core.infix_notations.contains(token);
}
