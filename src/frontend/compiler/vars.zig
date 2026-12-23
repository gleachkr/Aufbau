const std = @import("std");
const TheoremContext = @import("../expr.zig").TheoremContext;
const ExprId = @import("../expr.zig").ExprId;
const Expr = @import("../../trusted/expressions.zig").Expr;
const MM0Parser = @import("../parse_recovery.zig").MM0Parser;
const Sort = @import("../../trusted/sorts.zig").Sort;
const Idents = @import("../idents.zig");

const annotationMatchesTag = Idents.annotationMatchesTag;
const isAsciiWhitespace = Idents.isAsciiWhitespace;

const NameExprMap = std.StringHashMap(*const Expr);

pub const SortVarDecl = struct {
    sort_name: []const u8,
    sort_id: u8,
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
        decl: SortVarDecl,
    ) !void {
        try self.tokens.put(token, decl);
        const gop = try self.pools.getOrPut(decl.sort_name);
        if (!gop.found_existing) {
            gop.value_ptr.* = .{
                .sort_name = decl.sort_name,
                .sort_id = decl.sort_id,
            };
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
            try sort_vars.append(token, .{
                .sort_name = sort_name,
                .sort_id = sort_id,
            });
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

/// Give `theorem` a variable for each `@vars` token of `math` it does not
/// name yet. Most tokens are no `@vars` token, and one that is needs the
/// checks only the first time the theorem meets it. (A theorem's own
/// variable is never a hole token: the parser refuses such a binder.)
pub fn ensureMathTextVars(
    parser: *const MM0Parser,
    theorem: *TheoremContext,
    theorem_vars: *NameExprMap,
    sort_vars: *const SortVarRegistry,
    math: []const u8,
) !void {
    if (sort_vars.count() == 0) return;
    var pos: usize = 0;
    while (nextMathToken(
        math,
        &pos,
        &parser.core.left_delims,
        &parser.core.right_delims,
    )) |token| {
        const decl = sort_vars.getTokenDecl(token) orelse continue;
        if (theorem_vars.contains(token)) continue;
        if (hasSyntaxCollision(parser, token)) continue;
        if (parser.isRegisteredHoleToken(token)) {
            return error.HoleTokenNameCollision;
        }
        try theorem.ensureNamedDummyParserVar(
            parser.core.allocator,
            theorem_vars,
            token,
            decl.sort_name,
            decl.sort_id,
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

fn nextMathToken(
    src: []const u8,
    pos: *usize,
    left_delims: *const [256]bool,
    right_delims: *const [256]bool,
) ?[]const u8 {
    while (pos.* < src.len) {
        const ch = src[pos.*];
        if (isAsciiWhitespace(ch)) {
            pos.* += 1;
        } else break;
    }
    if (pos.* >= src.len) return null;

    const start = pos.*;
    while (pos.* < src.len) {
        const ch = src[pos.*];
        pos.* += 1;
        if (left_delims[ch]) break;
        if (pos.* >= src.len) break;

        const next_ch = src[pos.*];
        if (isAsciiWhitespace(next_ch) or right_delims[next_ch]) break;
    }

    return src[start..pos.*];
}
