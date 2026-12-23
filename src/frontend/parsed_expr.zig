//! The tree the compiler's MM0 parser (`parse.zig`) builds: the trusted
//! parser's (`src/trusted/expressions.zig`) with holes.

pub const Expr = union(enum) {
    variable: Variable,
    term: TermApp,
    hole: Hole,

    pub fn sort(self: *const Expr) u7 {
        return switch (self.*) {
            .variable => |v| v.sort,
            .term => |t| t.sort,
            .hole => |h| h.sort,
        };
    }

    pub fn deps(self: *const Expr) u55 {
        return switch (self.*) {
            .variable => |v| v.deps,
            .term => |t| t.deps,
            .hole => 0,
        };
    }

    pub fn bound(self: *const Expr) bool {
        return switch (self.*) {
            .variable => |v| v.bound,
            .term => false,
            .hole => false,
        };
    }
};

pub const Variable = struct {
    /// index into sort table
    sort: u7,
    /// is it bound
    bound: bool,
    // if bound: 1 << own_index, if regular, a bitmask for the declared dependencies
    deps: u55,
};

pub const TermApp = struct {
    /// index into sort table
    sort: u7,
    /// we cache the deps of the children here
    deps: u55,
    id: u32,
    /// pointers into the arena
    args: []const *const Expr,
};

pub const SourceSpan = struct {
    start: usize,
    end: usize,
};

pub const Hole = struct {
    /// index into sort table
    sort: u7,
    /// The named unknown's token (`?a`), shared by every occurrence in one
    /// proof; null for an anonymous hole.
    name: ?[]const u8 = null,
    /// source token, for diagnostics and debugging
    token: []const u8,
    /// token span inside the parsed math string, when available
    token_span: ?SourceSpan = null,
};
