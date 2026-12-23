//! Test support: the trusted MM0 parser and the compiler's, stepped through
//! one `.mm0` text together.
//!
//! The compiler proves the statements its own parser reads, and the verifier
//! checks the proof against the statements the trusted parser reads. A
//! difference between them is no soundness hole, since the verifier then
//! rejects the proof, but it is always a bug. The trusted parser's unit
//! tests and the `parsers` fuzz target (`tests/fuzz/parsers.zig`) read their
//! input through this pair.
//!
//! What the compiler's parser reads quicker when one `MathReader` reads all
//! texts of a proof has no counterpart in the trusted one. There the check
//! is against the same parser with a new reader for each text
//! (`checkSharedReader`).
const std = @import("std");
const Kernel = @import("../trusted/parse.zig");
const KernelExpr = @import("../trusted/expressions.zig").Expr;
const Compiler = @import("./parse_recovery.zig");
const CompilerExpr = @import("./parsed_expr.zig").Expr;
const SurfaceExpr = @import("./surface_expr.zig");

pub const ParserPair = struct {
    allocator: std.mem.Allocator,
    kernel: Kernel.MM0Parser,
    compiler: Compiler.MM0Parser,
    /// The compiler's reading of the statement `next` gave last.
    last: ?Compiler.MM0Stmt = null,

    /// `allocator` is an arena: neither parser frees what it reads.
    pub fn init(src: []const u8, allocator: std.mem.Allocator) ParserPair {
        return .{
            .allocator = allocator,
            .kernel = Kernel.MM0Parser.init(src, allocator),
            .compiler = Compiler.MM0Parser.init(src, allocator),
        };
    }

    /// The trusted parser's next statement or error, once the compiler's
    /// parser has given the same one; `error.ParsersDisagree` otherwise.
    /// Past an error, the pair is of no more use: only the compiler's parser
    /// can go on from there.
    pub fn next(
        self: *ParserPair,
    ) (Kernel.ParseError || error{ParsersDisagree})!?Kernel.MM0Stmt {
        const kernel = self.kernel.next();
        const compiler = self.compiler.next();
        if (kernel) |stmt| {
            const other = compiler catch |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
                return disagree("only the compiler's parser fails, with {t}", .{err});
            };
            try self.compareNext(stmt, other);
            self.last = other;
            return stmt;
        } else |err| {
            if (err == error.OutOfMemory) return err;
            if (compiler) |_| {
                return disagree("only the trusted parser fails, with {t}", .{err});
            } else |other| {
                if (other == error.OutOfMemory) return error.OutOfMemory;
                if (@as(anyerror, other) != @as(anyerror, err)) {
                    return disagree("the trusted parser fails with {t}, the compiler's with {t}", .{ err, other });
                }
            }
            return err;
        }
    }

    fn compareNext(self: *ParserPair, kernel: ?Kernel.MM0Stmt, compiler: ?Compiler.MM0Stmt) !void {
        const k = kernel orelse {
            if (compiler != null) return disagree("only the trusted parser is at the end", .{});
            return;
        };
        const c = compiler orelse return disagree("only the compiler's parser is at the end", .{});
        if (!std.mem.eql(u8, @tagName(k), @tagName(c))) return disagree("different kinds of statement", .{});

        var same: Correspondence = .{ .allocator = self.allocator };
        switch (k) {
            .sort => |sort| {
                try expect(std.mem.eql(u8, sort.name, c.sort.name), "sort name");
                try expect(std.meta.eql(sort.modifiers, c.sort.modifiers), "sort modifiers");
            },
            .term => |term| {
                const other = c.term;
                try expect(std.mem.eql(u8, term.name, other.name), "term name");
                try expect(term.is_def == other.is_def, "term or def");
                try same.args(term.args, term.arg_exprs, other.args, other.arg_exprs);
                try expect(std.mem.eql(u8, term.ret_sort_name, other.ret_sort_name), "result sort");
                try expect(term.ret_deps == other.ret_deps, "result dependencies");
                try expect((term.body == null) == (other.body == null), "definition body");
                if (term.body) |body| try same.expr(body, other.body.?);
            },
            .assertion => |assertion| {
                const other = c.assertion;
                try expect(std.mem.eql(u8, assertion.name, other.name), "assertion name");
                try expect(assertion.kind == other.kind, "axiom or theorem");
                try same.args(assertion.args, assertion.arg_exprs, other.args, other.arg_exprs);
                try expect(assertion.hyps.len == other.hyps.len, "number of hypotheses");
                for (assertion.hyps, other.hyps) |hyp, other_hyp| try same.expr(hyp, other_hyp);
                try same.expr(assertion.concl, other.concl);
            },
        }
    }
};

/// The variables of one statement, matched up between its two readings.
/// Variables are told apart by address, so each must go with exactly one.
const Correspondence = struct {
    allocator: std.mem.Allocator,
    to_compiler: std.AutoHashMapUnmanaged(*const KernelExpr, *const CompilerExpr) = .empty,
    to_kernel: std.AutoHashMapUnmanaged(*const CompilerExpr, *const KernelExpr) = .empty,

    fn args(
        self: *Correspondence,
        kernel: []const Kernel.ArgInfo,
        kernel_exprs: []const *const KernelExpr,
        compiler: []const Kernel.ArgInfo,
        compiler_exprs: []const *const CompilerExpr,
    ) !void {
        try expect(kernel.len == compiler.len, "number of arguments");
        try expect(kernel_exprs.len == kernel.len and compiler_exprs.len == kernel.len, "argument variables");
        for (kernel, compiler) |k, c| {
            try expect(std.mem.eql(u8, k.sort_name, c.sort_name), "argument sort");
            try expect(k.bound == c.bound, "argument boundness");
            try expect(k.deps == c.deps, "argument dependencies");
        }
        for (kernel_exprs, compiler_exprs) |k, c| try self.expr(k, c);
    }

    fn expr(self: *Correspondence, kernel: *const KernelExpr, compiler: *const CompilerExpr) !void {
        switch (kernel.*) {
            .variable => |k| {
                try expect(compiler.* == .variable, "expression");
                const c = compiler.variable;
                try expect(k.sort == c.sort and k.bound == c.bound and k.deps == c.deps, "variable");
                const there = try self.to_compiler.getOrPutValue(self.allocator, kernel, compiler);
                const back = try self.to_kernel.getOrPutValue(self.allocator, compiler, kernel);
                try expect(there.value_ptr.* == compiler and back.value_ptr.* == kernel, "variable identity");
            },
            .term => |k| {
                try expect(compiler.* == .term, "expression");
                const c = compiler.term;
                try expect(k.id == c.id, "term");
                try expect(k.sort == c.sort and k.deps == c.deps, "term sort or dependencies");
                try expect(k.args.len == c.args.len, "number of term arguments");
                for (k.args, c.args) |k_arg, c_arg| try self.expr(k_arg, c_arg);
            },
        }
    }
};

/// Fails with `error.ParsersDisagree` unless each of `texts` reads the same
/// with one reader for them all as with a reader of its own: the same
/// expression, or the same error at the same place.
pub fn checkSharedReader(
    parser: *Compiler.MM0Parser,
    allocator: std.mem.Allocator,
    vars: *const std.StringHashMap(*const CompilerExpr),
    texts: []const []const u8,
) !void {
    var shared = Compiler.MathReader.init(allocator);
    defer shared.deinit();
    for (texts) |text| {
        const alone = parser.parseHoleyFormulaText(text, vars);
        const alone_at = parser.mathError();
        try parser.cutMath(&shared, text);
        const together = parser.parseHoleyFormula(&shared, vars);
        if (alone) |expected| {
            const actual = together catch |err| {
                if (err == error.OutOfMemory) return err;
                return disagree("a text fails with {t} only after others: {s}", .{ err, text });
            };
            if (!sameExpr(expected, actual)) return disagree("a text reads differently after others: {s}", .{text});
            if (shared.holey != SurfaceExpr.containsHole(actual)) return disagree("holes miscounted: {s}", .{text});
        } else |expected| {
            if (expected == error.OutOfMemory) return error.OutOfMemory;
            _ = together catch |err| {
                if (err == error.OutOfMemory) return err;
                if (err == expected and std.meta.eql(parser.mathError(), alone_at)) continue;
                return disagree("a text fails with {t}, and after others with {t}: {s}", .{ expected, err, text });
            };
            return disagree("a text fails with {t}, but not after others: {s}", .{ expected, text });
        }
    }
}

/// Whether two parses of one text with the same variables are the same.
fn sameExpr(a: *const CompilerExpr, b: *const CompilerExpr) bool {
    return switch (a.*) {
        .variable => a == b,
        .hole => |hole| b.* == .hole and std.meta.eql(hole, b.hole),
        .term => |term| b.* == .term and term.id == b.term.id and term.sort == b.term.sort and
            term.deps == b.term.deps and term.args.len == b.term.args.len and
            for (term.args, b.term.args) |x, y| {
                if (!sameExpr(x, y)) break false;
            } else true,
    };
}

fn expect(same: bool, comptime what: []const u8) error{ParsersDisagree}!void {
    if (!same) return disagree("they differ in: " ++ what, .{});
}

fn disagree(comptime format: []const u8, args: anytype) error{ParsersDisagree} {
    std.debug.print("the trusted parser and the compiler's disagree: " ++ format ++ "\n", args);
    return error.ParsersDisagree;
}
