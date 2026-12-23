//! Fuzz target: `.mm0` text and math text read the same whoever reads it.
//!
//! The input is a proof case with token edits (see mutate.zig). The
//! compiler's MM0 parser and the trusted one step through the `.mm0`
//! together (`mm0.ParserPair`) until the end or the first error: they must
//! give the same statements, down to which variable stands where, and fail
//! on the same statement with the same error. Then the compiler's parser
//! reads the math of the proof twice, with one reader for all of it, as for
//! a proof block, and with a reader for each text
//! (`mm0.checkSharedReader`), which must come to the same.
const std = @import("std");
const mm0 = @import("mm0");
const harness = @import("harness.zig");
const mutate = @import("mutate.zig").mutate;

const Expr = mm0.Frontend.ParsedExpr;

fn parsers(seeds: []const harness.Seed, input: harness.Input) !void {
    const gpa = input.gpa;
    const seed = seeds[input.smith.index(seeds.len)];
    const mm0_src = try mutate(gpa, input.smith, seed.mm0, seed.auf);
    defer gpa.free(mm0_src);
    const auf_src = try mutate(gpa, input.smith, seed.auf, seed.mm0);
    defer gpa.free(auf_src);
    input.dump("case.mm0", mm0_src);
    input.dump("case.auf", auf_src);

    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const allocator = arena.allocator();

    var pair = mm0.ParserPair.init(mm0_src, allocator);
    // What proofs may name: every statement's variables, whichever proof
    // the text is in, and the tokens of `@vars` and `@hole`.
    var vars = std.StringHashMap(*const Expr).init(allocator);
    var holes: std.ArrayListUnmanaged([2][]const u8) = .empty;
    while (pair.next()) |stmt| {
        if (stmt == null) break;
        switch (pair.last.?) {
            .sort => |sort| for (pair.compiler.last_annotations) |annotation| {
                var words = std.mem.tokenizeAny(u8, annotation, " \t");
                const tag = words.next() orelse continue;
                if (std.mem.eql(u8, tag, "@hole")) {
                    try holes.append(allocator, .{ sort.name, words.next() orelse continue });
                } else if (std.mem.eql(u8, tag, "@vars")) while (words.next()) |word| {
                    const expr = try allocator.create(Expr);
                    expr.* = .{ .variable = .{
                        .sort = @intCast(pair.compiler.core.sort_names.get(sort.name).?),
                        .bound = true,
                        .deps = 1,
                    } };
                    try vars.put(word, expr);
                };
            },
            .term => {},
            .assertion => |assertion| for (assertion.arg_names, assertion.arg_exprs) |name, expr| {
                if (name) |text| try vars.put(text, expr);
            },
        }
    } else |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.ParsersDisagree => @panic("parser agreement failed"),
        else => {},
    }

    for (holes.items) |hole| pair.compiler.registerHoleTokenForSort(hole[0], hole[1]) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
    };
    var texts: std.ArrayListUnmanaged([]const u8) = .empty;
    var pieces = std.mem.splitScalar(u8, auf_src, '$');
    while (pieces.next()) |_| try texts.append(allocator, pieces.next() orelse break);
    mm0.checkSharedReader(&pair.compiler, allocator, &vars, texts.items) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => @panic("shared reader check failed"),
    };
}

test "fuzz the parsers" {
    try harness.run("parsers", .{}, try harness.seeds(), parsers);
}
