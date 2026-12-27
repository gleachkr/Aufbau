const std = @import("std");
const mm0 = @import("../lib.zig");

// Malformed MMB files, one row per verdict. Each row patches bytes of the
// upstream tutorial (third_party/mm0/examples/tutorial/03-mm1-intro.mmb,
// checked in as tests/mmb_mutants/tutorial.mmb) or names a hand-mutated copy,
// optionally rewrites the .mm0 spec, and names the error this verifier must
// report. mm0-c is the oracle: `mm0c` is the message it gives for the same
// pair, and when `mm0-c` is on PATH (as in CI) every row is run through it
// too.
//
// Offsets in the tutorial: header fields at 4 (version), 5 (num_sorts),
// 8 (num_terms), 12 (num_thms) and 24 (p_proof); the sort table at 40;
// term 0 (`imp`) has its binders at 0x50; term 2 (`and`, a local def) has
// its binders at 0x78 and return slot at 0x88; theorem 6 (`a1i`, a local
// theorem) has its binders at 0x1f0. Statements: `wff` 0x340, `imp` 0x342,
// `ax_1` 0x346, `id` 0x37f, `and` 0x3b6, `or_right` 0x3ca, `or_left` 0x524
// (its proof ends `Conv Cong Refl Ref 5 Unfold Refl` at 0x53a), and the
// stream ends at 0x542.
//
// The tutorial has no def with a dummy, so dummy_def.mmb (compiled by abc
// from dummy_def.mm0) supplies one: `any_top`'s unify stream is
// `UTerm all, UDummy nat, UTerm top` at 0x70, its sort id at 0x72.
//
// small.mmb is written by hand: a sort and one theorem, its tables after its
// proofs and without an index. The theorem's proof proves `a = a` on the way
// and keeps it as heap entry 2, then has three `Save`s at 0x3f that serve
// only to be patched. The theorem's unify stream comes last, its `END` 5
// bytes from the end of the file.

const Patch = struct {
    at: usize,
    bytes: []const u8,
};

const SpecEdit = struct {
    find: []const u8,
    replace: []const u8,
};

const Mutant = struct {
    name: []const u8,
    base: []const u8 = "tutorial.mmb",
    /// The .mm0 spec `base` was built from.
    spec: []const u8 = "tutorial.mm0",
    patches: []const Patch = &.{},
    /// Keep only this many bytes of the file.
    truncate: ?usize = null,
    spec_edits: []const SpecEdit = &.{},
    spec_suffix: []const u8 = "",
    expected: anyerror,
    /// The line mm0-c prints for the same pair.
    mm0c: []const u8,
};

fn arg(sort: u7, bound: bool, deps: u55) [8]u8 {
    const value = mm0.Arg{
        .deps = deps,
        .reserved = 0,
        .sort = sort,
        .bound = bound,
    };
    return @bitCast(value);
}

fn le32(value: u32) [4]u8 {
    var bytes: [4]u8 = undefined;
    std.mem.writeInt(u32, &bytes, value, .little);
    return bytes;
}

const strict_wff: SpecEdit = .{
    .find = "provable sort wff;",
    .replace = "strict provable sort wff;",
};

const mutants = [_]Mutant{
    // Header and tables.
    .{
        .name = "header shorter than the fixed fields",
        .truncate = 20,
        .expected = error.ShortMmb,
        .mm0c = "header not long enough",
    },
    .{
        .name = "wrong magic",
        .patches = &.{.{ .at = 0, .bytes = &.{0} }},
        .expected = error.BadMagic,
        .mm0c = "Not a MM0B file",
    },
    .{
        .name = "wrong version",
        .patches = &.{.{ .at = 4, .bytes = &.{2} }},
        .expected = error.BadVersion,
        .mm0c = "Wrong version",
    },
    .{
        .name = "129 sorts",
        .patches = &.{.{ .at = 5, .bytes = &.{129} }},
        .expected = error.TooManySorts,
        .mm0c = "Too many sorts",
    },
    .{
        // 255 sorts once overflowed the u8 header-end sum.
        .name = "255 sorts",
        .patches = &.{.{ .at = 5, .bytes = &.{255} }},
        .expected = error.TooManySorts,
        .mm0c = "Too many sorts",
    },
    .{
        .name = "term table past the end of the file",
        .patches = &.{.{ .at = 8, .bytes = &le32(0x10000) }},
        .expected = error.ShortTermTable,
        .mm0c = "Term table out of range",
    },
    .{
        .name = "theorem table past the end of the file",
        .patches = &.{.{ .at = 12, .bytes = &le32(0x10000) }},
        .expected = error.ShortTheoremTable,
        .mm0c = "Theorem table out of range",
    },
    .{
        .name = "proof stream past the end of the file",
        .patches = &.{.{ .at = 24, .bytes = &le32(0x100000) }},
        .expected = error.SuspectHeader,
        .mm0c = "Proof section out of range",
    },

    // Statements.
    .{
        .name = "sort statement with a body",
        .patches = &.{.{ .at = 0x341, .bytes = &.{3} }},
        .expected = error.NonEmptySortStatement,
        .mm0c = "Next statement incorrect",
    },
    .{
        .name = "stream ends before the last theorem",
        .patches = &.{.{ .at = 0x524, .bytes = &.{0} }},
        .expected = error.TheoremCountMismatch,
        .mm0c = "not all theorems proved",
    },
    .{
        .name = "stream has more theorems than the table",
        .patches = &.{.{ .at = 12, .bytes = &le32(14) }},
        .expected = error.TheoremCountMismatch,
        .mm0c = "Step theorem overflow",
    },
    .{
        .name = "unknown statement command",
        .patches = &.{.{ .at = 0x524, .bytes = &.{0x4f} }},
        .expected = error.UnknownStatement,
        .mm0c = "bad statement command",
    },
    .{
        .name = "stream end with a data field",
        .patches = &.{.{ .at = 0x542, .bytes = &.{0x40} }},
        .expected = error.UnknownStatement,
        .mm0c = "bad statement command",
    },
    .{
        .name = "term in a pure sort",
        .patches = &.{.{ .at = 40, .bytes = &.{0x05} }},
        .spec_edits = &.{.{
            .find = "provable sort wff;",
            .replace = "pure provable sort wff;",
        }},
        .expected = error.PureSort,
        .mm0c = "term in pure sort",
    },
    .{
        // The binary's axiom `ax_1` would "prove" a spec theorem unchecked.
        .name = "binary axiom where the spec has a theorem",
        .spec_edits = &.{.{ .find = "axiom ax_1", .replace = "theorem ax_1" }},
        .expected = error.AssertionKindMismatch,
        .mm0c = "expecting a theorem",
    },
    .{
        .name = "binary theorem where the spec has an axiom",
        .spec_edits = &.{.{ .find = "theorem id", .replace = "axiom id" }},
        .expected = error.AssertionKindMismatch,
        .mm0c = "expecting an axiom",
    },
    .{
        // The spec declares more than the stream proves: the extra axiom
        // would otherwise be accepted unproved.
        .name = "spec statement after the last proof",
        .spec_suffix = "axiom bogus (a: wff): $ a $;\n",
        .expected = error.MM0StatementNotProved,
        .mm0c = "expecting an axiom",
    },
    .{
        .name = "junk after the last spec statement",
        .spec_suffix = "garbage !!! @@@\n",
        .expected = error.UnexpectedKeyword,
        .mm0c = "invalid command keyword",
    },
    // `local` and `pub` are MM1 modifiers, not MM0 keywords; `input` and
    // `output` are MM0 commands neither verifier supports. Skipping any of
    // them would accept a spec mm0-c rejects.
    .{
        .name = "spec statement led by local",
        .spec_suffix = "local axiom bogus (a: wff): $ a $;\n",
        .expected = error.UnexpectedKeyword,
        .mm0c = "invalid command keyword",
    },
    .{
        .name = "spec statement led by pub",
        .spec_suffix = "pub theorem bogus (a: wff): $ a $;\n",
        .expected = error.UnexpectedKeyword,
        .mm0c = "invalid command keyword",
    },
    .{
        .name = "input command",
        .spec_suffix = "input string: $ $;\n",
        .expected = error.UnexpectedKeyword,
        .mm0c = "invalid command keyword",
    },
    .{
        .name = "output command",
        .spec_suffix = "output string: $ $;\n",
        .expected = error.UnexpectedKeyword,
        .mm0c = "invalid command keyword",
    },

    // Binders (mm0-c's `load_args`). Local statements have no spec to
    // cross-check against, so only these checks stand between a bad binder
    // table and the proof.
    .{
        .name = "bound binder whose deps are not its own bit",
        .patches = &.{.{ .at = 0x78, .bytes = &arg(0, true, 0) }},
        .expected = error.BadBinderDeps,
        .mm0c = "bad binder deps",
    },
    .{
        .name = "regular binder depending on an undeclared bound variable",
        .patches = &.{.{ .at = 0x78, .bytes = &arg(0, false, 1) }},
        .expected = error.BadBinderDeps,
        .mm0c = "bad binder deps",
    },
    .{
        .name = "theorem binder depending on an undeclared bound variable",
        .patches = &.{.{ .at = 0x1f0, .bytes = &arg(0, false, 1) }},
        .expected = error.BadBinderDeps,
        .mm0c = "bad binder deps",
    },
    .{
        .name = "bound return slot",
        .patches = &.{.{ .at = 0x88, .bytes = &arg(0, true, 1) }},
        .expected = error.BadReturnType,
        .mm0c = "bad return type",
    },
    .{
        .name = "return slot depending on an undeclared bound variable",
        .patches = &.{.{ .at = 0x88, .bytes = &arg(0, false, 1) }},
        .expected = error.BadBinderDeps,
        .mm0c = "bad binder deps",
    },
    .{
        .name = "local def with a bound binder in a strict sort",
        .patches = &.{
            .{ .at = 40, .bytes = &.{0x06} },
            .{ .at = 0x78, .bytes = &arg(0, true, 1) },
        },
        .spec_edits = &.{strict_wff},
        .expected = error.StrictSort,
        .mm0c = "bound variable in strict sort",
    },
    .{
        // A plain term has no proof, but its binders are still checked.
        .name = "term with a bound binder in a strict sort",
        .patches = &.{
            .{ .at = 40, .bytes = &.{0x06} },
            .{ .at = 0x50, .bytes = &arg(0, true, 1) },
        },
        // The spec keeps `imp` regular: a strict bound binder there is
        // already a parse error, so only the stream's binder is bad. mm0-c
        // checks binders before the spec; this verifier compares the spec
        // first.
        .spec_edits = &.{strict_wff},
        .expected = error.ArgBoundMismatch,
        .mm0c = "bound variable in strict sort",
    },

    // Proof streams.
    .{
        .name = "axiom leaves two expressions on the stack",
        .patches = &.{.{ .at = 0x34d, .bytes = &.{0x12} }},
        .expected = error.StackNotEmpty,
        .mm0c = "stack has != one element",
    },
    .{
        .name = "theorem ends on an expression",
        .patches = &.{.{ .at = 0x3b3, .bytes = &.{0x52} }},
        .expected = error.ExpectedProof,
        .mm0c = "stack has != one element",
    },
    .{
        .name = "def cites a theorem",
        .patches = &.{.{ .at = 0x3bb, .bytes = &.{0x54} }},
        .expected = error.ThmNotAllowed,
        .mm0c = "invalid opcode in def",
    },
    .{
        .name = "def uses Hyp",
        .patches = &.{.{ .at = 0x3bd, .bytes = &.{0x16} }},
        .expected = error.HypNotAllowed,
        .mm0c = "invalid opcode in def",
    },
    .{
        .name = "def uses Sorry",
        .patches = &.{.{ .at = 0x3bd, .bytes = &.{0x20} }},
        .expected = error.SorryNotAllowed,
        .mm0c = "invalid opcode in def",
    },
    .{
        .name = "def cites itself",
        .patches = &.{.{ .at = 0x3bc, .bytes = &.{2} }},
        .expected = error.ForwardTermRef,
        .mm0c = "term out of range",
    },
    .{
        .name = "a proof of the wrong conclusion",
        .base = "wrong_conclusion.mmb",
        .expected = error.ExpectedTermApp,
        .mm0c = "store type error",
    },
    .{
        // a1i's body ends with `Thm 6`, a1i's own index. A statement
        // becomes available only after it verifies.
        .name = "theorem cites itself",
        .base = "circular_proof.mmb",
        .expected = error.ForwardTheoremRef,
        .mm0c = "theorem out of range",
    },
    .{
        .name = "dummy of an undeclared sort",
        .patches = &.{.{ .at = 0x3cc, .bytes = &.{0x53} }},
        .expected = error.InvalidSort,
        .mm0c = "bad dummy sort",
    },
    .{
        // A sort id past `u7` in a def's unify stream (the cross-checker
        // replays it before the verifier's own bounds check).
        .name = "UDummy of an out-of-range sort",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .patches = &.{.{ .at = 0x72, .bytes = &.{0xff} }},
        .expected = error.SortMismatch,
        .mm0c = "unify failure at dummy",
    },
    .{
        .name = "Ref past the heap",
        .patches = &.{.{ .at = 0x53e, .bytes = &.{6} }},
        .expected = error.HeapOutOfBounds,
        .mm0c = "bad ref step",
    },

    // Reading ahead: 5 bytes from an `END` to the end of the file.
    .{
        .name = "file ends 4 bytes from the end of the statements",
        .truncate = 0x546,
        .expected = error.TruncatedCommand,
        .mm0c = "proof command out of range",
    },
    .{
        .name = "file ends 4 bytes from the end of a unify stream",
        .base = "small.mmb",
        .spec = "small.mm0",
        .truncate = 97,
        .expected = error.TruncatedCommand,
        .mm0c = "command out of range",
    },

    // Conversion proofs, the first in small.mmb, the others in or_left.
    .{
        // `Ref 2; ConvSave`: nothing is to be converted there.
        .name = "Ref of a conversion without an obligation",
        .base = "small.mmb",
        .spec = "small.mm0",
        .patches = &.{.{ .at = 0x3f, .bytes = &.{ 0x52, 2, 0x1e } }},
        .expected = error.ExpectedConvObligation,
        .mm0c = "bad stack slot",
    },
    .{
        .name = "Refl on an obligation whose sides differ",
        .patches = &.{.{ .at = 0x53b, .bytes = &.{0x18} }},
        .expected = error.ReflMismatch,
        .mm0c = "Refl unify failure",
    },
    .{
        .name = "Symm where Refl closes the obligation",
        .patches = &.{.{ .at = 0x53c, .bytes = &.{0x19} }},
        .expected = error.ExpectedTermApp,
        .mm0c = "store type error",
    },
    .{
        .name = "ConvSave where Refl closes the obligation",
        .patches = &.{.{ .at = 0x53c, .bytes = &.{0x1e} }},
        .expected = error.ExpectedConv,
        .mm0c = "bad stack slot",
    },
    .{
        .name = "ConvCut in place of Conv",
        .patches = &.{.{ .at = 0x53a, .bytes = &.{0x1c} }},
        .expected = error.ExpectedConvObligation,
        .mm0c = "bad stack slot",
    },
    .{
        .name = "Unfold against another term's expansion",
        .patches = &.{.{ .at = 0x53e, .bytes = &.{4} }},
        .expected = error.TermMismatch,
        .mm0c = "unify failure at term",
    },
    .{
        .name = "Refl in place of Unfold",
        .patches = &.{.{ .at = 0x53f, .bytes = &.{0x18} }},
        .expected = error.ExpectedConvObligation,
        .mm0c = "bad stack slot",
    },
    // Spec whitespace: only ' ' and '\n' outside a comment.
    .{
        .name = "tab between tokens",
        .spec_edits = &.{.{ .find = "axiom ax_1", .replace = "axiom\tax_1" }},
        .expected = error.IllegalWhitespace,
        .mm0c = "expecting identifier",
    },
    .{
        .name = "tab in a math string",
        .spec_edits = &.{.{ .find = "$ a -> b -> a $", .replace = "$\ta -> b -> a $" }},
        .expected = error.IllegalWhitespace,
        .mm0c = "unrecognized token",
    },
    .{
        .name = "CRLF line ending",
        .spec_edits = &.{.{ .find = "$ ) $;\n", .replace = "$ ) $;\r\n" }},
        .expected = error.IllegalWhitespace,
        .mm0c = "invalid command keyword",
    },
    // The spec allows a NUL in a comment; mm0-c refuses one anywhere.
    .{
        .name = "NUL in a comment",
        .spec_edits = &.{.{ .find = "$ ) $;\n", .replace = "$ ) $; -- a\x00b\n" }},
        .expected = error.NullCharacter,
        .mm0c = "Null character in input",
    },
    // Binder lists: a dependency names a bound binder declared earlier, and
    // a name is declared once.
    .{
        .name = "dependency on an undeclared name",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .spec_edits = &.{.{ .find = "(p: wff x): wff;", .replace = "(p: wff q): wff;" }},
        .expected = error.InvalidDependency,
        .mm0c = "expecting variable",
    },
    .{
        .name = "dependency on a blank binder",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .spec_edits = &.{.{ .find = "{x: nat} (p: wff x)", .replace = "{_: nat} (p: wff _)" }},
        .expected = error.InvalidDependency,
        .mm0c = "expecting an identifier, not '_'",
    },
    .{
        .name = "dependency on a regular variable",
        .spec_edits = &.{.{ .find = "axiom ax_1 (a b: wff)", .replace = "axiom ax_1 (a: wff) (b: wff a)" }},
        .expected = error.InvalidDependency,
        .mm0c = "expecting bound variable",
    },
    .{
        .name = "binder name declared twice",
        .spec_edits = &.{.{ .find = "axiom ax_1 (a b: wff)", .replace = "axiom ax_1 (a a: wff)" }},
        .expected = error.DuplicateBinder,
        .mm0c = "variable shadowing is not allowed",
    },
    // Declaration names: one per namespace, and mm0-c reports a repeated
    // theorem with its term/def message.
    .{
        .name = "term name declared twice",
        .spec_edits = &.{.{ .find = "term not: wff > wff;", .replace = "term imp: wff > wff;" }},
        .expected = error.DuplicateTermName,
        .mm0c = "duplicate term/def name",
    },
    .{
        .name = "def named like an earlier term",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .spec_edits = &.{.{ .find = "def any_top", .replace = "def top" }},
        .expected = error.DuplicateTermName,
        .mm0c = "duplicate term/def name",
    },
    .{
        .name = "theorem named like an earlier axiom",
        .spec_edits = &.{.{ .find = "theorem id ", .replace = "theorem ax_1 " }},
        .expected = error.DuplicateAssertionName,
        .mm0c = "duplicate term/def name",
    },
    // A `notation` restates its term's binder and return types exactly.
    // `notation all {x: nat} (p: wff x): wff = ($A.$:30) x ($,$:30) p;`
    // passes both verifiers.
    .{
        .name = "notation return type names a sort as a dependency",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .spec_suffix = "notation all {x: nat} (p: wff x): wff wff = ($A.$:30) x ($,$:30) p;\n",
        .expected = error.InvalidDependency,
        .mm0c = "expecting variable",
    },
    .{
        .name = "notation binder missing a dependency",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .spec_suffix = "notation all {x: nat} (p: wff): wff = ($A.$:30) x ($,$:30) p;\n",
        .expected = error.NotationTypeMismatch,
        .mm0c = "variable type does not match theorem",
    },
    .{
        .name = "notation binder regular where the term's is bound",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .spec_suffix = "notation all (x: nat) (p: wff x): wff = ($A.$:30) x ($,$:30) p;\n",
        .expected = error.NotationTypeMismatch,
        .mm0c = "variable type does not match theorem",
    },
    .{
        .name = "notation return sort differs from the term's",
        .base = "dummy_def.mmb",
        .spec = "dummy_def.mm0",
        .spec_suffix = "notation all {x: nat} (p: wff x): nat = ($A.$:30) x ($,$:30) p;\n",
        .expected = error.NotationTypeMismatch,
        .mm0c = "return type does not match theorem",
    },
};

fn readMutantFile(
    allocator: std.mem.Allocator,
    name: []const u8,
) ![]align(@alignOf(mm0.Arg)) u8 {
    const path = try std.fmt.allocPrint(
        allocator,
        "tests/mmb_mutants/{s}",
        .{name},
    );
    defer allocator.free(path);
    return try std.Io.Dir.cwd().readFileAllocOptions(
        std.testing.io,
        path,
        allocator,
        .unlimited,
        std.mem.Alignment.of(mm0.Arg),
        null,
    );
}

fn buildSpec(allocator: std.mem.Allocator, mutant: Mutant) ![]u8 {
    const path = try std.fmt.allocPrint(allocator, "tests/mmb_mutants/{s}", .{mutant.spec});
    defer allocator.free(path);
    var spec = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, path, allocator, .unlimited);
    for (mutant.spec_edits) |edit| {
        const next = try std.mem.replaceOwned(u8, allocator, spec, edit.find, edit.replace);
        if (std.mem.eql(u8, next, spec)) return error.SpecEditMissed;
        allocator.free(spec);
        spec = next;
    }
    const full = try std.mem.concat(allocator, u8, &.{ spec, mutant.spec_suffix });
    allocator.free(spec);
    return full;
}

fn buildMmb(
    allocator: std.mem.Allocator,
    mutant: Mutant,
) ![]align(@alignOf(mm0.Arg)) u8 {
    const mmb = try readMutantFile(allocator, mutant.base);
    for (mutant.patches) |patch| {
        @memcpy(mmb[patch.at..][0..patch.bytes.len], patch.bytes);
    }
    if (mutant.truncate) |len| {
        return try allocator.realloc(mmb, len);
    }
    return mmb;
}

/// Runs mm0-c on the pair and returns its stderr, or null when mm0-c is not
/// installed.
fn runMm0c(
    allocator: std.mem.Allocator,
    dir: std.testing.TmpDir,
    mmb: []const u8,
    spec: []const u8,
) !?struct { term: std.process.Child.Term, stderr: []u8 } {
    const io = std.testing.io;
    try dir.dir.writeFile(io, .{ .sub_path = "mutant.mmb", .data = mmb });
    const mmb_path = try dir.dir.realPathFileAlloc(io, "mutant.mmb", allocator);
    defer allocator.free(mmb_path);

    var child = std.process.spawn(io, .{
        .argv = &.{ "mm0-c", mmb_path },
        .stdin = .pipe,
        .stdout = .ignore,
        .stderr = .pipe,
    }) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    defer child.kill(io);
    // The spec fits in the pipe buffer, so writing it before reading
    // mm0-c's output cannot deadlock. mm0-c rejects a bad header without
    // reading the spec at all, and may exit before the write (a broken
    // pipe), so a failed write is not an error here.
    child.stdin.?.writeStreamingAll(io, spec) catch {};
    child.stdin.?.close(io);
    child.stdin = null;

    var buffer: [4096]u8 = undefined;
    var reader = child.stderr.?.readerStreaming(io, &buffer);
    const stderr = reader.interface.allocRemaining(allocator, .limited(1 << 20)) catch |err|
        switch (err) {
            error.ReadFailed => return reader.err.?,
            else => |e| return e,
        };
    errdefer allocator.free(stderr);
    const term = try child.wait(io);
    return .{ .term = term, .stderr = stderr };
}

const Accepted = struct {
    name: []const u8,
    base: []const u8 = "tutorial.mmb",
    spec: []const u8 = "tutorial.mm0",
    patches: []const Patch = &.{},
};

// The tutorial's index is at 0xab8: the number of its tables, then an entry
// for each of `Name`, `VarN` and `HypN`, with its data field 4 bytes in and
// its pointer 8 bytes in. `Name` begins at 0x868, with the place of `wff`'s
// statement and then of its name. No verdict depends on any of it.
const accepted = [_]Accepted{
    .{ .name = "tutorial as it is" },
    .{ .name = "tables after the proofs", .base = "small.mmb", .spec = "small.mm0" },
    .{
        .name = "index past the end of the file",
        .patches = &.{.{ .at = 32, .bytes = &le32(0x100000) }},
    },
    .{
        .name = "index before the proofs",
        .patches = &.{.{ .at = 32, .bytes = &le32(1) }},
    },
    .{
        .name = "index with more tables than fit",
        .patches = &.{.{ .at = 0xab8, .bytes = &le32(1000) }},
    },
    .{
        .name = "index table past the end of the file",
        .patches = &.{.{ .at = 0xac8, .bytes = &le32(0x100000) }},
    },
    .{
        .name = "index table given twice",
        .patches = &.{.{ .at = 0xad0, .bytes = "Name" }},
    },
    .{
        .name = "index entry that places a statement elsewhere",
        .patches = &.{.{ .at = 0x868, .bytes = &le32(1) }},
    },
    .{
        .name = "index name past the end of the file",
        .patches = &.{.{ .at = 0x870, .bytes = &le32(0x100000) }},
    },
};

test "mmb mutants: what both verifiers accept" {
    const allocator = std.testing.allocator;
    var dir = std.testing.tmpDir(.{});
    defer dir.cleanup();

    var failures: usize = 0;
    for (accepted) |row| {
        const mutant: Mutant = .{
            .name = row.name,
            .base = row.base,
            .spec = row.spec,
            .patches = row.patches,
            .expected = undefined,
            .mm0c = undefined,
        };
        const spec = try buildSpec(allocator, mutant);
        defer allocator.free(spec);
        const mmb = try buildMmb(allocator, mutant);
        defer allocator.free(mmb);

        mm0.verifyPair(allocator, spec, mmb) catch |err| {
            std.debug.print("{s}: {s}\n", .{ row.name, @errorName(err) });
            failures += 1;
        };
        const oracle = try runMm0c(allocator, dir, mmb, spec) orelse continue;
        defer allocator.free(oracle.stderr);
        if (oracle.term != .exited or oracle.term.exited != 0) {
            std.debug.print("{s}: mm0-c refuses it:\n{s}\n", .{ row.name, oracle.stderr });
            failures += 1;
        }
    }
    try std.testing.expectEqual(@as(usize, 0), failures);
}

test "mmb mutants: each mutant is rejected as mm0-c rejects it" {
    const allocator = std.testing.allocator;
    var dir = std.testing.tmpDir(.{});
    defer dir.cleanup();

    var failures: usize = 0;
    for (mutants) |mutant| {
        const spec = try buildSpec(allocator, mutant);
        defer allocator.free(spec);
        const mmb = try buildMmb(allocator, mutant);
        defer allocator.free(mmb);

        if (mm0.verifyPair(allocator, spec, mmb)) |_| {
            std.debug.print("{s}: verified, expected {s}\n", .{
                mutant.name,
                @errorName(mutant.expected),
            });
            failures += 1;
        } else |err| if (err != mutant.expected) {
            std.debug.print("{s}: {s}, expected {s}\n", .{
                mutant.name,
                @errorName(err),
                @errorName(mutant.expected),
            });
            failures += 1;
        }

        const oracle = try runMm0c(allocator, dir, mmb, spec) orelse continue;
        defer allocator.free(oracle.stderr);
        const rejected = switch (oracle.term) {
            .exited => |code| code != 0,
            else => true,
        };
        if (!rejected or std.mem.indexOf(u8, oracle.stderr, mutant.mm0c) == null) {
            std.debug.print("{s}: mm0-c did not report \"{s}\":\n{s}\n", .{
                mutant.name,
                mutant.mm0c,
                oracle.stderr,
            });
            failures += 1;
        }
    }
    try std.testing.expectEqual(@as(usize, 0), failures);
}
