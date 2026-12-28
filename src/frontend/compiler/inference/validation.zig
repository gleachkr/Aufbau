const std = @import("std");
const ExprId = @import("../../expr.zig").ExprId;
const TheoremContext = @import("../../expr.zig").TheoremContext;
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RuleDecl = @import("../../env.zig").RuleDecl;
const ParseRecovery = @import("../../parse_recovery.zig");
const ArgInfo = ParseRecovery.ArgInfo;
const AssertionStmt = ParseRecovery.AssertionStmt;
const BindingValidation = @import("../../binding_validation.zig");
const ViewTrace = @import("../../view_trace.zig");
const text_util = @import("../../text_util.zig");
const CompilerDiag = @import("../../diag.zig");
const CompilerContext = @import("../context.zig").CompilerContext;
const DebugConfig = @import("../../debug.zig").DebugConfig;
const DebugTrace = @import("../../debug.zig");

const ExprInfo = BindingValidation.ExprInfo;
pub const DepViolationDetail = CompilerDiag.DepViolationDiagnosticDetail;

/// Report the first value in `bindings`, a slice of `ExprId` or `?ExprId`, that
/// its argument of `rule` does not take, or the first two that share a variable
/// the rule keeps apart. One not known yet is passed over.
pub fn validateBindings(
    self: *CompilerContext,
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    parser: ?*const ParseRecovery.MM0Parser,
    theorem_vars: ?*const NameExprMap,
    assertion: AssertionStmt,
    line: anytype,
    rule: *const RuleDecl,
    bindings: anytype,
) !void {
    for (bindings, 0..) |maybe, idx| {
        const binding = @as(?ExprId, maybe) orelse continue;
        validateBindingExpr(
            env,
            theorem,
            rule.args[idx],
            binding,
        ) catch |err| {
            var diag = CompilerDiag.withPhase(.{
                .kind = .generic,
                .err = err,
                .theorem_name = assertion.name,
                .line_label = line.label,
                .rule_name = line.application.rule_name,
                .name = rule.arg_names[idx],
                .span = CompilerDiag.proofBindingDiagnosticSpan(line, rule.arg_names[idx]),
            }, .inference);
            var note_bufs: BindingValidationNoteBufs = .{};
            attachBindingValidationNotes(
                &diag,
                &note_bufs,
                env,
                theorem,
                parser,
                theorem_vars,
                rule.args[idx],
                binding,
                err,
            );
            self.setProof(diag);
            return err;
        };
    }
    if (try BindingValidation.ruleDepViolation(env, theorem, rule, bindings)) |found_detail| {
        var detail = found_detail;
        var text_bufs: DepViolationTextBufs = .{};
        attachDepViolationBindingTexts(
            &text_bufs,
            env,
            theorem,
            parser,
            theorem_vars,
            &detail,
            bindings[detail.first_arg_idx],
            bindings[detail.second_arg_idx],
        );
        DebugTrace.traceDependency(
            self.debug,
            "rule {s} on line {s} violates dependency constraints",
            .{ rule.name, line.label },
        );
        if (detail.first_arg_name) |first_name| {
            DebugTrace.traceDependency(
                self.debug,
                "  conflicting binders: {s} and {s}",
                .{
                    first_name,
                    detail.second_arg_name orelse "_",
                },
            );
        }
        DebugTrace.traceDependency(
            self.debug,
            "  deps: first=0x{x} second=0x{x}",
            .{ detail.first_deps, detail.second_deps },
        );
        self.setProof(CompilerDiag.withPhase(.{
            .kind = .generic,
            .err = error.DepViolation,
            .theorem_name = assertion.name,
            .line_label = line.label,
            .rule_name = line.application.rule_name,
            .span = line.ruleApplicationSpan(),
            .detail = .{ .dep_violation = detail },
        }, .theorem_application));
        return error.DepViolation;
    }
}

pub const NameExprMap = std.StringHashMap(
    *const @import("../../parsed_expr.zig").Expr,
);

pub const dep_violation_text_buf_len = 512;

/// Stack scratch for `attachDepViolationBindingTexts`. The caller keeps
/// these alive through `setProof`; the sink stable-copies the slices at
/// set time, so the buffers may die with the caller's frame afterwards.
pub const DepViolationTextBufs = struct {
    first: [dep_violation_text_buf_len]u8 = undefined,
    second: [dep_violation_text_buf_len]u8 = undefined,
};

/// Fill the detail's notation-rendered assignment texts from the two
/// violating binding expressions. Best-effort: rendering failure (or an
/// expression too large for the scratch buffer) leaves the field null,
/// which renderers treat as "omit the assignment line". `parser` +
/// `theorem_vars` enable real binder names and declared notation; without
/// them the render falls back to internal coordinates, so callers should
/// pass both whenever they are in scope.
pub fn attachDepViolationBindingTexts(
    bufs: *DepViolationTextBufs,
    env: *const GlobalEnv,
    theorem: *const TheoremContext,
    parser: ?*const ParseRecovery.MM0Parser,
    theorem_vars: ?*const NameExprMap,
    detail: *DepViolationDetail,
    first_expr: ?ExprId,
    second_expr: ?ExprId,
) void {
    var names = ViewTrace.OptionalDiagNames.build(
        theorem.allocator,
        theorem,
        parser,
        theorem_vars,
    );
    defer names.deinit(theorem.allocator);
    const names_ptr = names.ptr();

    if (first_expr) |expr_id| {
        detail.first_binding_text =
            renderBoundedExpr(&bufs.first, env, theorem, names_ptr, expr_id);
    }
    if (second_expr) |expr_id| {
        detail.second_binding_text =
            renderBoundedExpr(&bufs.second, env, theorem, names_ptr, expr_id);
    }
}

/// `CompilerDiag.takeScratchDetail`, with what a congruence step assigned
/// to its clashing arguments rendered into `bufs`.
pub fn takeScratchDetail(
    bufs: *DepViolationTextBufs,
    scratch: *CompilerDiag.Scratch,
    mark: CompilerDiag.Scratch.Mark,
    env: *const GlobalEnv,
    theorem: *const TheoremContext,
    parser: ?*const ParseRecovery.MM0Parser,
    theorem_vars: ?*const NameExprMap,
    err: anyerror,
) ?CompilerDiag.ScratchDetail {
    var taken = CompilerDiag.takeScratchDetail(scratch, mark, env, err) orelse
        return null;
    if (taken.clashing_exprs) |exprs| switch (taken.detail) {
        .dep_violation => |*detail| attachDepViolationBindingTexts(
            bufs,
            env,
            theorem,
            parser,
            theorem_vars,
            detail,
            exprs[0],
            exprs[1],
        ),
        else => {},
    };
    return taken;
}

fn renderBoundedExpr(
    buf: []u8,
    env: *const GlobalEnv,
    theorem: *const TheoremContext,
    names_ptr: ?*const ViewTrace.DiagNames,
    expr_id: ExprId,
) ?[]const u8 {
    var fba = std.heap.FixedBufferAllocator.init(buf);
    const text = if (names_ptr) |names|
        ViewTrace.formatExprNamed(
            fba.allocator(),
            theorem,
            env,
            names,
            expr_id,
        ) catch return null
    else
        ViewTrace.formatExpr(
            fba.allocator(),
            theorem,
            env,
            expr_id,
        ) catch return null;
    return text_util.truncateUtf8(text, 64);
}

pub const binding_note_buf_len = 192;

/// Stack scratch for `attachBindingValidationNotes`; same lifetime contract
/// as `DepViolationTextBufs` (alive through setProof, sink copies at set
/// time).
pub const BindingValidationNoteBufs = struct {
    resolved: [binding_note_buf_len]u8 = undefined,
};

/// Notes for an inferred binding that failed sort/boundness validation:
/// what the binder was resolved to, and which sorts disagree. Both facts
/// are in hand at the failure point; without them the summary alone gives
/// the author nothing to act on. Best-effort — a failed render or an
/// oversized message just omits that note.
pub fn attachBindingValidationNotes(
    diag: *CompilerDiag.Diagnostic,
    bufs: *BindingValidationNoteBufs,
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    parser: ?*const ParseRecovery.MM0Parser,
    theorem_vars: ?*const NameExprMap,
    expected: ArgInfo,
    expr_id: ExprId,
    err: anyerror,
) void {
    var names = ViewTrace.OptionalDiagNames.build(
        theorem.allocator,
        theorem,
        parser,
        theorem_vars,
    );
    defer names.deinit(theorem.allocator);
    const names_ptr = names.ptr();

    if (renderBoundedExpr(
        &bufs.resolved,
        env,
        theorem,
        names_ptr,
        expr_id,
    )) |text| {
        CompilerDiag.addNote(diag, .{ .binder_resolved_to = .{
            .text = text,
        } }, .proof, null);
    }

    const info = BindingValidation.exprInfo(env, theorem, expr_id) catch return;
    const message: CompilerDiag.NoteMessage = switch (err) {
        error.SortMismatch => .{ .binding_sort_mismatch = .{
            .actual_sort = info.sort_name,
            .expected_sort = expected.sort_name,
        } },
        error.BoundnessMismatch => .rule_requires_bound_var_here,
        else => return,
    };
    CompilerDiag.addNote(diag, message, .proof, null);
}

// Inference only solves equalities. We still need the same sort, boundness,
// and dependency checks that explicit parser-side argument parsing performs.
pub fn validateBindingExpr(
    env: *const GlobalEnv,
    theorem: *TheoremContext,
    expected: ArgInfo,
    expr_id: ExprId,
) !void {
    const info = try BindingValidation.exprInfo(env, theorem, expr_id);
    if (!std.mem.eql(u8, info.sort_name, expected.sort_name)) {
        return error.SortMismatch;
    }
    // Match verifier semantics: bound params require bound exprs,
    // but regular params accept any expression (including bound vars).
    if (expected.bound and !info.bound) return error.BoundnessMismatch;
    // Note: dep checking is deferred to the verifier which checks deps
    // relative to the theorem's own bound variables.
}
