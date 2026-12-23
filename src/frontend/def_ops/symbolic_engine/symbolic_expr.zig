const std = @import("std");
const ExprId = @import("../../expr.zig").ExprId;
const Types = @import("../types.zig");
const MatchState = @import("../match_state.zig");
const Root = @import("witness_state.zig");

const SymbolicExpr = Types.SymbolicExpr;
const BoundValue = Types.BoundValue;
const MatchSession = MatchState.MatchSession;

const resymbolizePlaceholderExpr = Root.resymbolizePlaceholderExpr;

pub fn symbolicSortName(
    self: anytype,
    symbolic: *const SymbolicExpr,
    state: *const MatchSession,
) ?[]const u8 {
    return switch (symbolic.*) {
        .binder => null,
        .fixed => |expr_id| exprSortName(self, expr_id),
        .dummy => |slot| if (slot < state.symbolic_dummy_infos.items.len)
            state.symbolic_dummy_infos.items[slot].sort_name
        else
            null,
        .app => |app| if (app.term_id < self.shared.env.terms.items.len)
            self.shared.env.terms.items[app.term_id].ret_sort_name
        else
            null,
    };
}

pub fn symbolicToConcreteIfPlain(
    self: anytype,
    symbolic: *const SymbolicExpr,
    state: *const MatchSession,
) anyerror!?ExprId {
    return switch (symbolic.*) {
        .binder => null,
        .dummy => null,
        .fixed => |expr_id| expr_id,
        .app => |app| blk: {
            const args = try self.shared.allocator.alloc(ExprId, app.args.len);
            errdefer self.shared.allocator.free(args);
            for (app.args, 0..) |arg, idx| {
                args[idx] = (try symbolicToConcreteIfPlain(
                    self,
                    arg,
                    state,
                )) orelse {
                    self.shared.allocator.free(args);
                    break :blk null;
                };
            }
            break :blk try self.shared.theorem.interner.internAppOwned(
                app.term_id,
                args,
            );
        },
    };
}

pub fn symbolicExprEql(
    self: anytype,
    lhs: *const SymbolicExpr,
    rhs: *const SymbolicExpr,
) bool {
    return switch (lhs.*) {
        .binder => |idx| switch (rhs.*) {
            .binder => |rhs_idx| idx == rhs_idx,
            else => false,
        },
        .fixed => |expr_id| switch (rhs.*) {
            .fixed => |rhs_expr| expr_id == rhs_expr,
            else => false,
        },
        .dummy => |slot| switch (rhs.*) {
            .dummy => |rhs_slot| slot == rhs_slot,
            else => false,
        },
        .app => |app| switch (rhs.*) {
            .app => |rhs_app| blk: {
                if (app.term_id != rhs_app.term_id) break :blk false;
                if (app.args.len != rhs_app.args.len) break :blk false;
                for (app.args, rhs_app.args) |lhs_arg, rhs_arg| {
                    if (!symbolicExprEql(self, lhs_arg, rhs_arg)) {
                        break :blk false;
                    }
                }
                break :blk true;
            },
            else => false,
        },
    };
}

pub fn boundValueRepresentative(
    self: anytype,
    bound: BoundValue,
) anyerror!*const SymbolicExpr {
    return switch (bound) {
        .concrete => |concrete| if (concrete.mode == .exact)
            try self.allocSymbolic(.{ .fixed = concrete.raw })
        else
            concrete.repr,
        .symbolic => |symbolic| symbolic.expr,
    };
}

pub fn exprSortName(
    self: anytype,
    expr_id: ExprId,
) ?[]const u8 {
    if (self.shared.theorem.currentLeafSortName(expr_id)) |sort_name| {
        return sort_name;
    }

    const app = switch (self.shared.theorem.interner.node(expr_id).*) {
        .app => |value| value,
        .variable, .placeholder => return null,
    };
    return if (app.term_id < self.shared.env.terms.items.len)
        self.shared.env.terms.items[app.term_id].ret_sort_name
    else
        null;
}

/// `expr_id` with each subterm that is a concrete binding of `state` read
/// back as that binder and each placeholder as a witness slot, or null when
/// no subterm is either.
pub fn resymbolizeBinding(
    self: anytype,
    expr_id: ExprId,
    state: *MatchSession,
    witness_slots: *std.AutoHashMapUnmanaged(ExprId, usize),
) anyerror!?*const SymbolicExpr {
    // Only a concrete binding or a placeholder reads back, and placeholder
    // presence is memoized per node: without either, skip the walk, which
    // costs the size of the DAG on every binding (#432).
    if (!hasConcreteBinding(state) and self.shared.exprIsPlaceholderFree(expr_id)) {
        return null;
    }
    // Subterms already found to read back as null. A null answer depends on
    // `state.bindings` and the subterm alone, so a shared subterm is walked
    // once, not once per path.
    var plain: std.AutoHashMapUnmanaged(ExprId, void) = .empty;
    defer plain.deinit(self.shared.allocator);
    return resymbolizeBindingIn(self, expr_id, state, witness_slots, &plain);
}

fn resymbolizeBindingIn(
    self: anytype,
    expr_id: ExprId,
    state: *MatchSession,
    witness_slots: *std.AutoHashMapUnmanaged(ExprId, usize),
    plain: *std.AutoHashMapUnmanaged(ExprId, void),
) anyerror!?*const SymbolicExpr {
    if (try symbolicForExistingConcreteBinding(self, expr_id, state)) |binding| {
        return binding;
    }

    const node = self.shared.theorem.interner.node(expr_id);
    return switch (node.*) {
        .variable => null,
        .placeholder => |idx| try resymbolizePlaceholderExpr(
            self,
            expr_id,
            idx,
            state,
            witness_slots,
        ),
        .app => |app| blk: {
            if (plain.contains(expr_id)) break :blk null;
            // Most subterms read back as null: symbolic arguments are built
            // only from the first that does not.
            const first, const first_symbolic = for (app.args, 0..) |arg_expr, idx| {
                if (try resymbolizeBindingIn(
                    self,
                    arg_expr,
                    state,
                    witness_slots,
                    plain,
                )) |symbolic_arg| break .{ idx, symbolic_arg };
            } else {
                try plain.put(self.shared.allocator, expr_id, {});
                break :blk null;
            };
            const args = try self.shared.allocator.alloc(
                *const SymbolicExpr,
                app.args.len,
            );
            errdefer self.shared.allocator.free(args);
            for (app.args[0..first], args[0..first]) |arg_expr, *arg| {
                arg.* = try self.allocSymbolic(.{ .fixed = arg_expr });
            }
            args[first] = first_symbolic;
            for (app.args[first + 1 ..], args[first + 1 ..]) |arg_expr, *arg| {
                arg.* = try resymbolizeBindingIn(
                    self,
                    arg_expr,
                    state,
                    witness_slots,
                    plain,
                ) orelse try self.allocSymbolic(.{ .fixed = arg_expr });
            }
            break :blk try self.allocSymbolic(.{ .app = .{
                .term_id = app.term_id,
                .args = args,
            } });
        },
    };
}

fn hasConcreteBinding(state: *const MatchSession) bool {
    for (state.bindings) |binding| {
        if (binding != null and binding.? == .concrete) return true;
    }
    return false;
}

pub fn symbolicForExistingConcreteBinding(
    self: anytype,
    expr_id: ExprId,
    state: *const MatchSession,
) anyerror!?*const SymbolicExpr {
    for (state.bindings, 0..) |binding_opt, idx| {
        const binding = binding_opt orelse continue;
        switch (binding) {
            .concrete => |concrete| {
                if (concrete.raw != expr_id) continue;
                return try self.allocSymbolic(.{ .binder = idx });
            },
            .symbolic => {},
        }
    }
    return null;
}
