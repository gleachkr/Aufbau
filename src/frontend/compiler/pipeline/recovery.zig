const std = @import("std");
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const RewriteRegistry = @import("../../rewrite_registry.zig").RewriteRegistry;
const MM0Parser = @import("../../parse_recovery.zig").MM0Parser;
const TermStmt = @import("../../parse_recovery.zig").TermStmt;
const ArgInfo = @import("../../parse_recovery.zig").ArgInfo;
const SurfaceExpr = @import("../../surface_expr.zig");
const TheoryStateModule = @import("../theory_state.zig");
const TheoryState = TheoryStateModule.TheoryState;
const CompilerContext = @import("../context.zig").CompilerContext;
const CompilerVars = @import("../vars.zig");
const Containers = @import("../../containers.zig");
const Metadata = @import("../metadata.zig");

const cloneManagedMap = Containers.cloneManagedMap;

const SortVarRegistry = CompilerVars.SortVarRegistry;

pub const WarningSnapshot = struct {
    warning_count: usize,
    dropped_warning_count: usize,

    pub fn capture(self: *CompilerContext) WarningSnapshot {
        return .{
            .warning_count = self.diagnostics.warning_count,
            .dropped_warning_count = self.diagnostics.dropped_warning_count,
        };
    }

    pub fn restore(
        self: WarningSnapshot,
        context: *CompilerContext,
    ) void {
        context.diagnostics.warning_count = self.warning_count;
        context.diagnostics.dropped_warning_count =
            self.dropped_warning_count;
    }
};

const ProviderStates = @import("../../tactic/api.zig").States;

/// The annotation data a declaration may add to, copied before it.
const AnnotationSnapshot = struct {
    registry: RewriteRegistry,
    provider_states: ProviderStates,

    fn capture(allocator: std.mem.Allocator, state: *const TheoryState) !AnnotationSnapshot {
        return .{
            .registry = try state.registry.clone(allocator),
            .provider_states = try state.provider_states.clone(allocator),
        };
    }

    fn restore(self: AnnotationSnapshot, state: *TheoryState) void {
        state.registry = self.registry;
        state.provider_states = self.provider_states;
    }
};

pub const TermRecoverySnapshot = struct {
    annotations: AnnotationSnapshot,
    term_count: usize,

    pub fn capture(
        allocator: std.mem.Allocator,
        state: *const TheoryState,
    ) !TermRecoverySnapshot {
        return .{
            .annotations = try AnnotationSnapshot.capture(allocator, state),
            .term_count = state.env.terms.items.len,
        };
    }

    pub fn restore(
        self: TermRecoverySnapshot,
        state: *TheoryState,
    ) void {
        self.annotations.restore(state);
    }

    pub fn discardTerm(
        self: TermRecoverySnapshot,
        env: *GlobalEnv,
        stmt: TermStmt,
    ) !void {
        if (env.terms.items.len > self.term_count) {
            env.invalidateLastTerm(stmt.name);
        } else {
            try env.appendInvalidTerm(stmt.name, stmt.args);
        }
    }
};

/// Taken just before a declaration is registered, to undo what a failed
/// registration left behind. Its @fresh, @freshen and @view entries are
/// stored under the new rule's id only, so undoing them is removing that
/// id. The annotation data is copied only when the declaration has
/// directives: without any, registration writes to the registry only once
/// every check has passed (`RewriteRegistry.checkDeclaredMember`).
pub const AssertionRecoverySnapshot = struct {
    annotations: ?AnnotationSnapshot,
    rule_count: usize,

    pub fn capture(
        allocator: std.mem.Allocator,
        state: *const TheoryState,
        annotations: []const []const u8,
    ) !AssertionRecoverySnapshot {
        return .{
            .annotations = if (Metadata.hasDirective(annotations))
                try AnnotationSnapshot.capture(allocator, state)
            else
                null,
            .rule_count = state.env.rules.items.len,
        };
    }

    pub fn restore(
        self: AssertionRecoverySnapshot,
        state: *TheoryState,
    ) void {
        if (self.annotations) |annotations| annotations.restore(state);
        const rule_id: u32 = @intCast(self.rule_count);
        _ = state.fresh_bindings.remove(rule_id);
        _ = state.freshen_bindings.remove(rule_id);
        _ = state.views.remove(rule_id);
    }

    pub fn rollbackRule(
        self: AssertionRecoverySnapshot,
        env: *GlobalEnv,
        name: []const u8,
    ) void {
        env.rollbackRulesToLen(self.rule_count, name);
    }
};

/// After a proof-local def fails to register: the parser already assigned
/// the def (and any dummies its header introduced) term ids, so reserve
/// those ids in `env` as unavailable placeholders instead of letting later
/// parsed expressions index past the env's table.
pub fn discardFailedLocalTerm(
    env: *GlobalEnv,
    parser: *const MM0Parser,
    parser_term_count: usize,
    name: []const u8,
) !void {
    const terms = parser.core.terms.items;
    if (terms.len <= parser_term_count) return;
    if (env.terms.items.len == terms.len) return env.invalidateLastTerm(name);
    for (terms[env.terms.items.len..]) |term| {
        const args = try env.allocator.alloc(ArgInfo, term.args.len);
        for (term.args, args) |arg, *out| out.* = .{
            .sort_name = SurfaceExpr.parserSortName(parser, arg.sort),
            .bound = arg.bound,
            .deps = arg.deps,
        };
        try env.appendInvalidTerm(name, args);
    }
}

pub fn cloneSortVarRegistry(
    allocator: std.mem.Allocator,
    src: *const SortVarRegistry,
) !SortVarRegistry {
    return .{
        .allocator = allocator,
        .tokens = try cloneManagedMap(allocator, &src.tokens),
        .pools = try cloneManagedMap(allocator, &src.pools),
        .declared = src.declared,
    };
}
