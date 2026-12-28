//! Name-suggestion and label-lookup helpers for diagnostics
//! (edit-distance suggestions, rule/label resolution).

const std = @import("std");
const GlobalEnv = @import("../../env.zig").GlobalEnv;
const ProofScript = @import("../../proof_script.zig");
const RuleApplication = ProofScript.RuleApplication;
const RuleCatalog = @import("../rule_catalog.zig");
const CompilerDiag = @import("../../diag.zig");
const CompilerContext = @import("../context.zig").CompilerContext;
const Diagnostic = CompilerDiag.Diagnostic;

const LabelIndexMap = @import("./types.zig").LabelIndexMap;
const ApplicationDiagnosticContext = @import("./types.zig").ApplicationDiagnosticContext;

/// Bounded Levenshtein distance: returns null when the distance exceeds
/// `max`. Used only on failed name lookups, so the quadratic cost is paid
/// once per diagnostic.
fn editDistanceAtMost(a: []const u8, b: []const u8, max: usize) ?usize {
    const larger = @max(a.len, b.len);
    const smaller = @min(a.len, b.len);
    if (larger - smaller > max) return null;
    if (larger > 64) return null;
    var prev: [65]usize = undefined;
    var curr: [65]usize = undefined;
    for (0..b.len + 1) |j| prev[j] = j;
    for (a[0..a.len], 0..) |ca, i| {
        curr[0] = i + 1;
        var row_min = curr[0];
        for (b[0..b.len], 0..) |cb, j| {
            const cost: usize = if (ca == cb) 0 else 1;
            curr[j + 1] = @min(
                @min(curr[j] + 1, prev[j + 1] + 1),
                prev[j] + cost,
            );
            row_min = @min(row_min, curr[j + 1]);
        }
        if (row_min > max) return null;
        @memcpy(prev[0 .. b.len + 1], curr[0 .. b.len + 1]);
    }
    if (prev[b.len] > max) return null;
    return prev[b.len];
}

fn suggestionThreshold(name_len: usize) usize {
    return if (name_len >= 5) 2 else 1;
}

/// Deterministically pick the known name closest to `name`: smallest edit
/// distance wins, lexicographic order breaks ties (hash-map iteration
/// order must not leak into diagnostics).
fn considerSuggestion(
    name: []const u8,
    candidate: []const u8,
    best: *?[]const u8,
    best_dist: *usize,
) void {
    const max = suggestionThreshold(name.len);
    const dist = editDistanceAtMost(name, candidate, max) orelse return;
    if (dist == 0) return;
    if (dist < best_dist.* or
        (dist == best_dist.* and best.* != null and
            std.mem.order(u8, candidate, best.*.?) == .lt))
    {
        best.* = candidate;
        best_dist.* = dist;
    }
}

/// The closest label to `name`, or null when none is close enough.
pub fn closestLabel(labels: *const LabelIndexMap, name: []const u8) ?[]const u8 {
    var best: ?[]const u8 = null;
    var best_dist: usize = std.math.maxInt(usize);
    for (0..labels.count()) |place| {
        considerSuggestion(name, labels.at(place).label, &best, &best_dist);
    }
    return best;
}

/// The closest rule name to `name`, or null when none is close enough.
fn closestRule(env: *const GlobalEnv, name: []const u8) ?[]const u8 {
    var best: ?[]const u8 = null;
    var best_dist: usize = std.math.maxInt(usize);
    var it = env.rule_names.iterator();
    while (it.next()) |entry| {
        considerSuggestion(name, entry.key_ptr.*, &best, &best_dist);
    }
    return best;
}

pub fn labelAppearsInBlock(
    block_lines: []const ProofScript.ProofLine,
    name: []const u8,
) bool {
    for (block_lines) |line| {
        if (std.mem.eql(u8, line.label, name)) return true;
    }
    return false;
}

pub fn lookupRuleApplicationId(
    self: *CompilerContext,
    env: *const GlobalEnv,
    rule_catalog: *RuleCatalog.Catalog,
    /// How far the `.mm0` has been parsed: a catalog entry past it is a
    /// rule declared later, one before it an unknown (failed) rule.
    mm0_pos: usize,
    labels: *const LabelIndexMap,
    diag_context: ApplicationDiagnosticContext,
    application: RuleApplication,
) !u32 {
    if (env.getRuleId(application.rule_name)) |rule_id| return rule_id;

    const declared_later = rule_catalog.declaredLater(application.rule_name, mm0_pos);
    // The catalog spans the whole `.mm0`, beyond what the check memo's
    // fingerprint covers; the memo re-verifies this lookup on a hit.
    if (self.editor.memo) |memo| {
        memo.noteCatalogLookup(application.rule_name, declared_later != null);
    }
    if (declared_later) |entry| {
        var diag: Diagnostic = .{
            .kind = .rule_not_yet_available,
            .err = error.RuleNotYetAvailable,
            .theorem_name = diag_context.theorem_name,
            .line_label = diag_context.line_label,
            .rule_name = application.rule_name,
            .span = application.rule_span,
        };
        CompilerDiag.setPhase(&diag, .theorem_application);
        CompilerDiag.addNote(&diag, .rule_declared_later, .mm0, null);
        CompilerDiag.addRelated(
            &diag,
            .rule_declaration_here,
            .mm0,
            entry.name_span,
        );
        self.setProof(diag);
        return error.RuleNotYetAvailable;
    }

    var diag = CompilerDiag.withPhase(.{
        .kind = .unknown_rule,
        .err = error.UnknownRule,
        .theorem_name = diag_context.theorem_name,
        .line_label = diag_context.line_label,
        .rule_name = application.rule_name,
        .span = application.rule_span,
    }, .theorem_application);
    if (env.term_names.get(application.rule_name) != null) {
        CompilerDiag.addNote(&diag, .name_is_term_not_rule, .proof, null);
    } else if (labels.contains(application.rule_name)) {
        CompilerDiag.addNote(&diag, .name_is_label_not_rule, .proof, null);
    } else if (closestRule(env, application.rule_name)) |suggestion| {
        diag.detail = .{ .name_suggestion = .{ .suggestion = suggestion } };
    }
    self.setProof(diag);
    return error.UnknownRule;
}
