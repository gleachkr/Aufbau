// The one test root that reaches `lib.zig` by relative path, so the inline
// tests of library files run here and only here. Other roots consume the
// library as the `mm0` module, whose tests Zig does not collect.
const tactics = @import("./frontend/tactics.zig");

comptime {
    // A provider's tests run only in a build that has it (`-Dproviders`).
    if (tactics.has("search")) {
        _ = @import("./frontend/tactics/search/tests/root.zig");
    }
    if (tactics.has("conversion")) {
        _ = @import("./frontend/tactics/conversion/egraph.zig");
        _ = @import("./frontend/tactics/conversion/tests/root.zig");
    }
    if (tactics.has("lua")) {
        _ = @import("./frontend/tactics/lua/image.zig");
        _ = @import("./frontend/tactics/lua/tests.zig");
        _ = @import("./frontend/tactics/lua/libc/libc.zig");
    }
}

comptime {
    _ = @import("./tests/root.zig");
    _ = @import("./tests/fresh.zig");
    _ = @import("./frontend/tactic/tests/root.zig");
    _ = @import("./frontend/tactic/clipper.zig");
    _ = @import("./frontend/tactic/api.zig");
    _ = @import("./frontend/tactic/indexes.zig");
    _ = @import("./frontend/tactic/shape.zig");
    _ = @import("./frontend/tactic/ref_index.zig");
    _ = @import("./frontend/lsp/index.zig");
    _ = @import("./frontend/lsp/snapshot_tests.zig");
    _ = @import("./frontend/lsp/completion_tests.zig");
    _ = @import("./frontend/lsp/holes_tests.zig");
    _ = @import("./frontend/lsp/navigation_tests.zig");
    _ = @import("./frontend/lsp/rename_tests.zig");
    _ = @import("./frontend/pretty_print.zig");
    _ = @import("./frontend/relation_frame.zig");
    _ = @import("./frontend/text_util.zig");
    _ = @import("./frontend/view_trace.zig");
    _ = @import("./frontend/compiler/check_memo.zig");
    _ = @import("./frontend/compiler/diagnostic_sink.zig");
    // Files whose inline tests would otherwise run only because something
    // here happens to reference them (scripts/check-test-wiring.mjs).
    _ = @import("./frontend/acui_support.zig");
    _ = @import("./frontend/arena_allocator.zig");
    _ = @import("./frontend/reclaiming_allocator.zig");
    _ = @import("./frontend/binding_validation.zig");
    _ = @import("./frontend/checked_ir.zig");
    _ = @import("./frontend/debug.zig");
    _ = @import("./frontend/diag.zig");
    _ = @import("./frontend/imports.zig");
    _ = @import("./frontend/compiler/emit.zig");
    _ = @import("./frontend/compiler/mmb_writer.zig");
    _ = @import("./frontend/compiler/holes.zig");
    _ = @import("./frontend/compiler/check/checked_range.zig");
    _ = @import("./frontend/compiler/check/inline_hints.zig");
    _ = @import("./frontend/tactic/meta_store.zig");
    _ = @import("./frontend/compiler/inference/open_terms.zig");
    _ = @import("./frontend/def_ops/mirror_support.zig");
    _ = @import("./frontend/normalizer.zig");
    _ = @import("./frontend/normalizer/proof_emit.zig");
    // Must be a same-module comptime import: the test runner only collects
    // test decls reachable from the root module, so the previous routing
    // through the mm0 module (`mm0.DefOpsTests` in frontend/tests.zig)
    // silently ran zero of the def_ops tests from the April 2026 test split
    // onward.
    _ = @import("./frontend/def_ops/tests/root.zig");
}
