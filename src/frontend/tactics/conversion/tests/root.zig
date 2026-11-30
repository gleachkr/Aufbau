//! The conversion provider's tests: `conversion?`, on the e-graph engine.
//! They make their calls through the search provider's tuned entry
//! (`tactic/tests/helpers.zig`), so they run only in a build with both.

comptime {
    _ = @import("./conversion_tests.zig");
    _ = @import("./compute_tests.zig");
    _ = @import("./conversion_defs_tests.zig");
    _ = @import("./alpha_tests.zig");
    _ = @import("./conditional_tests.zig");
    _ = @import("./ring_tests.zig");
}
