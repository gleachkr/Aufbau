//! The conversion provider's tests: `conversion?`, on the e-graph engine.

comptime {
    _ = @import("./conversion_tests.zig");
    _ = @import("./compute_tests.zig");
    _ = @import("./conversion_defs_tests.zig");
    _ = @import("./alpha_tests.zig");
    _ = @import("./conditional_tests.zig");
    _ = @import("./idempotent_sum_tests.zig");
    _ = @import("./ring_tests.zig");
    _ = @import("./frame_tests.zig");
    _ = @import("./pelletier_tests.zig");
}
