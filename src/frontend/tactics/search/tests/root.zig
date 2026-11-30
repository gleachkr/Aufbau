//! The search provider's tests: `exact?` and `auto?`, on the search core.

comptime {
    _ = @import("./source_tests.zig");
    _ = @import("./auto_tests.zig");
    _ = @import("./core_tests.zig");
    _ = @import("./apply_tests.zig");
    _ = @import("./prune_tests.zig");
    _ = @import("./forward_tests.zig");
    _ = @import("./tunables_tests.zig");
}
