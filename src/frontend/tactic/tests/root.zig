//! The framework's own tests: what runs with no provider compiled in.
//! Shared fixtures live in helpers.zig. Each provider's tests are under
//! its own `tests/` (`tactics/search/tests/`, `tactics/conversion/tests/`).

comptime {
    _ = @import("./call_tests.zig");
    _ = @import("./open_goal_tests.zig");
    // The two normalizer engines, on the bags inference and the checker
    // both read.
    _ = @import("./normal_form_tests.zig");
}
