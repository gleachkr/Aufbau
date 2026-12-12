//! The search provider's own settings: what `ref?`, `exact?` and `auto?` run
//! with, and the tuned call the bench and the search tests make.

const std = @import("std");
const types = @import("../../tactic/types.zig");
const ProofScript = @import("../../proof_script.zig");
const ForwardOptions = types.ForwardOptions;
const SearchCounters = types.SearchCounters;
const default_work_budget = types.default_work_budget;

/// Which of the provider's placeholders a search is for: `ref?` cites what
/// is in reach, `exact?` applies one rule to it, `auto?` searches deeper.
pub const Mode = enum { ref, exact, auto };

/// Controls bounded recursive generation (`auto?`). Generation only
/// runs when the `auto?` keyword is under the cursor AND `enabled` is set by the
/// caller (the permit). The bench and `exact?` paths never enable it,
/// so they never pay generation cost.
pub const GenerateOptions = struct {
    enabled: bool = false,
    /// Maximum search depth, the `depth:` parameter. Null runs the search
    /// core until the budget runs out or a pass cuts nothing (`core/root.zig`).
    /// A budget of `null` needs a finite limit, since a goal with no proof
    /// would otherwise deepen for ever (`coreDepth`).
    max_depth: ?usize = null,
    /// Search without the limits on a passed cut from the start, the
    /// `cuts:` parameter (`core.Request.relaxed`). Such a search reaches
    /// proofs the limited one cannot within its budget and is far slower on
    /// most goals, so it is what a miss suggests, not the default
    /// (`miss.retryFor`).
    relaxed: bool = false,
    /// Forward-saturation bounds. Saturation only runs at all when
    /// the theory declares `@auto forward` rules.
    forward: ForwardOptions = .{},
    /// Content-keyed query-shape cache (Lever M-content): memoize the
    /// query-side template `ShapeSet` per session, keyed by a structural
    /// serialization of everything the shape builder reads (sound by
    /// construction — see `ref_index.ShapeCache`). Default on; the bench A/Bs
    /// it via `--no-shape-cache`.
    shape_cache: bool = true,
    /// Cost-weighted per-call latency cap: total weighted work ticks one
    /// `auto?` call may consume, forward saturation and the core (see
    /// `GlobalBudget`; units ≈ ns of native wall on the calibration machine,
    /// so 2.3e9 ≈ 2.3 s, and the corpus's slowest search takes about 3 s).
    /// Exhaustion ends the search, and the tick counts are deterministic, so
    /// capped results are machine-independent. The default is set by that
    /// latency, not by the corpus's most expensive proof: a few proofs cost
    /// more and need a raised `budget:`, which the miss report suggests.
    /// Null disables the cap.
    global_budget: ?u64 = default_work_budget,
    /// The search core's safety bounds: how deep one branch may nest and
    /// how much memory a run may hold (`types.SearchGuards`).
    guards: types.SearchGuards = .{},

    /// The depth limit of a call that sets none and has no budget.
    pub const default_depth: usize = 6;

    /// The call's depth limit, or `default_depth`: the depth a miss report
    /// and its retry advice start from.
    pub fn defaultDepth(self: GenerateOptions) usize {
        return self.max_depth orelse default_depth;
    }

    /// The core's limit: none, unless the call sets one or has no budget.
    pub fn coreDepth(self: GenerateOptions) ?usize {
        return self.max_depth orelse if (self.global_budget == null) default_depth else null;
    }
};

/// The search provider's own settings (`exact?`, `auto?`), given to it
/// where it is registered (`search.provider`).
pub const CoreConfig = struct {
    generate: GenerateOptions = .{ .enabled = true },
    /// Receives what the search counted. Observe-only: the search never
    /// reads them back.
    counters: ?*SearchCounters = null,
};

/// A call that also sets the search provider's own options: for the bench
/// and the search tests (`search.suggestionsTuned`). Hosts use
/// `SourceSuggestionOptions`.
pub const TunedOptions = struct {
    max_results: usize = 5,
    apply_at_offset: bool = false,
    tactic_result_limit: ?usize = null,
    /// Also receives the call's `cold_setup_ns`, `warm_search_ns`,
    /// `trim_ns` and `untrimmed`.
    counters: ?*SearchCounters = null,
    /// Generation only runs for `auto?` when `enabled` is set.
    generate: GenerateOptions = .{},
    status_detail: bool = false,
    work_allocator: ?std.mem.Allocator = null,
    block: ?ProofScript.ProofBlock = null,
    known_bodies: ?ProofScript.KnownBodies = null,
};
