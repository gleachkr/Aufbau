const std = @import("std");
const mm0 = @import("../lib.zig");
const web_demo_fixtures = @import("web_demo_fixtures");
const test_filters = @import("test_options").test_filters;
const proof_case_loop_test = @import("test_options").proof_case_loop_test;

const Compiler = mm0.Compiler;
const Mmb = mm0.Mmb;
const Tactics = mm0.CompilerSupport.Tactics;

const ProofCaseOutcome = union(enum) {
    pass,
    fail: anyerror,
    // Compiles with a `sorry!` warning; the MMB is well-formed but the
    // verifier reports the admitted statement (and mm0-c exits 3).
    sorry,
    // Expected-failure cases for known frontend bugs.
    known_fail,
    // Explicitly unsupported cases whose semantics need a broader design.
    unsupported,
};

const ProofCase = struct {
    stem: []const u8,
    outcome: ProofCaseOutcome,
    /// It calls the tactics of the providers compiled in by default, and is
    /// skipped in a build without one of them.
    calls_tactics: bool = false,
};

const ProofCaseMetadata = struct {
    stem: []const u8,
    reason: []const u8,
};

const known_proof_case_failures = [_]ProofCaseMetadata{};

const unsupported_proof_cases = [_]ProofCaseMetadata{};

fn lookupProofCaseReason(
    entries: []const ProofCaseMetadata,
    stem: []const u8,
) ?[]const u8 {
    for (entries) |entry| {
        if (std.mem.eql(u8, entry.stem, stem)) return entry.reason;
    }
    return null;
}

fn knownFailReason(stem: []const u8) ?[]const u8 {
    return lookupProofCaseReason(&known_proof_case_failures, stem);
}

fn unsupportedReason(stem: []const u8) ?[]const u8 {
    return lookupProofCaseReason(&unsupported_proof_cases, stem);
}

const proof_case_ext = "auf";

const proof_cases = [_]ProofCase{
    // The kernel once sized the MMB name table in u8 arithmetic, so any
    // file with 16 or more sorts failed to load.
    .{ .stem = "pass_seventeen_sorts", .outcome = .pass },
    // Only bound binders are capped (55); a rule may have more args. The
    // binding checks once kept per-arg state in fixed [56] buffers.
    .{ .stem = "pass_wide_rule_70_args", .outcome = .pass },
    .{ .stem = "fail_wide_rule_dep_violation", .outcome = .{ .fail = error.DepViolation } },
    // Multi-file: `.mm0` imports joined in post-order, paired `.auf` files
    // concatenated in the same order (lib/prop_right.mm0 has none).
    .{ .stem = "pass_import_diamond", .outcome = .pass },
    .{ .stem = "fail_import_cycle", .outcome = .{ .fail = error.ImportCycle } },
    .{ .stem = "fail_import_missing", .outcome = .{ .fail = error.ImportUnresolved } },
    .{ .stem = "pass_include_local", .outcome = .pass },
    .{ .stem = "fail_include_cycle", .outcome = .{ .fail = error.ImportCycle } },
    .{ .stem = "fail_include_missing", .outcome = .{ .fail = error.ImportUnresolved } },
    .{ .stem = "fail_include_twice", .outcome = .{ .fail = error.DuplicateInclude } },
    // `@rewrite add_comm` rewrites `c + d` back to itself.
    .{ .stem = "fail_rewrite_cycle", .outcome = .{ .fail = error.RewriteCycle } },
    // `@rewrite add_grow` leaves a bigger redex at every step.
    .{ .stem = "fail_rewrite_step_limit", .outcome = .{ .fail = error.RewriteStepLimit } },
    // The same through a `@view` rule's `@recover`, where matching once
    // walked the growing terms as trees.
    .{ .stem = "fail_rewrite_step_limit_recover", .outcome = .{ .fail = error.RewriteStepLimit } },
    // `seq`'s @relation declares `_` for its transport, so no `seq` fact
    // can be converted.
    .{ .stem = "fail_missing_transport", .outcome = .{ .fail = error.MissingTransport } },
    .{ .stem = "pass_rule_symbolic_witness", .outcome = .pass },
    .{ .stem = "pass_symbolic_witness_repeated_premises", .outcome = .pass },
    .{ .stem = "pass_def_erased_arg_clash", .outcome = .pass },
    .{ .stem = "pass_def_erased_arg_concl", .outcome = .pass },
    // Projection defs (body unfolds to a bare argument): folding a
    // representative into one, before #626 removed folding, recursed until
    // the stack overflowed.
    .{ .stem = "pass_def_projection", .outcome = .pass },
    // Def compression folded a def-headed context member into an earlier
    // alpha-equivalent def, and folding back needed a fresh @vars name the
    // theorem had used up (#586; folding is gone since #626).
    .{ .stem = "pass_def_keeps_own_def", .outcome = .pass },
    // An inferred binding came back folded into a 0-ary def (`s z` as `n1`),
    // which an inline sub-proof's rule could not match (#586).
    .{ .stem = "pass_def_nullary_binding_unfolded", .outcome = .pass },
    // The normalized comparison read a binding through its representative,
    // which folded `s nz` into an unrelated `sn nz`, so `enc (s a)` could
    // no longer rewrite (#619).
    .{ .stem = "pass_def_binding_keeps_redex", .outcome = .pass },
    .{ .stem = "pass_keep", .outcome = .pass },
    .{ .stem = "pass_label", .outcome = .pass },
    .{ .stem = "pass_chained_alpha", .outcome = .pass },
    .{ .stem = "pass_chained_basic", .outcome = .pass },
    .{ .stem = "pass_chained_fallback", .outcome = .pass },
    .{ .stem = "pass_chained_metadata", .outcome = .pass },
    .{ .stem = "pass_chained_normalize", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_beta", .outcome = .pass },
    .{ .stem = "pass_acui_rewrite_residual", .outcome = .pass },
    .{ .stem = "pass_nested_additive_inline", .outcome = .pass },
    .{ .stem = "pass_ret_deps", .outcome = .pass },
    // Hidden dummies declared ahead of (or between) bound binders shift the
    // binder-space dep-bit indices away from the bound-arg indices MMB uses.
    .{ .stem = "pass_dummy_before_bound_arg", .outcome = .pass },
    .{
        .stem = "fail_chained_bare_rule_label",
        .outcome = .{ .fail = error.UnknownLabel },
    },
    .{
        .stem = "fail_chained_unknown_rule",
        .outcome = .{ .fail = error.UnknownRule },
    },
    .{
        .stem = "fail_chained_ref_count",
        .outcome = .{ .fail = error.RefCountMismatch },
    },
    .{
        .stem = "fail_chained_hyp_mismatch",
        .outcome = .{ .fail = error.HypothesisMismatch },
    },
    .{
        .stem = "fail_chained_missing_binding",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_chained_fallback_cycle",
        .outcome = .{ .fail = error.FallbackCycle },
    },
    .{ .stem = "pass_named_hyp_refs", .outcome = .pass },
    .{
        .stem = "fail_named_hyp_unknown",
        .outcome = .{ .fail = error.UnknownHypothesisRef },
    },
    .{
        .stem = "fail_named_hyp_ambiguous",
        .outcome = .{ .fail = error.AmbiguousHypothesisRef },
    },
    // mm0-c requires all hypotheses after all variables (parser.c:414);
    // abc used to accept the interleaved form and fail the mm0-c
    // cross-check (herbrand's original sb_congr).
    .{
        .stem = "fail_var_after_hyp",
        .outcome = .{ .fail = error.VariableAfterHypothesis },
    },
    .{ .stem = "pass_gen", .outcome = .pass },
    .{ .stem = "pass_dup", .outcome = .pass },
    .{ .stem = "pass_def", .outcome = .pass },
    .{ .stem = "pass_public_bodyless_def", .outcome = .pass },
    .{ .stem = "pass_proof_local_def", .outcome = .pass },
    .{ .stem = "pass_local_def_acui", .outcome = .pass },
    .{ .stem = "pass_local_def_in_filler", .outcome = .pass },
    .{ .stem = "pass_local_notation", .outcome = .pass },
    .{ .stem = "pass_def_dummy", .outcome = .pass },
    .{ .stem = "pass_def_transport", .outcome = .pass },
    .{ .stem = "pass_def_unfold_line", .outcome = .pass },
    .{ .stem = "pass_def_unfold_ref", .outcome = .pass },
    .{ .stem = "pass_def_unfold_final", .outcome = .pass },
    .{ .stem = "pass_def_unfold_final_reverse", .outcome = .pass },
    .{ .stem = "pass_def_unfold_dummy", .outcome = .pass },
    .{ .stem = "pass_def_view_basic", .outcome = .pass },
    .{ .stem = "pass_def_rewrite_concl", .outcome = .pass },
    .{ .stem = "pass_def_rewrite_hyp", .outcome = .pass },
    // Strict replay stays exact, but omitted binders can fall back to
    // shared targeted transparency when needed.
    .{ .stem = "pass_def_infer_expected", .outcome = .pass },
    .{ .stem = "pass_def_infer_actual", .outcome = .pass },
    .{ .stem = "pass_def_infer_hyp", .outcome = .pass },
    .{ .stem = "pass_def_infer_dummy", .outcome = .pass },
    .{ .stem = "pass_def_infer_user_side", .outcome = .pass },
    .{ .stem = "pass_def_infer_user_side_hyp", .outcome = .pass },
    .{ .stem = "pass_def_infer_user_side_final", .outcome = .pass },
    .{ .stem = "pass_def_all_elim_free_param", .outcome = .pass },
    .{ .stem = "pass_category_defs_direct", .outcome = .pass },
    .{ .stem = "pass_infer_normalized_conclusion", .outcome = .pass },
    .{ .stem = "pass_alleq_normalized_inference", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_explicit", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_infer", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_and_elim", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_all_elim_ctx", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_all_elim_ctx_auto", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_all_elim_ctx_reorder", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_all_elim_ctx_unfold", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_all_elim_ctx_fold", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_all_elim_ctx_twostep", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_imp_elim_ctx_mixed", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_view_intro", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_noview_intro", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_noview_intro_imp", .outcome = .pass },
    .{ .stem = "pass_noview_intro_imp_literal", .outcome = .pass },
    // Historically named fail_verify_hidden_dummy_dep, but the failure has
    // long been a compile-time dep-validation rejection; the runner now
    // guarantees that a fail-case which compiles but does not verify is
    // surfaced as an emission gap, so the stage can no longer drift silently.
    .{
        .stem = "fail_hidden_dummy_dep",
        .outcome = .{ .fail = error.DepViolation },
    },
    // The same proof where a `@rewrite` rule of the substitution's own takes
    // it away, past the argument its `@congr` rule may not rewrite.
    .{ .stem = "pass_rewrite_past_blocked_arg", .outcome = .pass },
    // A substitution its `@congr` rule may not rewrite into, the same on
    // both sides of a line, while the context beside it is rewritten.
    .{ .stem = "pass_rewrite_beside_blocked_arg", .outcome = .pass },
    .{
        .stem = "fail_def_body_free_hidden_binder",
        .outcome = .{ .fail = error.DepViolation },
    },
    // The fixture theories' alpha axioms must not let the body mention
    // the new binder, or renaming captures a free variable (martin_lof
    // derived `Id Nat (suc zero) zero`, the FOL preludes `P y → ∀ y P y`).
    .{
        .stem = "fail_martin_lof_lam_alpha_capture",
        .outcome = .{ .fail = error.DepViolation },
    },
    .{
        .stem = "fail_fol_all_alpha_capture",
        .outcome = .{ .fail = error.DepViolation },
    },
    // Capture-unfolding of a hidden-dummy def (task #138): the stated
    // formula spells out the unfolding with the dummy witness equal to a
    // def argument. MMB `UDummy` requires the witness to be disjoint from
    // every argument substitution, so the two sides are not def-equal and
    // the line must fail conclusion matching at compile time — the emitted
    // MMB would otherwise be rejected by the verifier (DepViolation).
    .{
        .stem = "fail_def_capture_unfold",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    // Same capture, reached through binder inference instead of a written
    // def application: the rule conclusion is the def app and the binder is
    // inferred from the stated unfolding. Inference may still pick the
    // captured binding; concrete conclusion validation must reject it.
    .{
        .stem = "fail_def_capture_unfold_infer",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{ .stem = "pass_def_acui_assoc", .outcome = .pass },
    .{
        .stem = "fail_def_unfold_then_rewrite",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{ .stem = "fail_nested_def_unfold_then_acui", .outcome = .pass },
    .{ .stem = "pass_def_unfold_then_rewrite_concl", .outcome = .pass },
    .{
        .stem = "pass_def_unfold_then_rewrite_concl_two_roots",
        .outcome = .pass,
    },
    .{
        .stem = "fail_def_unfold_then_rewrite_concl_no_vars",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{
        .stem = "fail_def_unfold_then_rewrite_concl_pool_exhausted",
        .outcome = .{ .fail = error.HiddenWitnessNoAvailableVar },
    },
    .{
        .stem = "fail_def_unfold_then_rewrite_concl_two_roots_one_var",
        .outcome = .{ .fail = error.HiddenWitnessNoAvailableVar },
    },
    .{ .stem = "pass_alleq_transparent_inference", .outcome = .pass },
    .{ .stem = "pass_alleq_surface_inference", .outcome = .pass },
    .{ .stem = "unsupported_epi_comp", .outcome = .pass },
    .{ .stem = "pass_epi_cancel_right", .outcome = .pass },
    .{ .stem = "pass_epi_mono_cancel_right", .outcome = .pass },
    .{ .stem = "pass_epi_comp_assign", .outcome = .pass },
    .{ .stem = "pass_def_unfold_then_rewrite_hyp", .outcome = .pass },
    .{ .stem = "pass_def_unfold_then_rewrite_view", .outcome = .pass },
    .{ .stem = "pass_def_unfold_then_rewrite_view_auto", .outcome = .pass },
    .{
        .stem = "pass_nested_transparent_view_infer",
        .outcome = .pass,
    },
    .{
        .stem = "pass_def_unfold_then_rewrite_recover",
        .outcome = .pass,
    },
    // The @recover alignment stopped at a depth of 32 counting both
    // descent and unfolding, so the folded line and the unfolded ref were
    // cut off at different points of a deep def chain (#620).
    .{ .stem = "pass_recover_deep_def_chain", .outcome = .pass },
    // The view's bound `p` reached the rule through its representative,
    // which folded the ref's `k1 o (a o x)` into an unrelated `rr a x` that
    // no substitution rewrite pushes through (#626).
    .{ .stem = "pass_recover_binding_keeps_redex", .outcome = .pass },
    // The same with a def that has a hidden dummy: the representative folded
    // the inner `A. y ((a o x) o y ~ y)` into an unrelated `dd (a o x)`.
    .{ .stem = "pass_recover_binding_keeps_redex_hidden_dummy", .outcome = .pass },
    .{ .stem = "pass_def_unfold_then_acui_concl", .outcome = .pass },
    .{ .stem = "pass_def_unfold_then_acui_hyp", .outcome = .pass },
    .{
        .stem = "pass_fold_intermediate_normalize_child",
        .outcome = .pass,
    },
    .{ .stem = "pass_fold_intermediate_acui_leaf", .outcome = .pass },
    .{ .stem = "pass_final_hidden_witness", .outcome = .pass },
    .{ .stem = "pass_hyp_hidden_witness", .outcome = .pass },
    .{ .stem = "pass_final_unfold_normal_form", .outcome = .pass },
    .{ .stem = "pass_convert_past_throwing_rung", .outcome = .pass },
    .{
        .stem = "pass_def_unfold_then_rewrite_abstract",
        .outcome = .pass,
    },
    .{
        .stem = "pass_def_unfold_then_rewrite_abstract_hyp",
        .outcome = .pass,
    },
    .{
        .stem = "pass_def_unfold_then_full_acui_concl",
        .outcome = .pass,
    },
    .{
        .stem = "pass_def_unfold_then_full_acui_hyp",
        .outcome = .pass,
    },
    .{
        .stem = "pass_def_unfold_then_full_acui_abstract",
        .outcome = .pass,
    },
    .{
        .stem = "pass_def_unfold_then_full_acui_abstract_hyp",
        .outcome = .pass,
    },
    .{ .stem = "pass_normalize", .outcome = .pass },
    .{ .stem = "pass_normalize_nested", .outcome = .pass },
    .{ .stem = "pass_normalize_identity", .outcome = .pass },
    .{ .stem = "pass_normalize_hyp", .outcome = .pass },
    .{ .stem = "pass_normalize_repeat_ref", .outcome = .pass },
    .{ .stem = "pass_normalize_noop", .outcome = .pass },
    .{ .stem = "pass_normalize_def_transport_concl", .outcome = .pass },
    .{ .stem = "hilbert", .outcome = .pass },
    .{ .stem = "hilbert_quant", .outcome = .pass },
    .{ .stem = "russell", .outcome = .pass },
    .{ .stem = "zermelo", .outcome = .pass },
    .{ .stem = "zermelo_hilbert", .outcome = .pass },
    .{ .stem = "pass_vars_order", .outcome = .pass },
    .{ .stem = "pass_view_basic", .outcome = .pass },
    .{ .stem = "pass_view_explicit", .outcome = .pass },
    .{ .stem = "pass_view_recover_phantom_repr", .outcome = .pass },
    .{ .stem = "pass_recover_basic", .outcome = .pass },
    .{ .stem = "pass_recover_bound_slot", .outcome = .pass },
    .{ .stem = "pass_abstract_basic", .outcome = .pass },
    .{ .stem = "pass_abstract_repeated", .outcome = .pass },
    .{ .stem = "pass_abstract_view_phantoms", .outcome = .pass },
    .{ .stem = "pass_abstract_explicit_target", .outcome = .pass },
    .{ .stem = "pass_abstract_chain_recover", .outcome = .pass },
    .{ .stem = "pass_abstract_normalize", .outcome = .pass },
    .{ .stem = "pass_abstract_pattern_dem", .outcome = .pass },
    .{ .stem = "pass_abstract_pattern_under_binder", .outcome = .pass },
    .{ .stem = "pass_abstract_pattern_acui", .outcome = .pass },
    .{ .stem = "pass_abstract_bound_name_plugs", .outcome = .pass },
    .{ .stem = "pass_abstract_plugs_meet_above_both", .outcome = .pass },
    .{ .stem = "pass_fresh_hole", .outcome = .pass },
    .{ .stem = "pass_fresh_explicit_override", .outcome = .pass },
    .{ .stem = "pass_fresh_reuse", .outcome = .pass },
    .{ .stem = "pass_fresh_inline", .outcome = .pass },
    .{ .stem = "pass_holes", .outcome = .pass },
    .{ .stem = "pass_hole_fallback", .outcome = .pass },
    .{ .stem = "pass_hole_normalize", .outcome = .pass },
    .{ .stem = "pass_hole_view", .outcome = .pass },
    .{ .stem = "pass_hole_recover", .outcome = .pass },
    .{ .stem = "pass_hole_recover_ctx", .outcome = .pass },
    .{ .stem = "pass_hole_view_recover_explicit", .outcome = .pass },
    .{ .stem = "pass_hole_view_recover_matrix", .outcome = .pass },
    // A @recover target read off the visible part of a holey line.
    .{ .stem = "pass_hole_view_recover_partial", .outcome = .pass },
    .{ .stem = "pass_hole_acui_min_ctx", .outcome = .pass },
    .{ .stem = "pass_hole_acui_disambiguate", .outcome = .pass },
    .{ .stem = "pass_hole_acui_ambiguous", .outcome = .pass },
    // A hole standing for whole members of a reordered ACUI context takes
    // the members the visible ones leave over.
    .{ .stem = "pass_hole_acui_frame", .outcome = .pass },
    .{ .stem = "pass_hole_acui_frame_multiset", .outcome = .pass },
    // Under idempotence a member holding a hole may be another copy of a
    // visible member, when nothing is left over for it.
    .{ .stem = "pass_hole_acui_open_repeat", .outcome = .pass },
    // `le_l`'s bound `k` is `x` on each line, wherever the line writes the
    // member that shows it, so no `@vars` name is picked for it.
    .{ .stem = "pass_hole_acui_reorder_bound", .outcome = .pass },
    // The visible parts may differ from the rule's conclusion by the order
    // of the context and by unfolding, both at once; not by a member.
    .{ .stem = "pass_hole_acui_reorder_unfold", .outcome = .pass },
    .{
        .stem = "fail_hole_acui_reorder_unfold",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    // Where copies count, each visible one takes a member of its own.
    .{ .stem = "pass_hole_acui_unfold_multiset", .outcome = .pass },
    .{
        .stem = "fail_hole_acui_unfold_multiset",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    // A context only a later line fixes, as a whole, while the line's own
    // rule leaves its members' split open; in either order of equations.
    .{ .stem = "pass_hole_forced_later_line", .outcome = .pass },
    .{ .stem = "pass_hole_final_reconcile", .outcome = .pass },
    .{ .stem = "pass_hole_semantic_match", .outcome = .pass },
    .{ .stem = "pass_hole_under_binder", .outcome = .pass },
    .{ .stem = "pass_hole_under_binder_irrel", .outcome = .pass },
    // A binder facing a subterm with a hole in it stays unbound; concrete
    // positions and cited premises still fix it, and the line's visible
    // structure is checked afterwards (the `fail_hole_nested_binder_*` pair).
    .{ .stem = "pass_hole_nested_binder", .outcome = .pass },
    // A hole inside an inline sub-proof's hint: the sub-proof gets a hint
    // with the hole in it (`fail_hole_child_hint_undetermined` when the proof
    // leaves the hole open).
    .{ .stem = "pass_hole_child_hint", .outcome = .pass },
    // A variable met twice under holes takes both visible parts.
    .{ .stem = "pass_hole_merged_faces", .outcome = .pass },
    .{ .stem = "pass_hole_line_hint_skeleton", .outcome = .pass },
    .{ .stem = "pass_hole_generic_ax_typing", .outcome = .pass },
    // On a holey line, the sibling refs to an inline sub-proof's left fix
    // the variables its hint needs.
    .{ .stem = "pass_hole_sibling_hint", .outcome = .pass },
    // On a concrete line, an inline sub-proof its refs and left siblings
    // cannot pin gets the part of its premise the line fixes.
    .{ .stem = "pass_concrete_goal_hint", .outcome = .pass },
    .{ .stem = "pass_concrete_goal_hint_ctx", .outcome = .pass },
    // A holey line or inline hint whose visible parts match the rule only
    // through a definition, with the hole beside it or under it
    // (`fail_hole_def_unfold_conflict` when a visible part disagrees).
    .{ .stem = "pass_hole_def_unfold", .outcome = .pass },
    .{ .stem = "pass_hole_abstract", .outcome = .pass },
    .{ .stem = "pass_hole_abstract_matrix", .outcome = .pass },
    .{ .stem = "pass_prawitz_holes", .outcome = .pass },
    .{ .stem = "pass_prawitz_holes_hard", .outcome = .pass },
    .{ .stem = "pass_prawitz_chained", .outcome = .pass },
    // Unannotated multiplicative `or_elim` whose generated minors carry a
    // conclusion-only disjunct — validated only via the context-holey inline
    // hint (`fillHoleyInlineHints`). Compile-path round-trip of the `nd_or_comm`
    // auto? suggestion. See docs/design_notes/nd_or_comm_validation_gap.
    .{ .stem = "pass_holey_or_elim", .outcome = .pass },
    // Nested relay minor (`eq_sym [red []]`): the relay has no
    // underdetermined binder of its own, but its child is pinnable only
    // through a hint the relay must receive and hand down (the recursive
    // `inlineMinorWantsHoleyHint` gate — the pratt `at_mp [l, feq_sym
    // [red_test []]]` shape).
    .{ .stem = "pass_hint_grandchild_relay", .outcome = .pass },
    // Multi-member ACUI context split under a sibling-forced rest binder
    // (`imp_elim [valid_elim [#1], l1]` over a 2-member context): the probe
    // must not commit a positional `(g , h)` spine match — the sibling pins
    // `h` to the whole bag and the residual `g` collapses to the unit. Also
    // locks the partial-explicit variant (`valid_elim (g := E) [...]`), which
    // used to conflict with the poisoned hint.
    .{ .stem = "pass_acui_split_sibling_hint", .outcome = .pass },
    // Sibling-conclusion hint refinement (`r_seq [r_step [#1], r_skip []]`, the
    // pratt `example_compose` shape): `r_seq`'s hypothesis-only binder `q` is
    // pinned by ref 0's *elaborated* conclusion, so the inline `r_skip []` gets a
    // fully concrete hint instead of a hole it cannot consume (`r_skip` reuses its
    // single binder in both the pre and the post). Lets the proof drop the
    // otherwise-required `r_skip (p := ...)` / `hoare_skip (p := ...)` binding.
    .{ .stem = "pass_sibling_conclusion_hint", .outcome = .pass },
    // The same refinement when the parent's conclusion hint and a sibling
    // disagree only up to ACUI: `raa` hands `not_elim` the hint
    // `emp , ~(a /\ b) |- bot`, the sibling `l1` has context `~(a /\ b)`, and
    // the conclusion-first fold rolls the sibling back. The sibling-first
    // retry still pins `a /\ b` for the inline `and_left` (the ND drinker's
    // `raa [not_elim [l0, ex_intro [l11]]]` shape). `additive_root` covers an
    // additive rule at the line's root (`not_left [and_left [#1]]` against a
    // one-member context), which needs the ACUI-aware fallback probe.
    .{ .stem = "pass_sibling_hint_acui_conclusion", .outcome = .pass },
    // Two context members can be `not_left`'s principal `~ a`; positional
    // replay claims the wrong one and starves the inline minor that needs it.
    // The checker retries with each competing member pinned, at the line root
    // (`principal_order`) and nested under `raa` (`nested_principal_order`).
    .{ .stem = "pass_acui_principal_order", .outcome = .pass },
    // Bags that differ only in member order, grouping and repeats, proved
    // equal by moving the members out of place, also once a member that
    // rewrites or holds a rearranged bag is normalized where it stands; a
    // unit member, written or rewritten to, goes through the normal forms.
    .{ .stem = "pass_acui_rearrangement", .outcome = .pass },
    // A 12-row truth tree whose every line restates its branch: sorting
    // each line's context overflowed the verifier's heap.
    .{ .stem = "pass_acui_long_context", .outcome = .pass },
    // Rearrangements that overflowed the verifier's heap: a 120-member
    // right-nested bag with two members swapped, one swap under 16
    // doublings of a shared subterm, and a 120-member bag against a rule
    // instance holding one member that rewrites.
    .{ .stem = "pass_acui_rearrangement_scale", .outcome = .pass },
    // A context under a term or def with no @congr is bound in the order
    // the line writes there, whatever order the other premises use.
    .{ .stem = "pass_acui_uncongruent_order", .outcome = .pass },
    // Bags whose members fold into definitions: inference must fold them
    // as the checker's normalizer does.
    .{ .stem = "pass_acui_absorption_engines", .outcome = .pass },
    // Two definitions with one body name the same member: a rule's bag
    // must match however the line's members fold into them.
    .{ .stem = "pass_acui_twin_defs_any_order", .outcome = .pass },
    // A rule's def member against a line's members in any order: matched
    // by position, `i1 a` takes the line's `i1 b` and binds wrongly.
    .{ .stem = "pass_acui_def_member_any_order", .outcome = .pass },
    // Two definitions with one body are one member of a set.
    .{ .stem = "pass_acui_idem_twin_defs_merge", .outcome = .pass },
    // A long context reversed: a conversion proof that saves only the
    // lines it reads back fits the verifier's heap.
    .{ .stem = "pass_acui_heap_reversal", .outcome = .pass },
    // An inline `imp_intro` with `g` given as `emp` and no usable hint: exact
    // replay cannot read `a` out of `emp , a` against the ref's one-member
    // context, so the implicit conclusion falls back to ACUI-aware inference.
    .{ .stem = "pass_acui_unit_context_member", .outcome = .pass },
    // The same gap on a concrete line: every context binder is given
    // (`g := emp`), so only an omitted member binder asks for the
    // structural solver.
    .{ .stem = "pass_acui_unit_context_line", .outcome = .pass },
    // A view that cannot read a line whose binders are all given does not
    // veto it: only the rule decides.
    .{ .stem = "pass_view_explicit_member", .outcome = .pass },
    .{
        .stem = "fail_hole_mm0_not_allowed",
        .outcome = .{ .fail = error.UnknownMathToken },
    },
    .{
        .stem = "fail_hole_unknown_sort",
        .outcome = .{ .fail = error.UnknownMathToken },
    },
    .{
        .stem = "fail_hole_sort_mismatch",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    .{
        .stem = "fail_hole_structure_mismatch",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    // Two holes standing for whole members of one ACUI context cannot be
    // filled out of order; a hole inside a member can.
    .{
        .stem = "fail_hole_acui_several_holes",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    .{ .stem = "pass_hole_acui_hole_in_member", .outcome = .pass },
    .{
        .stem = "fail_hole_acui_positional_wrong",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    // A rule binder facing a subterm with a hole below its head, on the
    // normalized path: it fixes nothing, so the line ends in a mismatch.
    .{
        .stem = "fail_hole_acui_nested_hole_binder",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    // An ACUI context with a hole in one member: no rule variable takes a
    // member by position, so `g` is undetermined in either member order.
    .{
        .stem = "fail_hole_acui_member_order",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_missing_binder",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_fresh_postfill",
        .outcome = .{ .fail = error.FreshNoAvailableVar },
    },
    .{
        .stem = "fail_hole_bound_arg",
        .outcome = .{ .fail = error.BoundnessMismatch },
    },
    .{
        .stem = "fail_hole_under_binder_sort_mismatch",
        .outcome = .{ .fail = error.SortMismatch },
    },
    .{
        .stem = "fail_hole_underdetermined_ctx",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_underdetermined_multi_ctx",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_underdetermined_wff",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_view_recover_missing_t",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_view_recover_ctx_missing_t",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    // The line's hole is hidden from its own check, and the pre-pass
    // solves it from the cited premises.
    .{ .stem = "pass_hole_abstract_hidden_target", .outcome = .pass },
    // A member stated beside a context hole lines up with the rule's
    // members only modulo order.
    .{ .stem = "pass_hole_acui_member_order", .outcome = .pass },
    // A forced shape shows nothing of a part under a `@rewrite` head that
    // still has open parts, for an anonymous hole and for a name.
    .{ .stem = "pass_hole_shape_open_rewrite", .outcome = .pass },
    .{
        .stem = "fail_hole_fallback_first_diag",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    .{
        .stem = "fail_hole_nested_binder_conflict",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    .{
        .stem = "fail_hole_nested_binder_missing",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_child_hint_undetermined",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_hole_def_unfold_conflict",
        .outcome = .{ .fail = error.HoleyInferenceMismatch },
    },
    .{
        .stem = "fail_hole_def_unfold_open",
        .outcome = .{ .fail = error.HoleyInferenceMismatch },
    },
    .{
        .stem = "fail_hole_def_unfold_rewrite",
        .outcome = .{ .fail = error.HoleConclusionMismatch },
    },
    .{ .stem = "tseitin", .outcome = .pass },
    .{ .stem = "robinson", .outcome = .pass },
    .{ .stem = "aristotle", .outcome = .pass },
    .{ .stem = "peirce", .outcome = .pass },
    .{ .stem = "gentzen", .outcome = .pass },
    .{ .stem = "pass_alpha_freshen", .outcome = .pass },
    .{
        .stem = "fail_alpha_freshen_opaque_theorem_arg",
        .outcome = .{ .fail = error.AlphaRewriteSearchFailed },
    },
    .{
        .stem = "fail_hole_alpha_freshen_opaque",
        .outcome = .{ .fail = error.AlphaRewriteSearchFailed },
    },
    // ex_elim eigenvariable condition: the side context h mentions the bound
    // variable FREE, so no alpha repair can apply and the (semantically
    // false) sequent must be rejected.
    .{
        .stem = "fail_ex_elim_eigenvariable",
        .outcome = .{ .fail = error.AlphaRewriteSearchFailed },
    },
    .{ .stem = "leibniz", .outcome = .pass },
    .{ .stem = "smullyan", .outcome = .pass },
    .{ .stem = "mac_lane", .outcome = .pass },
    .{ .stem = "mac_lane_pullback", .outcome = .pass },
    .{ .stem = "pass_mac_lane_holes", .outcome = .pass },
    .{ .stem = "pass_hole_view_recover_body", .outcome = .pass },
    .{ .stem = "mac_lane_unfold", .outcome = .pass },
    .{ .stem = "mac_lane_unfold_2", .outcome = .pass },
    .{ .stem = "mac_lane_unfold_3", .outcome = .pass },
    .{ .stem = "mac_lane_unfold_4", .outcome = .pass },
    .{ .stem = "pass_acui_remainder_overlap", .outcome = .pass },
    .{ .stem = "pass_acui_order_independent_overlap", .outcome = .pass },
    // A @view premise over an ACUI context reads its binders out of the
    // cited branch in any member order, not just the order it is written in.
    .{ .stem = "pass_view_acui_member_order", .outcome = .pass },
    .{
        .stem = "fail_view_acui_no_witness_row",
        .outcome = .{ .fail = error.RecoverHoleNotFound },
    },
    .{
        .stem = "fail_view_acui_wrong_instance_long_branch",
        .outcome = .{ .fail = error.RecoverHoleNotFound },
    },
    .{ .stem = "pass_recover_vacuous_instance", .outcome = .pass },
    .{
        .stem = "fail_recover_vacuous_dependent",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{ .stem = "pass_view_recover_bound_target", .outcome = .pass },
    .{
        .stem = "fail_view_recover_bound_target_no_instance",
        .outcome = .{ .fail = error.RecoverConflict },
    },
    .{ .stem = "pass_acui_repeated_explicit_item", .outcome = .pass },
    .{ .stem = "pass_acui_duplicate_binders_same_item", .outcome = .pass },
    .{ .stem = "pass_acui_repeated_joint_binder", .outcome = .pass },
    .{ .stem = "pass_acui_principal_remainder", .outcome = .pass },
    .{ .stem = "pass_acui_same_side_absorb", .outcome = .pass },
    .{ .stem = "pass_acui_same_side_absorb_commuted", .outcome = .pass },
    .{ .stem = "pass_acui_same_side_duplicate_def", .outcome = .pass },
    .{ .stem = "pass_acui_same_side_absorb_infer", .outcome = .pass },
    .{
        .stem = "pass_acui_existing_binder_idem_congruence",
        .outcome = .pass,
    },
    .{ .stem = "pass_acui_cross_side_absorb", .outcome = .pass },
    .{ .stem = "pass_acui_cross_side_cancel", .outcome = .pass },
    .{ .stem = "pass_acui_cross_side_cancel_then_absorb", .outcome = .pass },
    .{ .stem = "pass_acui_cross_side_structural_def_leftover", .outcome = .pass },
    .{ .stem = "pass_acui_def_opens_into_bag", .outcome = .pass },
    .{ .stem = "pass_acui_def_opens_binding_meet", .outcome = .pass },
    .{ .stem = "pass_acui_fragment_baseline", .outcome = .pass },
    .{ .stem = "pass_au_category", .outcome = .pass },
    .{
        .stem = "fail_au_right_unit_unsupported",
        .outcome = .{ .fail = error.UnifyMismatch },
    },
    .{ .stem = "pass_au_right_unit_direct", .outcome = .pass },
    .{ .stem = "pass_au_right_unit_reversed", .outcome = .pass },
    .{ .stem = "pass_acu_right_unit_via_comm", .outcome = .pass },
    .{
        .stem = "fail_au_ambiguous_right_unit",
        .outcome = .{ .fail = error.AmbiguousStructuralUnitRule },
    },
    .{
        .stem = "fail_au_conditional_right_unit",
        .outcome = .{ .fail = error.UnifyMismatch },
    },
    .{ .stem = "pass_au_right_unit_declared_late", .outcome = .pass },
    .{ .stem = "pass_au_order_sensitive", .outcome = .pass },
    .{ .stem = "fail_au_order_sensitive", .outcome = .{ .fail = error.UnifyMismatch } },
    .{ .stem = "pass_acu_multiplicity_sensitive", .outcome = .pass },
    .{ .stem = "fail_acu_multiplicity_sensitive", .outcome = .{ .fail = error.UnifyMismatch } },
    .{ .stem = "pass_aui_ordered_idempotent", .outcome = .pass },
    .{ .stem = "fail_aui_nonadjacent_idempotent", .outcome = .{ .fail = error.UnifyMismatch } },
    .{ .stem = "pass_au_multi_remainder_infer", .outcome = .pass },
    .{ .stem = "pass_acu_multi_remainder_infer", .outcome = .pass },
    .{ .stem = "pass_aui_multi_remainder_infer", .outcome = .pass },
    .{ .stem = "pass_acui_multi_remainder_infer", .outcome = .pass },
    .{ .stem = "pass_acui_transparent_ctx_reuse", .outcome = .pass },
    .{ .stem = "pass_acui_four_way_cut_stress", .outcome = .pass },
    .{
        .stem = "fail_acui_joint_cover_conflict",
        .outcome = .{ .fail = error.UnifyMismatch },
    },
    .{ .stem = "pass_acui_multi_remainder_ambiguous", .outcome = .pass },
    .{ .stem = "pass_acui_cover_product_ambiguous", .outcome = .pass },
    .{ .stem = "pass_acu_identical_members_ambiguous", .outcome = .pass },
    .{ .stem = "pass_acu_bound_split_linear", .outcome = .pass },
    .{ .stem = "pass_acu_def_member_split", .outcome = .pass },
    .{
        .stem = "fail_acui_multi_remainder_impossible",
        .outcome = .{ .fail = error.UnifyMismatch },
    },
    .{ .stem = "pass_struct_nd_imp_intro", .outcome = .pass },
    .{ .stem = "pass_struct_exchange_ctx", .outcome = .pass },
    .{
        .stem = "fail_struct_exchange_bad_B_dep",
        .outcome = .{ .fail = error.DepViolation },
    },
    .{ .stem = "pass_struct_nd_forall_elim", .outcome = .pass },
    .{ .stem = "pass_view_infer_ctx_raw", .outcome = .pass },
    // An inline minor under a @view rule takes its hint from the view premise
    // while the rule premise is blocked on the open witness.
    .{ .stem = "pass_view_inline_minor_hint", .outcome = .pass },
    // An inline minor's hint holds a hole for the parent's unknown witness;
    // the hole must constrain nothing, not stand in for a bound variable.
    .{ .stem = "pass_inline_hint_unknown_witness", .outcome = .pass },
    .{ .stem = "pass_view_materialized_nonderived", .outcome = .pass },
    .{ .stem = "pass_view_recover_free_hole_auto", .outcome = .pass },
    .{ .stem = "pass_view_recover_symbolic_hole", .outcome = .pass },
    .{ .stem = "pass_view_acui_joint_cover", .outcome = .pass },
    .{ .stem = "pass_struct_seq_forall_left", .outcome = .pass },
    .{ .stem = "prawitz", .outcome = .pass },
    .{ .stem = "barcan", .outcome = .pass },
    .{ .stem = "prior", .outcome = .pass },
    .{ .stem = "pnueli", .outcome = .pass },
    .{ .stem = "loeb", .outcome = .pass },
    .{ .stem = "barwise", .outcome = .pass },
    .{ .stem = "church", .outcome = .pass },
    .{ .stem = "pass_church_holes", .outcome = .pass },
    .{ .stem = "pass_church_holes_hard", .outcome = .pass },
    .{ .stem = "pass_holey_type_inference", .outcome = .pass },
    .{ .stem = "mltt_min", .outcome = .pass },
    .{ .stem = "mltt", .outcome = .pass },
    .{ .stem = "martin_lof", .outcome = .pass },
    .{ .stem = "martin_lof_regular", .outcome = .pass },
    .{ .stem = "peano", .outcome = .pass },
    .{ .stem = "euclid", .outcome = .pass },
    .{ .stem = "tait", .outcome = .pass },
    .{ .stem = "pratt", .outcome = .pass },
    .{ .stem = "hoare", .outcome = .pass },
    .{ .stem = "diaconescu", .outcome = .pass },
    .{ .stem = "herbrand", .outcome = .pass },
    .{ .stem = "pass_conversion_conditional", .outcome = .pass },
    .{ .stem = "girard", .outcome = .pass },
    .{ .stem = "reynolds", .outcome = .pass },
    .{ .stem = "cardano", .outcome = .pass },
    .{ .stem = "zach", .outcome = .pass },
    .{ .stem = "knaster", .outcome = .pass },
    .{ .stem = "lawvere", .outcome = .pass },
    .{ .stem = "pelletier", .outcome = .pass },
    // Lean0 11-09: a premise's open binder may depend on `x`, so no vacuity
    // rewrite fixes it before the conclusion does.
    .{ .stem = "pass_open_binder_vacuity", .outcome = .pass },
    // Lean0 11-09: a normalized comparison that runs out of dependency bits
    // for a def's unknown hidden dummies is no match yet, not an error.
    .{ .stem = "pass_view_def_many_hidden_dummies", .outcome = .pass },
    // Lean0 11-09: two numerals as nested defs with no common target are
    // compared once per pair of partial unfoldings, not once per path.
    .{ .stem = "pass_def_numerals_no_common_target", .outcome = .pass },
    // Lean0 11-09 (agent m1): a premise matched modulo rewrites before the
    // conclusion leaves no bindings when it fails, and starts its normalized
    // comparison from what the rest of the premise forces.
    .{ .stem = "pass_normalized_premise_forced_bindings", .outcome = .pass },
    // #662: the retried premise `[x/a] p` reads the eigenvariable `a` off
    // its normal form once the conclusion has fixed `x` and `p`.
    .{ .stem = "pass_deferred_premise_reads_eigenvariable", .outcome = .pass },
    // #662: the same rule beside a side context that the conclusion's
    // normal form leaves empty or gives several members.
    .{ .stem = "pass_deferred_premise_rest_context", .outcome = .pass },
    // Lean0 model-levels: a premise keeping a def application matches a
    // pattern holding the def's body, whose arguments the unfolding fixes.
    .{ .stem = "pass_def_premise_against_unfolded_pattern", .outcome = .pass },
    .{
        .stem = "fail_two_sort_eigen_smuggle",
        .outcome = .{ .fail = error.DepViolation },
    },
    // #216 battery: premise-side eigenvariable inference for two-premise
    // (∃-elimination shaped) rules. The witness appears only inside the
    // second premise's [x/u] p instance, so line-check inference must
    // recover it from a premise rather than the conclusion.
    .{ .stem = "pass_ex_elim_infer_witness", .outcome = .pass },
    .{ .stem = "pass_ex_elim_infer_split", .outcome = .pass },
    .{ .stem = "pass_ex_elim_infer_two_sort", .outcome = .pass },
    .{ .stem = "pass_ex_elim_infer_slack", .outcome = .pass },
    .{ .stem = "pass_ex_elim_infer_slack_atom", .outcome = .pass },
    .{ .stem = "pass_ex_elim_infer_slack_one_sort", .outcome = .pass },
    // Order variants: the assumed instance is listed FIRST in the second
    // premise's context, so a positional h , q split commits wrongly; the
    // split is resolved by trialing each candidate member transactionally.
    .{ .stem = "pass_ex_elim_infer_slack_order", .outcome = .pass },
    .{ .stem = "pass_ex_elim_infer_slack_atom_order", .outcome = .pass },
    // The rule discharges the premise rest binder (conclusion g , i ⊢ c),
    // so no conclusion reasoning can pick the split — only the recover
    // pattern separates the assumed instance from the ∀ side hypothesis.
    .{ .stem = "pass_ex_elim_infer_discharge", .outcome = .pass },
    // A recover-pattern conflict (R x x against R b c) must reject that
    // candidate only — the valid R b b member listed after it still wins.
    .{ .stem = "pass_ex_elim_infer_conflict_first", .outcome = .pass },
    // Residual-completion semantics for @acui subsets: a noncommutative
    // (AU) residual must keep the goal's member order, and a commutative
    // non-idempotent (ACU) residual subtracts as a multiset.
    .{ .stem = "pass_acui_residual_noncomm", .outcome = .pass },
    .{ .stem = "pass_acui_residual_multiset", .outcome = .pass },
    .{ .stem = "pass_view_open_shares_hint", .outcome = .pass },
    // The ∃E eigencondition must refuse an INFERRED eigenvariable exactly
    // as it refuses an explicit one.
    .{
        .stem = "fail_two_sort_ex_elim_smuggle",
        .outcome = .{ .fail = error.DepViolation },
    },
    .{
        .stem = "fail_missing_binding",
        .outcome = .{ .fail = error.MissingBinderAssignment },
    },
    .{
        .stem = "fail_def_unfold_mismatch",
        .outcome = .{ .fail = error.HypothesisMismatch },
    },
    // Every binder is given, so the rule, not its view, rejects the line.
    .{
        .stem = "fail_def_view_mismatch",
        .outcome = .{ .fail = error.HypothesisMismatch },
    },
    .{
        .stem = "pass_def_infer_ambiguous",
        .outcome = .pass,
    },
    .{
        .stem = "fail_def_hidden_dummy_all_elim_ctx_uncovered",
        .outcome = .{ .fail = error.UnifyMismatch },
    },
    .{
        .stem = "fail_def_hidden_dummy_all_elim_ctx_no_vars",
        .outcome = .{ .fail = error.UnresolvedDummyWitness },
    },
    .{
        .stem = "fail_def_hidden_dummy_all_elim_ctx_pool_exhausted",
        .outcome = .{ .fail = error.HiddenWitnessNoAvailableVar },
    },
    .{
        .stem = "fail_acui_same_side_uncovered",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{
        .stem = "fail_acui_same_side_leftover_def",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{
        .stem = "fail_acui_opened_def_folds_back",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{
        .stem = "fail_acui_cross_side_uncovered",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{ .stem = "fail_acui_cross_side_leftover_def", .outcome = .pass },
    .{ .stem = "pass_def_hidden_dummy_ax", .outcome = .pass },
    .{
        .stem = "fail_infer_mismatch",
        // All binders infer from the stated conclusion (a := b, b := a), so
        // inference completes and theorem application reports the bad
        // reference as a hypothesis mismatch rather than an inference error.
        .outcome = .{ .fail = error.HypothesisMismatch },
    },
    .{
        .stem = "fail_hyp_mismatch",
        .outcome = .{ .fail = error.HypothesisMismatch },
    },
    .{
        .stem = "fail_duplicate_label",
        .outcome = .{ .fail = error.DuplicateLabel },
    },
    .{
        .stem = "fail_boundness",
        .outcome = .{ .fail = error.BoundnessMismatch },
    },
    .{
        .stem = "fail_statement_boundness",
        .outcome = .{ .fail = error.BoundnessMismatch },
    },
    .{
        .stem = "fail_view_boundness",
        .outcome = .{ .fail = error.BoundnessMismatch },
    },
    // One case per @view/@recover rejection a user can reach. The view
    // match failures (conclusion, hypothesis, binding conflict) are not
    // here: a view that does not match falls back to plain inference, so
    // the line reports the rule's own mismatch instead.
    .{
        .stem = "fail_view_duplicate",
        .outcome = .{ .fail = error.DuplicateViewAnnotation },
    },
    .{
        .stem = "fail_view_hyp_count",
        .outcome = .{ .fail = error.ViewHypCountMismatch },
    },
    .{
        .stem = "fail_view_invalid",
        .outcome = .{ .fail = error.InvalidViewAnnotation },
    },
    .{
        .stem = "fail_recover_without_view",
        .outcome = .{ .fail = error.RecoverWithoutView },
    },
    .{
        .stem = "fail_recover_invalid",
        .outcome = .{ .fail = error.InvalidRecoverAnnotation },
    },
    .{
        .stem = "fail_recover_unknown_binder",
        .outcome = .{ .fail = error.UnknownRecoverBinder },
    },
    .{
        .stem = "fail_recover_target_not_rule_binder",
        .outcome = .{ .fail = error.RecoverTargetNotRuleBinder },
    },
    .{
        .stem = "fail_recover_sort_mismatch",
        .outcome = .{ .fail = error.RecoverSortMismatch },
    },
    .{
        .stem = "fail_recover_conflict",
        .outcome = .{ .fail = error.RecoverConflict },
    },
    .{
        .stem = "fail_recover_hole_not_found",
        .outcome = .{ .fail = error.RecoverHoleNotFound },
    },
    .{
        .stem = "fail_unknown_label",
        .outcome = .{ .fail = error.UnknownLabel },
    },
    .{
        .stem = "fail_normalize_mismatch",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{
        .stem = "fail_abstract_no_occurrence",
        .outcome = .{ .fail = error.AbstractNoPlugOccurrence },
    },
    .{
        .stem = "fail_abstract_structure_mismatch",
        .outcome = .{ .fail = error.AbstractStructureMismatch },
    },
    .{
        .stem = "fail_abstract_sort_mismatch",
        .outcome = .{ .fail = error.AbstractPlugSortMismatch },
    },
    .{
        .stem = "fail_abstract_conflict",
        .outcome = .{ .fail = error.AbstractConflict },
    },
    .{
        .stem = "fail_abstract_unknown_binder",
        .outcome = .{ .fail = error.UnknownAbstractBinder },
    },
    .{
        .stem = "fail_abstract_without_view",
        .outcome = .{ .fail = error.AbstractWithoutView },
    },
    // An @acui annotation naming a law no statement declares (`ctx_comm`).
    .{
        .stem = "fail_acui_undeclared_law",
        .outcome = .{ .fail = error.UndeclaredAnnotationLaw },
    },
    .{
        .stem = "fail_abstract_pattern_conflict",
        .outcome = .{ .fail = error.AbstractPatternConflict },
    },
    .{
        .stem = "fail_abstract_pattern_no_site",
        .outcome = .{ .fail = error.AbstractPatternNoSite },
    },
    .{
        .stem = "fail_abstract_pattern_unknown_binder",
        .outcome = .{ .fail = error.UnknownAbstractBinder },
    },
    .{
        .stem = "fail_abstract_pattern_sort_mismatch",
        .outcome = .{ .fail = error.AbstractPlugSortMismatch },
    },
    .{
        .stem = "fail_abstract_bound_name_partial",
        .outcome = .{ .fail = error.DepViolation },
    },
    .{
        .stem = "fail_fresh_unknown_binder",
        .outcome = .{ .fail = error.UnknownFreshBinder },
    },
    .{
        .stem = "fail_fresh_duplicate",
        .outcome = .{ .fail = error.DuplicateFreshBinder },
    },
    .{
        .stem = "fail_fresh_nonbound_binder",
        .outcome = .{ .fail = error.FreshRequiresBoundBinder },
    },
    .{
        .stem = "fail_fresh_sort_restriction",
        .outcome = .{ .fail = error.FreshFreeSort },
    },
    .{
        .stem = "fail_fresh_exhausted",
        .outcome = .{ .fail = error.FreshNoAvailableVar },
    },
    .{
        .stem = "fail_fresh_inline_goal_var",
        .outcome = .{ .fail = error.HypothesisMismatch },
    },
    .{
        .stem = "fail_var_conclusion_mismatch",
        .outcome = .{ .fail = error.ConclusionMismatch },
    },
    .{ .stem = "pass_comment_trailing", .outcome = .pass },
    .{ .stem = "pass_comment_standalone", .outcome = .pass },
    .{ .stem = "pass_comment_only_lines", .outcome = .pass },
    .{ .stem = "pass_vars_basic", .outcome = .pass },
    .{ .stem = "pass_vars_unicode", .outcome = .pass },
    .{ .stem = "pass_vars_lazy", .outcome = .pass },
    .{ .stem = "pass_vars_tab_ws", .outcome = .pass },
    .{
        .stem = "fail_vars_duplicate_token",
        .outcome = .{ .fail = error.DuplicateVarsToken },
    },
    .{
        .stem = "fail_vars_collision",
        .outcome = .{ .fail = error.VarsTokenCollision },
    },
    .{
        .stem = "fail_vars_later_collision",
        .outcome = .{ .fail = error.VarsTokenCollision },
    },
    .{
        .stem = "fail_vars_invalid_annotation",
        .outcome = .{ .fail = error.InvalidVarsAnnotation },
    },
    .{
        .stem = "fail_vars_strict_sort",
        .outcome = .{ .fail = error.VarsStrictSort },
    },
    .{
        .stem = "fail_vars_free_sort",
        .outcome = .{ .fail = error.VarsFreeSort },
    },
    .{
        .stem = "fail_sort_strict_bound_binder",
        .outcome = .{ .fail = error.BoundVarInStrictSort },
    },
    .{
        .stem = "fail_sort_strict_dummy",
        .outcome = .{ .fail = error.BoundVarInStrictSort },
    },
    .{
        .stem = "fail_sort_free_dummy",
        .outcome = .{ .fail = error.DummyInFreeSort },
    },
    .{
        .stem = "fail_sort_pure_term",
        .outcome = .{ .fail = error.TermInPureSort },
    },
    .{ .stem = "pass_sorry_line", .outcome = .sorry },
    .{ .stem = "pass_tactic_call", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_tactic_call_unknown", .outcome = .pass, .calls_tactics = true },
    // Tactics the theory defines in Lua.
    .{ .stem = "pass_lua_nat", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_prop", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_vcg", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_side", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_simp", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_induct", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_typ", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_fo", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_ring", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_cc", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "pass_lua_import", .outcome = .pass, .calls_tactics = true },
    .{ .stem = "fail_lua_script", .outcome = .{ .fail = error.ScriptError }, .calls_tactics = true },
    // A tactic is not for the proofs of the theories its own imports.
    .{ .stem = "fail_lua_later", .outcome = .{ .fail = error.UnknownTactic }, .calls_tactics = true },
    .{ .stem = "fail_tactic_call_miss", .outcome = .{ .fail = error.TacticFailed }, .calls_tactics = true },
    .{ .stem = "fail_tactic_call_beside_unknown_label", .outcome = .{ .fail = error.UnknownLabel }, .calls_tactics = true },
    .{ .stem = "fail_tactic_call_beside_missing_reference", .outcome = .{ .fail = error.RefCountMismatch }, .calls_tactics = true },
    .{ .stem = "fail_tactic_call_unknown", .outcome = .{ .fail = error.UnknownTactic }, .calls_tactics = true },
    .{ .stem = "fail_tactic_call_arguments", .outcome = .{ .fail = error.TacticArguments }, .calls_tactics = true },
    .{ .stem = "fail_tactic_call_parameter", .outcome = .{ .fail = error.TacticParameter }, .calls_tactics = true },
    .{
        .stem = "fail_sorry_line_arguments",
        .outcome = .{ .fail = error.SorryLineArguments },
    },
    .{
        .stem = "fail_sorry_inline",
        .outcome = .{ .fail = error.UnexpectedCharacter },
    },
    .{
        .stem = "fail_open_goal",
        .outcome = .{ .fail = error.OpenGoal },
    },
    .{
        .stem = "fail_open_goal_bindings",
        .outcome = .{ .fail = error.OpenGoalBindings },
    },
    // Named unknowns (`@unknown`, docs/holes.md). A line uses the value
    // an earlier line filled a name with.
    .{ .stem = "pass_unknown_forward", .outcome = .pass },
    // The pre-pass: a name fixed only by a later line (a statement fixed by
    // its use; three of the four lines of the Hilbert `p → p`).
    .{ .stem = "pass_unknown_fixed_by_use", .outcome = .pass },
    // An assumption's formula fixed by the `imp_intro` that discharges it.
    .{ .stem = "pass_unknown_discharge", .outcome = .pass },
    // Names inside `@acui` contexts, under each law: weakening, `and_l`
    // with one name, a context-sorted name; two names a symmetric split
    // leaves open are left to the walk (`andl2`).
    .{ .stem = "pass_hole_bag_def_hidden", .outcome = .pass },
    .{ .stem = "pass_unknown_bag_set", .outcome = .pass },
    .{ .stem = "pass_unknown_fallback_def_hidden", .outcome = .pass },
    .{ .stem = "pass_unknown_bag_multiset", .outcome = .pass },
    .{ .stem = "pass_unknown_bag_sequence", .outcome = .pass },
    // A unit no unit law removes is a member (`G , emp` stays); one unit
    // laws remove is kept in a rest's value as the closed side writes it.
    .{ .stem = "pass_unknown_bag_left_unit", .outcome = .pass },
    .{ .stem = "pass_unknown_bag_unit_law", .outcome = .pass },
    // Names in explicit bindings: a binding fills a name a later line
    // uses (`t`), and a name fixed only through a binding's equation in
    // the pre-pass (`u`).
    .{ .stem = "pass_unknown_binding", .outcome = .pass },
    // The IPM wire: each `imp_intro` names the assumption it discharges.
    .{ .stem = "pass_unknown_binding_discharge", .outcome = .pass },
    // A binding written with holes that the binder's value does not fit,
    // and one that fills a name differently from its line's statement.
    .{ .stem = "fail_unknown_binding_mismatch", .outcome = .{ .fail = error.HoleyBindingMismatch } },
    // The binding and the statement give `?x` values that clash on l1
    // alone: l1's own equations are left out, the conclusion fixes `?x`,
    // and l1 fails its own check with that value.
    .{ .stem = "fail_unknown_binding_conflict", .outcome = .{ .fail = error.HypothesisMismatch } },
    // One name filled with two values on one line.
    .{ .stem = "fail_unknown_conflict", .outcome = .{ .fail = error.NamedUnknownConflict } },
    // The occurrences of a name in one ACUI context take one value
    // wherever the line puts them, also once a later line fixes a sibling
    // name; a line that would need two values is a conflict, and a pairing
    // search that cannot finish stops at its limit.
    .{ .stem = "pass_unknown_bag_same_line", .outcome = .pass },
    .{ .stem = "fail_unknown_bag_same_line_conflict", .outcome = .{ .fail = error.NamedUnknownConflict } },
    // A bag equation that keeps waiting pairs its decided member with a
    // definition whenever it is tried, minting the definition's hidden
    // variable anew; it is tried again only once a variable it waits on is
    // bound, so the pre-pass stops (it once ran without end).
    .{ .stem = "fail_unknown_bag_def_waits", .outcome = .{ .fail = error.HoleConclusionMismatch } },
    // A name's forced shape is written into its line; the line binds the
    // whole name (the conflict comes from its full value, not the shape).
    .{ .stem = "pass_unknown_partial_shape", .outcome = .pass },
    // A context shape whose open parts would be several holes is written
    // with one, or not at all when nothing else is left.
    .{ .stem = "pass_unknown_context_shape", .outcome = .pass },
    .{ .stem = "pass_unknown_view_rule", .outcome = .pass },
    .{ .stem = "pass_unknown_rewrite", .outcome = .pass },
    .{ .stem = "pass_unknown_rewrite_binder", .outcome = .pass },
    .{ .stem = "fail_unknown_rewrite_vacuous", .outcome = .{ .fail = error.UnifyMismatch } },
    .{ .stem = "pass_unknown_def_unfold", .outcome = .pass },
    .{ .stem = "fail_unknown_def_ignored_arg", .outcome = .{ .fail = error.MissingBinderAssignment } },
    .{ .stem = "fail_unknown_partial_shape_conflict", .outcome = .{ .fail = error.RecoverConflict } },
    .{ .stem = "fail_unknown_pairing_limit", .outcome = .{ .fail = error.NamedUnknownPairingLimit } },
    // Equations that clash solve nothing; the walk reports the mismatch.
    .{ .stem = "fail_unknown_later_clash", .outcome = .{ .fail = error.ConclusionMismatch } },
    // The lines before the one by which the lines clash agree, and are
    // checked with what they force: `?h` is `p` by l2, so l1 and l2 check
    // and l3, which needs `q`, is the line that fails.
    .{ .stem = "fail_unknown_clash_line_blamed", .outcome = .{ .fail = error.UnifyMismatch } },
    // A wrong line that no hole reaches (it holds none and cites no line
    // that does) takes no part in the pre-pass: its error is its own, and
    // the names are still solved.
    .{ .stem = "fail_unknown_unrelated_line", .outcome = .{ .fail = error.ExpectedTermApp } },
    // A `@fallback` line: when one rule of the chain is left that can
    // check, its equations are committed (also inline, and when another
    // rule's premise count rules it out); with several, only the values
    // they all agree on are; an open choice leaves its name unsolved.
    .{ .stem = "pass_unknown_fallback_choice", .outcome = .pass },
    .{ .stem = "pass_unknown_fallback_agree", .outcome = .pass },
    .{ .stem = "fail_unknown_fallback_ambiguous", .outcome = .{ .fail = error.MissingBinderAssignment } },
    // A prefix an earlier token starts with, and a token a later
    // declaration starts with the prefix.
    .{ .stem = "fail_unknown_prefix_collision", .outcome = .{ .fail = error.UnknownPrefixCollision } },
    .{ .stem = "fail_unknown_token_collision", .outcome = .{ .fail = error.HoleTokenNameCollision } },
    // A delimiter or notation token declared after the prefix.
    .{ .stem = "fail_unknown_delimiter_after", .outcome = .{ .fail = error.UnknownPrefixCollision } },
    .{ .stem = "fail_unknown_prefix_token_after", .outcome = .{ .fail = error.HoleTokenNameCollision } },
    // A definition leaf may stand for several members: the bag waits, and
    // the walk reports the binder it cannot fix (no `?Γa := emp`).
    .{ .stem = "pass_unknown_bag_def", .outcome = .pass },
    // A token that is itself a prefix names nothing.
    .{ .stem = "fail_unknown_bare_prefix", .outcome = .{ .fail = error.UnknownMathToken } },
};

const readProofCase = mm0.readProofCase;

fn loadProofCase(
    arena: std.mem.Allocator,
    stem: []const u8,
    failure: *?mm0.Imports.LoadFailure,
) !mm0.Imports.LoadedPair {
    const mm0_path = try std.fmt.allocPrint(
        arena,
        "tests/proof_cases/{s}.mm0",
        .{stem},
    );
    const proof_path = try std.fmt.allocPrint(
        arena,
        "tests/proof_cases/{s}." ++ proof_case_ext,
        .{stem},
    );
    return mm0.Imports.loadPair(std.testing.io, arena, mm0_path, proof_path, failure);
}

const mm0c_cache_dir = ".zig-cache-local/mm0c-test";

fn mm0cExists() bool {
    const result = std.process.run(std.testing.allocator, std.testing.io, .{
        .argv = &.{"mm0-c"},
        .stdout_limit = .limited(8 * 1024),
        .stderr_limit = .limited(8 * 1024),
    }) catch return false;
    std.testing.allocator.free(result.stdout);
    std.testing.allocator.free(result.stderr);
    // mm0-c with no args prints usage and exits 1
    return switch (result.term) {
        .exited => true,
        else => false,
    };
}

fn verifyWithMm0c(
    mm0_src: []const u8,
    mmb: []const u8,
    stem: []const u8,
    expected_code: u8,
) !void {
    const io = std.testing.io;
    const cwd = std.Io.Dir.cwd();
    var path_buf: [256]u8 = undefined;
    const mmb_path = std.fmt.bufPrint(&path_buf, mm0c_cache_dir ++ "/{s}.mmb", .{stem}) catch mm0c_cache_dir ++ "/out.mmb";
    cwd.createDirPath(io, mm0c_cache_dir) catch |err| {
        std.debug.print("FAIL (mm0-c) could not create cache dir: {}\n", .{err});
        return err;
    };
    cwd.writeFile(io, .{ .sub_path = mmb_path, .data = mmb }) catch |err| {
        std.debug.print("FAIL (mm0-c) could not write temp mmb: {}\n", .{err});
        return err;
    };
    defer cwd.deleteFile(io, mmb_path) catch {};

    var child = std.process.spawn(io, .{
        .argv = &.{ "mm0-c", mmb_path },
        .stdin = .pipe,
        .stdout = .ignore,
        .stderr = .pipe,
    }) catch |err| {
        std.debug.print("FAIL (mm0-c) could not spawn: {}\n", .{err});
        return err;
    };
    defer child.kill(io);

    child.stdin.?.writeStreamingAll(io, mm0_src) catch {};
    child.stdin.?.close(io);
    child.stdin = null;

    // Read stderr before wait to avoid pipe buffer deadlock
    var stderr_buf: [4096]u8 = undefined;
    var read_buf: [512]u8 = undefined;
    var stderr_reader = child.stderr.?.reader(io, &read_buf);
    const stderr_len = stderr_reader.interface.readSliceShort(&stderr_buf) catch 0;
    const stderr = stderr_buf[0..stderr_len];

    const term = child.wait(io) catch |err| {
        std.debug.print("FAIL (mm0-c) wait failed: {}\n", .{err});
        return err;
    };

    switch (term) {
        .exited => |code| {
            if (code != expected_code) {
                std.debug.print("FAIL (mm0-c) exit code {d}, expected {d}\n{s}\n", .{ code, expected_code, stderr });
                return error.Mm0cVerificationFailed;
            }
        },
        else => {
            std.debug.print("FAIL (mm0-c) abnormal termination\n", .{});
            return error.Mm0cVerificationFailed;
        },
    }
}

/// The LSP path's verdict on a case: the error `analyze` returns, else
/// its first primary diagnostic, else null. It must agree with compile:
/// a case the editor shows clean must compile, and a case compile rejects
/// must show the same error.
fn analyzeError(
    allocator: std.mem.Allocator,
    pair: mm0.Imports.LoadedPair,
    tactics: *const mm0.CompilerSupport.Search.tactic.Registry,
) !?anyerror {
    var compiler = Compiler.initWithProof(
        allocator,
        pair.mm0.text,
        pair.proof.?.text,
    );
    compiler.tactics = tactics;
    compiler.diagnostics.setMapping(.mm0, pair.mm0_mapping);
    compiler.diagnostics.setMapping(.proof, pair.proof_mapping);
    compiler.analyze() catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return @as(?anyerror, err);
    };
    const diags = compiler.primaryDiagnostics();
    if (diags.len == 0) return null;
    return @as(?anyerror, diags[0].err);
}

test "non-pass proof case metadata stays in sync" {
    var known_fail_count: usize = 0;
    var unsupported_count: usize = 0;

    for (proof_cases) |case| {
        switch (case.outcome) {
            .known_fail => {
                known_fail_count += 1;
                try std.testing.expect(knownFailReason(case.stem) != null);
                try std.testing.expect(unsupportedReason(case.stem) == null);
            },
            .unsupported => {
                unsupported_count += 1;
                try std.testing.expect(unsupportedReason(case.stem) != null);
                try std.testing.expect(knownFailReason(case.stem) == null);
            },
            else => {
                try std.testing.expect(knownFailReason(case.stem) == null);
                try std.testing.expect(unsupportedReason(case.stem) == null);
            },
        }
    }

    try std.testing.expectEqual(
        known_proof_case_failures.len,
        known_fail_count,
    );
    try std.testing.expectEqual(
        unsupported_proof_cases.len,
        unsupported_count,
    );

    for (known_proof_case_failures, 0..) |entry, idx| {
        for (known_proof_case_failures[idx + 1 ..]) |other| {
            try std.testing.expect(!std.mem.eql(u8, entry.stem, other.stem));
        }
    }
    for (unsupported_proof_cases, 0..) |entry, idx| {
        for (unsupported_proof_cases[idx + 1 ..]) |other| {
            try std.testing.expect(!std.mem.eql(u8, entry.stem, other.stem));
        }
    }
    for (known_proof_case_failures) |entry| {
        try std.testing.expect(unsupportedReason(entry.stem) == null);
    }
    for (unsupported_proof_cases) |entry| {
        try std.testing.expect(knownFailReason(entry.stem) == null);
    }
}

test "web demo fixtures are single files" {
    // The demo page reads each fixture's text as is; it does not join
    // `import`s or `include`s.
    const allocator = std.testing.allocator;
    for (web_demo_fixtures.fixtures) |fixture| {
        const mm0_src = try mm0.readProofCase(allocator, fixture.name, "mm0");
        defer allocator.free(mm0_src);
        const proof_src = try mm0.readProofCase(allocator, fixture.name, "auf");
        defer allocator.free(proof_src);
        if (mm0.Imports.hasImports(mm0_src, .mm0) or
            mm0.Imports.hasImports(proof_src, .auf))
        {
            std.debug.print("web demo fixture {s} imports another file\n", .{fixture.name});
            return error.WebDemoFixtureNotSingleFile;
        }
    }
}

/// `-Dtest-filter` keeps this loop's test in every filtered build (build.zig's
/// `proof_case_loop_test`), so the loop narrows to the fixtures the filter
/// names, or runs them all when the filter names the loop's test itself.
fn matchesTestFilter(stem: []const u8) bool {
    if (test_filters.len == 0) return true;
    for (test_filters) |needle| {
        if (std.mem.indexOf(u8, stem, needle) != null or
            std.mem.indexOf(u8, proof_case_loop_test, needle) != null) return true;
    }
    return false;
}

test "compiler proof cases from files" {
    const allocator = std.testing.allocator;
    const have_mm0c = mm0cExists();

    var failure_count: usize = 0;
    var failed_cases: [proof_cases.len][]const u8 = undefined;

    for (proof_cases) |case| {
        if (!matchesTestFilter(case.stem)) continue;
        if (case.calls_tactics and !(Tactics.has("search") and Tactics.has("conversion") and Tactics.has("lua"))) continue;
        // A case's `.mm0` may import other files (under `lib/`); the join
        // is what the compiler, the verifier, and mm0-c all see.
        var case_arena = std.heap.ArenaAllocator.init(allocator);
        defer case_arena.deinit();
        var load_failure: ?mm0.Imports.LoadFailure = null;
        const pair = loadProofCase(
            case_arena.allocator(),
            case.stem,
            &load_failure,
        ) catch |err| {
            switch (case.outcome) {
                .fail => |expected_err| if (err == expected_err) continue,
                else => {},
            }
            std.debug.print("FAIL (load) case={s} err={}\n", .{ case.stem, err });
            failed_cases[failure_count] = case.stem;
            failure_count += 1;
            continue;
        };
        const mm0_src = pair.mm0.text;
        const proof_src = pair.proof.?.text;
        const tactics = try Tactics.ofTheory(case_arena.allocator(), pair.scripts);
        if (tactics.problem) |problem| {
            if (case.outcome == .fail and case.outcome.fail == error.ScriptError) continue;
            std.debug.print("FAIL (script) case={s} {s}\n", .{ case.stem, problem.message });
            failed_cases[failure_count] = case.stem;
            failure_count += 1;
            continue;
        }

        const expected_analyze: ?anyerror = switch (case.outcome) {
            .fail => |expected_err| expected_err,
            else => null,
        };
        if (case.outcome != .known_fail and case.outcome != .unsupported) {
            const actual = try analyzeError(allocator, pair, &tactics.registry);
            // Unwrapped by hand: `!=` on two `?anyerror` reports equal
            // payloads as different in Debug builds (Zig 0.15.2).
            const agrees = if (actual) |a|
                expected_analyze != null and a == expected_analyze.?
            else
                expected_analyze == null;
            if (!agrees) {
                std.debug.print(
                    "FAIL (analyze drift) case={s}: analyze reports {?}, compile expects {?}\n",
                    .{ case.stem, actual, expected_analyze },
                );
                failed_cases[failure_count] = case.stem;
                failure_count += 1;
                continue;
            }
        }

        var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
        compiler.tactics = &tactics.registry;
        compiler.diagnostics.setMapping(.mm0, pair.mm0_mapping);
        compiler.diagnostics.setMapping(.proof, pair.proof_mapping);
        switch (case.outcome) {
            .pass => {
                const mmb = compiler.compileMmb(allocator) catch |err| {
                    std.debug.print("FAIL (compile) case={s} err={}\n", .{ case.stem, err });
                    if (compiler.diagnostics.last_diagnostic) |diag| {
                        std.debug.print(
                            "  diag: kind={} theorem={s} line={s} rule={s}\n",
                            .{
                                diag.kind,
                                diag.theorem_name orelse "?",
                                diag.line_label orelse "?",
                                diag.rule_name orelse "?",
                            },
                        );
                    }
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                    continue;
                };
                defer allocator.free(mmb);
                mm0.verifyPair(allocator, mm0_src, mmb) catch |err| {
                    std.debug.print("FAIL (verify) case={s} err={}\n", .{ case.stem, err });
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                    continue;
                };
                if (have_mm0c) {
                    verifyWithMm0c(mm0_src, mmb, case.stem, 0) catch {
                        std.debug.print("FAIL (mm0-c) case={s}\n", .{case.stem});
                        failed_cases[failure_count] = case.stem;
                        failure_count += 1;
                        continue;
                    };
                }
            },
            .sorry => {
                const mmb = compiler.compileMmb(allocator) catch |err| {
                    std.debug.print("FAIL (compile) case={s} err={}\n", .{ case.stem, err });
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                    continue;
                };
                defer allocator.free(mmb);
                var sorry_warnings: usize = 0;
                for (compiler.diagnostics.warningDiagnostics()) |diag| {
                    if (diag.err == error.SorryLine) sorry_warnings += 1;
                }
                if (sorry_warnings == 0) {
                    std.debug.print("FAIL (no sorry warning) case={s}\n", .{case.stem});
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                    continue;
                }
                // Every other step must verify: the only complaint the
                // kernel may have is the admitted statements, one per
                // sorry'd line, reported once the stream ends.
                var session = try mm0.VerificationSession.init(allocator, mm0_src, mmb);
                defer session.deinit();
                if (session.verify()) |_| {
                    std.debug.print("FAIL (verified despite sorry) case={s}\n", .{case.stem});
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                    continue;
                } else |verify_err| if (verify_err != error.SorryUsed or
                    session.verifier.sorry_count != sorry_warnings)
                {
                    std.debug.print("FAIL (verify) case={s} err={} sorry_count={d}\n", .{ case.stem, verify_err, session.verifier.sorry_count });
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                    continue;
                }
                if (have_mm0c) {
                    verifyWithMm0c(mm0_src, mmb, case.stem, 3) catch {
                        std.debug.print("FAIL (mm0-c) case={s}\n", .{case.stem});
                        failed_cases[failure_count] = case.stem;
                        failure_count += 1;
                        continue;
                    };
                }
            },
            .fail => |expected_err| {
                if (compiler.compileMmb(allocator)) |mmb| {
                    defer allocator.free(mmb);
                    // The compiler accepted a case that must fail. If the
                    // verifier then rejects the output, that is not a
                    // diagnostic — it is the compiler emitting invalid MMB
                    // (the task #138 class of bug), and it must surface as
                    // its own failure mode rather than hide behind an
                    // error-code match.
                    if (mm0.verifyPair(allocator, mm0_src, mmb)) |_| {
                        std.debug.print(
                            "FAIL (expected {}) case={s}: compiled and verified\n",
                            .{ expected_err, case.stem },
                        );
                    } else |verify_err| {
                        std.debug.print(
                            "FAIL (emission gap) case={s}: compile passed but the verifier rejected the output with {} (expected compile-time {})\n",
                            .{ case.stem, verify_err, expected_err },
                        );
                    }
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                } else |actual_err| {
                    if (actual_err != expected_err) {
                        std.debug.print(
                            "FAIL (wrong error) case={s}: expected {}, got {}\n",
                            .{ case.stem, expected_err, actual_err },
                        );
                        failed_cases[failure_count] = case.stem;
                        failure_count += 1;
                    }
                }
            },
            .known_fail => {
                if (compiler.compileMmb(allocator)) |mmb| {
                    allocator.free(mmb);
                    std.debug.print(
                        "XPASS (known_fail) case={s}: {s}\n",
                        .{
                            case.stem,
                            knownFailReason(case.stem) orelse "missing reason",
                        },
                    );
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                } else |_| {}
            },
            .unsupported => {
                if (compiler.compileMmb(allocator)) |mmb| {
                    allocator.free(mmb);
                    std.debug.print(
                        "XPASS (unsupported) case={s}: {s}\n",
                        .{
                            case.stem,
                            unsupportedReason(case.stem) orelse
                                "missing reason",
                        },
                    );
                    failed_cases[failure_count] = case.stem;
                    failure_count += 1;
                } else |_| {}
            },
        }
    }

    if (failure_count > 0) {
        std.debug.print("\n{d} test case(s) failed:\n", .{failure_count});
        for (failed_cases[0..failure_count]) |stem| {
            std.debug.print("  - {s}\n", .{stem});
        }
        return error.TestCasesFailed;
    }
}

test "compiler emits name, var, and hyp index tables" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(allocator, "hilbert", "mm0");
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "hilbert",
        proof_case_ext,
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb_bytes = try compiler.compileMmb(allocator);
    defer allocator.free(mmb_bytes);

    const mmb = try Mmb.parse(allocator, mmb_bytes);
    try std.testing.expect(mmb.header.p_index != 0);
    try std.testing.expectEqualStrings("wff", (try mmb.sortName(0)).?);
    try std.testing.expectEqualStrings("imp", (try mmb.termName(0)).?);
    try std.testing.expectEqualStrings("not", (try mmb.termName(1)).?);
    try std.testing.expectEqualStrings("h1", (try mmb.theoremName(0)).?);
    try std.testing.expectEqualStrings("con2", (try mmb.theoremName(3)).?);
    try std.testing.expectEqualStrings("inot", (try mmb.theoremName(4)).?);
    try std.testing.expectEqualStrings("mp", (try mmb.theoremName(5)).?);
    try std.testing.expectEqualStrings("imp_refl", (try mmb.theoremName(6)).?);
    try std.testing.expectEqualStrings("hs", (try mmb.theoremName(7)).?);
    try std.testing.expectEqualStrings("notnot1", (try mmb.theoremName(8)).?);
    try std.testing.expectEqualStrings("dne", (try mmb.theoremName(9)).?);

    const imp_vars = (try mmb.termVarNames(0)).?;
    try std.testing.expectEqual(@as(usize, 2), imp_vars.len());
    try std.testing.expectEqualStrings("a", (try imp_vars.get(0)).?);
    try std.testing.expectEqualStrings("b", (try imp_vars.get(1)).?);

    const mp_vars = (try mmb.theoremVarNames(5)).?;
    try std.testing.expectEqual(@as(usize, 2), mp_vars.len());
    try std.testing.expectEqualStrings("a", (try mp_vars.get(0)).?);
    try std.testing.expectEqualStrings("b", (try mp_vars.get(1)).?);

    const mp_hyps = (try mmb.theoremHypNames(5)).?;
    try std.testing.expectEqual(@as(usize, 2), mp_hyps.len());
    try std.testing.expectEqualStrings("#1", (try mp_hyps.get(0)).?);
    try std.testing.expectEqualStrings("#2", (try mp_hyps.get(1)).?);

    const refl_hyps = (try mmb.theoremHypNames(6)).?;
    try std.testing.expectEqual(@as(usize, 0), refl_hyps.len());

    const hs_hyps = (try mmb.theoremHypNames(7)).?;
    try std.testing.expectEqual(@as(usize, 2), hs_hyps.len());
    try std.testing.expectEqualStrings("#1", (try hs_hyps.get(0)).?);
    try std.testing.expectEqualStrings("#2", (try hs_hyps.get(1)).?);
}

test "compiler records theorem-local fresh vars in theorem var table" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(allocator, "pass_fresh_hole", "mm0");
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "pass_fresh_hole",
        proof_case_ext,
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb_bytes = try compiler.compileMmb(allocator);
    defer allocator.free(mmb_bytes);

    const mmb = try Mmb.parse(allocator, mmb_bytes);
    var theorem_id: ?u32 = null;
    var idx: u32 = 0;
    while (idx < mmb.header.num_thms) : (idx += 1) {
        const maybe_name = try mmb.theoremName(idx);
        if (maybe_name) |name| {
            if (std.mem.eql(u8, name, "fresh_hole")) {
                theorem_id = idx;
                break;
            }
        }
    }

    const fresh_hole_id = theorem_id orelse return error.MissingTheorem;
    const vars = (try mmb.theoremVarNames(fresh_hole_id)).?;
    try std.testing.expectEqual(@as(usize, 3), vars.len());
    try std.testing.expectEqualStrings("a", (try vars.get(0)).?);
    try std.testing.expectEqualStrings("b", (try vars.get(1)).?);
    try std.testing.expectEqual(@as(?[]const u8, null), try vars.get(2));
}

test "compiler reuses @fresh pool vars across proof lines" {
    const allocator = std.testing.allocator;
    const mm0_src = try readProofCase(
        allocator,
        "pass_fresh_reuse",
        "mm0",
    );
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(
        allocator,
        "pass_fresh_reuse",
        proof_case_ext,
    );
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    const mmb_bytes = try compiler.compileMmb(allocator);
    defer allocator.free(mmb_bytes);

    const mmb = try Mmb.parse(allocator, mmb_bytes);
    var theorem_id: ?u32 = null;
    var idx: u32 = 0;
    while (idx < mmb.header.num_thms) : (idx += 1) {
        const maybe_name = try mmb.theoremName(idx);
        if (maybe_name) |name| {
            if (std.mem.eql(u8, name, "fresh_reuse")) {
                theorem_id = idx;
                break;
            }
        }
    }

    const fresh_reuse_id = theorem_id orelse return error.MissingTheorem;
    const vars = (try mmb.theoremVarNames(fresh_reuse_id)).?;
    try std.testing.expectEqual(@as(usize, 1), vars.len());
    try std.testing.expectEqual(@as(?[]const u8, null), try vars.get(0));
}

test "a failed @view line over an ACUI context is reported against the line" {
    const allocator = std.testing.allocator;
    const stem = "fail_view_acui_no_witness_row";
    const mm0_src = try readProofCase(allocator, stem, "mm0");
    defer allocator.free(mm0_src);
    const proof_src = try readProofCase(allocator, stem, proof_case_ext);
    defer allocator.free(proof_src);

    var compiler = Compiler.initWithProof(allocator, mm0_src, proof_src);
    try std.testing.expectError(
        error.RecoverHoleNotFound,
        compiler.compileMmb(allocator),
    );
    const diag = compiler.diagnostics.last_diagnostic orelse
        return error.ExpectedDiagnostic;
    try std.testing.expectEqualStrings("l1", diag.line_label.?);
    try std.testing.expectEqualStrings("ex_step", diag.rule_name.?);
}
