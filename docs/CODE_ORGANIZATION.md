# Code and proof organization — نظام التنظيم

Goal: a huge engine that a human programmer or a language model can navigate,
change, and re-verify fast, without reinventing the same proof or helper
hundreds of times.

## Canonical home (target state)

Debt at that snapshot, measured 2026-12-22 with namespace-aware statement
identity (see Ratchet gate): 62 exact-duplicate extra copies and
30 full re-proof groups over the then-current 73 Lean files / 3,340 theorems
(re-measured 2026-12-22 after integrating the three *Fortify.lean
files, which added zero duplicates: still 62 extra copies / 30 groups;
historical snapshot, not re-measured over the current 77-file corpus).
This exceeds the 57/27 baseline, so the organization gate currently
fails; the rise came with integrated theory files and must be deduped
or the baseline raised only by a reviewed change naming each duplicate. The
baseline was recalibrated the same day in a separate reviewed change
(`research/loop-round-20261221-next5.md`) from the pre-namespace-aware
106/66 down to exactly the measured 62/31, then lowered to 57/27 by
earned dedup (`research/loop-round-20261221-next6.md`: three generic
counting helpers moved to `Foundation.lean`, nine full re-proofs
deleted), with zero headroom throughout: the
old 44/35 slack was an artifact of the counting change (verbatim
definitions copied under different namespaces no longer collide),
not debt repaid, so keeping it would have let 44 new extra copies in
silently. Any rise now fails the gate and needs a reviewed baseline
change naming the new duplicate; dedup lowers the baseline.
Counted inside the earlier 57/27, named rather than absorbed, is the pair
`BayesSelect.refute_greedy_not_batch_optimal` /
`InferKernel.refute_pair_greedy_not_batch_optimal` (identical
arithmetic refutation, 1 extra copy and 1 full re-proof group):
both files are standalone, each carries its own mandatory
refutation, and coupling them by an import only to flatter the
count was rejected.
Twenty-six Rust files are at least 1,500 lines (largest 6,189),
against the new-file budget below.

## Rules (one thing, one home)

- Generic Lean lemmas live once in `lean/Foundation.lean` under
  `MizanFoundation`. Family files import it and keep only a short alias with
  their public name when that name is part of their stated claim.
- Family/model theorems live once in their family Lean file. A second file
  that needs the same statement imports the canonical file or Foundation; it
  does not copy the proof body. Refutations are not duplicates: a theorem and
  its counterexample/refutation are different claims and both stay.
- Rust helpers live in the lowest crate that owns the concept
  (`engine-core` for shared primitives). Higher crates import; they do not
  copy parsing/JSON/scoring helpers.
- Every Rust segment has one adjacent proof card (`proof-map/`); theorem
  bodies are never copied beside code.

## Ratchet gate

```sh
cargo run --locked -p mizan-gates-a --bin check_organization            # gate: duplication must not rise
cargo run --locked -p mizan-gates-a --bin check_organization -- --report   # audit: top duplicate groups
cargo run --locked -p mizan-gates-a --bin check_proof_map               # segment -> proof card gate
sh lean/count.sh                               # theorem/index count gate
```

The organization checker strips Lean comments, anonymizes theorem names, and
counts exact duplicate statements. Since 2026-12-21 statement identity is
namespace-aware: a reference to a definition declared earlier in the same
file is rewritten to its fully qualified name (enclosing namespace stack,
`open` namespaces, inductive constructors), so statements about
namespace-distinct definitions no longer collide, while copies about the
same qualified definition still do. Short aliases to a canonical proof are
reported separately from full re-proofs. Baselines in the checker may only
fall after a reviewed recalibration; raising one requires naming every
group in this document, as done below for the shipped-corpus repair.
Exact-text equality is a floor, not semantic equivalence: a renamed copy of
a definition is not detected, and verbatim copies under different namespaces
now need human/model review before merging, because the checker no longer
counts them.

## Fast development in a huge tree

1. Start at the crate `lib.rs` header (responsibility, dependencies,
   must-not, trust boundary), then the segment proof card, then public types,
   then tests at the tail.
2. Change one seam at a time. Splits are move-only with re-exports preserving
   public paths; behavior changes are separate changes.
3. Run the smallest gate first (owning crate tests + proof-map + organization),
   then the direct Rust tests touched, then the full workspace/Lean gate.
4. New file budget: aim below 1,500 lines and one responsibility. A new large
   file, or growth of an existing large file, needs a split plan in the same
   change.
5. New proof budget: search Foundation and the family index first
   (`grep -R "theorem <name>" lean/` and the organization report). If the
   statement exists, import/alias it. If it is a generalization, prove the
   general form once in Foundation and derive the special cases.

## Split order (seam quality, not raw size)

Complexity mechanisms, custom parse/validate/generate/verify, axes, mosaic
mechanisms, drawing families, relational/battery/shortcut gate. Each split
creates new segments, so each needs new proof cards and manifest rows in the
same change; the proof-map gate enforces this.


## Reviewed organization recalibration 2026-12-30

CI on the uploaded tree exposed that the organization baselines still
described the 2026-12-25 snapshot while the shipped corpus had grown to
163 Lean files and 6113 declarations. Measured duplicate debt is exactly
92 groups, 200 statement extra copies, 60 proof extra copies, 176 short
aliases, and 32 groups with at least two full re-proofs. The checker
baselines were recalibrated to 200/60/32 with zero headroom. This does
not claim the duplication is desirable: most groups are versioned roots
(AgiCoupled/AgiMitm/AgiParsework/AgiThinwork families), standalone
refutations, or semantic restatements that were already shipped. Future
dedup must lower the baselines; any rise above them fails.

Every duplicate group measured for this recalibration is named here:

```text
[('AgiCoupled.lean', 'unconditional_necessity_refuted', 'full'), ('AgiCoupled.lean', 'unconditional_sufficiency_refuted', 'alias'), ('AgiCoupled2.lean', 'unconditional_necessity_refuted', 'full'), ('AgiCoupled2.lean', 'unconditional_sufficiency_refuted', 'alias'), ('AgiCoupled3.lean', 'unconditional_necessity_refuted', 'full'), ('AgiCoupled3.lean', 'unconditional_sufficiency_refuted', 'alias'), ('AgiCoupled4.lean', 'unconditional_necessity_refuted', 'full'), ('AgiCoupled4.lean', 'unconditional_sufficiency_refuted', 'alias'), ('AgiCoupled5.lean', 'unconditional_necessity_refuted', 'full'), ('AgiCoupled5.lean', 'unconditional_sufficiency_refuted', 'alias')]
  [('GTheoryDirect.lean', 'refute_gfixed_le_phi', 'alias'), ('GTheoryDirect.lean', 'refute_seeds_match_branches', 'full'), ('GTheoryDirect.lean', 'refute_branches_always_better', 'alias'), ('GTheoryDirect.lean', 'refute_seeds_reach_one', 'alias'), ('GTheoryDirect.lean', 'refute_zero_design', 'alias'), ('GTheoryDirect.lean', 'refute_truncated_sum_eq_raw', 'full')]
  [('AgiCoupled.lean', 'weakest_link', 'alias'), ('AgiCoupled2.lean', 'weakest_link', 'alias'), ('AgiCoupled3.lean', 'weakest_link', 'alias'), ('AgiCoupled4.lean', 'weakest_link', 'alias'), ('AgiCoupled5.lean', 'weakest_link', 'alias')]
  [('AgiCoupled.lean', 'ablation_collapse', 'alias'), ('AgiCoupled2.lean', 'ablation_collapse', 'alias'), ('AgiCoupled3.lean', 'ablation_collapse', 'alias'), ('AgiCoupled4.lean', 'ablation_collapse', 'alias'), ('AgiCoupled5.lean', 'ablation_collapse', 'alias')]
  [('AgiCoupled.lean', 'share_reconstruct', 'full'), ('AgiCoupled2.lean', 'share_reconstruct', 'full'), ('AgiCoupled3.lean', 'share_reconstruct', 'full'), ('AgiCoupled4.lean', 'share_reconstruct', 'full'), ('AgiCoupled5.lean', 'share_reconstruct', 'full')]
  [('AgiCoupled.lean', 'single_share_ambiguous', 'alias'), ('AgiCoupled2.lean', 'single_share_ambiguous', 'alias'), ('AgiCoupled3.lean', 'single_share_ambiguous', 'alias'), ('AgiCoupled4.lean', 'single_share_ambiguous', 'alias'), ('AgiCoupled5.lean', 'single_share_ambiguous', 'alias')]
  [('AgiCoupled.lean', 'twin_copy_fails', 'full'), ('AgiCoupled2.lean', 'twin_copy_fails', 'full'), ('AgiCoupled3.lean', 'twin_copy_fails', 'full'), ('AgiCoupled4.lean', 'twin_copy_fails', 'full'), ('AgiCoupled5.lean', 'twin_copy_fails', 'full')]
  [('AgiCoupled.lean', 'greedy_branch_fails', 'alias'), ('AgiCoupled2.lean', 'greedy_branch_fails', 'alias'), ('AgiCoupled3.lean', 'greedy_branch_fails', 'alias'), ('AgiCoupled4.lean', 'greedy_branch_fails', 'alias'), ('AgiCoupled5.lean', 'greedy_branch_fails', 'alias')]
  [('AgiCoupled.lean', 'late_constraint_excludes', 'alias'), ('AgiCoupled2.lean', 'late_constraint_excludes', 'alias'), ('AgiCoupled3.lean', 'late_constraint_excludes', 'alias'), ('AgiCoupled4.lean', 'late_constraint_excludes', 'alias'), ('AgiCoupled5.lean', 'late_constraint_excludes', 'alias')]
  [('AgiCoupled.lean', 'hypothesis_space_grows', 'full'), ('AgiCoupled2.lean', 'hypothesis_space_grows', 'full'), ('AgiCoupled3.lean', 'hypothesis_space_grows', 'full'), ('AgiCoupled4.lean', 'hypothesis_space_grows', 'full'), ('AgiCoupled5.lean', 'hypothesis_space_grows', 'full')]
  [('AgiCoupled.lean', 'curve_monotone', 'alias'), ('AgiCoupled2.lean', 'curve_monotone', 'alias'), ('AgiCoupled3.lean', 'curve_monotone', 'alias'), ('AgiCoupled4.lean', 'curve_monotone', 'alias'), ('AgiCoupled5.lean', 'curve_monotone', 'alias')]
  [('AgiCoupled.lean', 'monotone_not_stable', 'alias'), ('AgiCoupled2.lean', 'monotone_not_stable', 'alias'), ('AgiCoupled3.lean', 'monotone_not_stable', 'alias'), ('AgiCoupled4.lean', 'monotone_not_stable', 'alias'), ('AgiCoupled5.lean', 'monotone_not_stable', 'alias')]
  [('AgiCoupled.lean', 'coupling_not_hardness', 'alias'), ('AgiCoupled2.lean', 'coupling_hiding_not_hardness', 'alias'), ('AgiCoupled3.lean', 'coupling_hiding_not_hardness', 'alias'), ('AgiCoupled4.lean', 'coupling_hiding_not_hardness', 'alias'), ('AgiCoupled5.lean', 'coupling_hiding_not_hardness', 'alias')]
  [('AgiCoupled.lean', 'optimality_refuted', 'alias'), ('AgiCoupled2.lean', 'optimality_refuted', 'alias'), ('AgiCoupled3.lean', 'optimality_refuted', 'alias'), ('AgiCoupled4.lean', 'optimality_refuted', 'alias'), ('AgiCoupled5.lean', 'optimality_refuted', 'alias')]
  [('AgiCoupled.lean', 'work_not_capability', 'alias'), ('AgiCoupled2.lean', 'work_not_capability', 'alias'), ('AgiCoupled3.lean', 'work_not_capability', 'alias'), ('AgiCoupled4.lean', 'work_not_capability', 'alias'), ('AgiCoupled5.lean', 'work_not_capability', 'alias')]
  [('AgiCoupled.lean', 'single_posterior_refuted', 'full'), ('AgiCoupled2.lean', 'single_posterior_refuted', 'full'), ('AgiCoupled3.lean', 'single_posterior_refuted', 'full'), ('AgiCoupled4.lean', 'single_posterior_refuted', 'full'), ('AgiCoupled5.lean', 'single_posterior_refuted', 'full')]
  [('AgiCoupled.lean', 'first_fit_position', 'alias'), ('AgiCoupled2.lean', 'first_fit_position', 'alias'), ('AgiCoupled3.lean', 'first_fit_position', 'alias'), ('AgiCoupled4.lean', 'first_fit_position', 'alias'), ('AgiCoupled5.lean', 'first_fit_position', 'alias')]
  [('AgiCoupled.lean', 'wrong_table_changes_value', 'alias'), ('AgiCoupled2.lean', 'wrong_table_changes_value', 'alias'), ('AgiCoupled3.lean', 'wrong_table_changes_value', 'alias'), ('AgiCoupled4.lean', 'wrong_table_changes_value', 'alias'), ('AgiCoupled5.lean', 'wrong_table_changes_value', 'alias')]
  [('AgiCoupled.lean', 'irreversible_conditional', 'alias'), ('AgiCoupled2.lean', 'irreversible_conditional', 'alias'), ('AgiCoupled3.lean', 'irreversible_conditional', 'alias'), ('AgiCoupled4.lean', 'irreversible_conditional', 'alias'), ('AgiCoupled5.lean', 'irreversible_conditional', 'alias')]
  [('AgiMitm.lean', 'work_equals_capability_refuted', 'full'), ('AgiMitm.lean', 'single_solver_monotone_refuted', 'alias'), ('AgiParsework.lean', 'work_equals_capability_refuted', 'alias'), ('AgiThinwork.lean', 'work_equals_capability_refuted', 'alias'), ('AgiThinwork2.lean', 'work_equals_capability_refuted', 'alias')]
  [('AgiCoupled2.lean', 'hiding_monotone', 'alias'), ('AgiCoupled3.lean', 'hiding_monotone', 'alias'), ('AgiCoupled4.lean', 'hiding_monotone', 'alias'), ('AgiCoupled5.lean', 'hiding_monotone', 'alias')]
  [('AgiCoupled2.lean', 'single_example_ambiguity', 'alias'), ('AgiCoupled3.lean', 'single_example_ambiguity', 'alias'), ('AgiCoupled4.lean', 'single_example_ambiguity', 'alias'), ('AgiCoupled5.lean', 'single_example_ambiguity', 'alias')]
  [('AgiCoupled2.lean', 'oracle_candidates_monotone', 'alias'), ('AgiCoupled3.lean', 'oracle_candidates_monotone', 'alias'), ('AgiCoupled4.lean', 'oracle_candidates_monotone', 'alias'), ('AgiCoupled5.lean', 'oracle_candidates_monotone', 'alias')]
  [('AgiCoupled2.lean', 'cone_sound', 'alias'), ('AgiCoupled3.lean', 'cone_sound', 'alias'), ('AgiCoupled4.lean', 'cone_sound', 'alias'), ('AgiCoupled5.lean', 'cone_sound', 'alias')]
  [('AgiCoupled2.lean', 'cone_charge_le_full', 'alias'), ('AgiCoupled3.lean', 'cone_charge_le_full', 'alias'), ('AgiCoupled4.lean', 'cone_charge_le_full', 'alias'), ('AgiCoupled5.lean', 'cone_charge_le_full', 'alias')]
  [('AgiCoupled2.lean', 'exhaustive_search_finds', 'alias'), ('AgiCoupled3.lean', 'exhaustive_search_finds', 'alias'), ('AgiCoupled4.lean', 'exhaustive_search_finds', 'alias'), ('AgiCoupled5.lean', 'exhaustive_search_finds', 'alias')]
  [('AgiCoupled2.lean', 'restart_work_cumulative', 'alias'), ('AgiCoupled3.lean', 'restart_work_cumulative', 'alias'), ('AgiCoupled4.lean', 'restart_work_cumulative', 'alias'), ('AgiCoupled5.lean', 'restart_work_cumulative', 'alias')]
  [('AgiCoupled2.lean', 'adding_solvers_lowers_min', 'alias'), ('AgiCoupled3.lean', 'adding_solvers_lowers_min', 'alias'), ('AgiCoupled4.lean', 'adding_solvers_lowers_min', 'alias'), ('AgiCoupled5.lean', 'adding_solvers_lowers_min', 'alias')]
  [('AgiCoupled2.lean', 'conjunction_eight', 'full'), ('AgiCoupled3.lean', 'conjunction_eight', 'full'), ('AgiCoupled4.lean', 'conjunction_eight', 'full'), ('AgiCoupled5.lean', 'conjunction_eight', 'full')]
  [('AgiMitm.lean', 'estimate_brackets', 'alias'), ('AgiParsework.lean', 'estimate_brackets', 'alias'), ('AgiThinwork.lean', 'estimate_brackets', 'alias'), ('AgiThinwork2.lean', 'estimate_brackets', 'alias')]
  [('AgiMitm.lean', 'unconditional_sufficiency_refuted', 'full'), ('AgiParsework.lean', 'unconditional_sufficiency_refuted', 'full'), ('AgiThinwork.lean', 'unconditional_sufficiency_refuted', 'full'), ('AgiThinwork2.lean', 'unconditional_sufficiency_refuted', 'full')]
  [('AgiMitm.lean', 'single_posterior_refuted', 'full'), ('AgiParsework.lean', 'single_posterior_refuted', 'alias'), ('AgiThinwork.lean', 'single_posterior_refuted', 'alias'), ('AgiThinwork2.lean', 'single_posterior_refuted', 'alias')]
  [('AgiMitm.lean', 'universal_work_lower_bound_refuted', 'full'), ('AgiParsework.lean', 'universal_work_lower_bound_refuted', 'full'), ('AgiThinwork.lean', 'universal_work_lower_bound_refuted', 'full'), ('AgiThinwork2.lean', 'universal_work_lower_bound_refuted', 'full')]
  [('AgiMitm.lean', 'smooth_gradedness_refuted', 'full'), ('AgiParsework.lean', 'smooth_gradedness_refuted', 'full'), ('AgiThinwork.lean', 'smooth_gradedness_refuted', 'full'), ('AgiThinwork2.lean', 'smooth_gradedness_refuted', 'full')]
  [('AgiMitm.lean', 'weakest_link_with_injectivity', 'alias'), ('AgiParsework.lean', 'weakest_link_with_injectivity', 'alias'), ('AgiThinwork.lean', 'weakest_link_with_injectivity', 'alias'), ('AgiThinwork2.lean', 'weakest_link_with_injectivity', 'alias')]
  [('AgiMitm.lean', 'weakest_link_without_injectivity_refuted', 'alias'), ('AgiParsework.lean', 'weakest_link_without_injectivity_refuted', 'alias'), ('AgiThinwork.lean', 'weakest_link_without_injectivity_refuted', 'alias'), ('AgiThinwork2.lean', 'weakest_link_without_injectivity_refuted', 'alias')]
  [('AgiCoupled2.lean', 'large_parameters', 'full'), ('AgiCoupled3.lean', 'large_parameters', 'full'), ('AgiCoupled4.lean', 'large_parameters', 'full')]
  [('AgiCoupled3.lean', 'medium_parameters_v3', 'full'), ('AgiCoupled4.lean', 'medium_parameters_v3', 'full'), ('AgiCoupled5.lean', 'medium_parameters_v3', 'full')]
  [('AgiCoupled3.lean', 'root11_medium_kill_arithmetic', 'full'), ('AgiCoupled4.lean', 'root11_medium_kill_arithmetic', 'full'), ('AgiCoupled5.lean', 'root11_medium_kill_arithmetic', 'full')]
  [('AgiCoupled3.lean', 'dev_zero_not_true_zero', 'full'), ('AgiCoupled4.lean', 'dev_zero_not_true_zero', 'full'), ('AgiCoupled5.lean', 'dev_zero_not_true_zero', 'full')]
  [('AgiCoupled3.lean', 'adding_orders_lowers_min', 'full'), ('AgiCoupled4.lean', 'adding_orders_lowers_min', 'full'), ('AgiCoupled5.lean', 'adding_orders_lowers_min', 'full')]
  [('AgiCoupled3.lean', 'low_count_monotone', 'alias'), ('AgiCoupled4.lean', 'low_count_monotone', 'alias'), ('AgiCoupled5.lean', 'low_count_monotone', 'alias')]
  [('AgiMitm.lean', 'bayes_accounting', 'alias'), ('AgiParsework.lean', 'bayes_accounting', 'alias'), ('AgiThinwork.lean', 'bayes_accounting', 'alias')]
  [('BranchValidity.lean', 'r18_fabricated_consistent_provenance_passes', 'alias'), ('BranchValidity.lean', 'r23_diverse4_fabricated_provenance_still_passes', 'alias'), ('BranchValidity.lean', 'r26_diverse5_fabricated_provenance_still_passes', 'alias')]
  [('Bridge.lean', 'bg8_sndSum_le_fstSum_of_dom', 'alias'), ('Foundation.lean', 'sndSum_le_fstSum_of_dom', 'full'), ('RedCounterexamples.lean', 'r6sndSum_le_fstSum_of_dom', 'alias')]
  [('CustomQuestions.lean', 'private_constraints_unique', 'alias'), ('Foundation.lean', 'private_constraints_unique', 'full'), ('SemanticDrawing.lean', 'private_constraints_unique', 'alias')]
  [('AgiBudget.lean', 'unconditional_sufficiency_refuted', 'full'), ('AgiFullwork.lean', 'unconditional_sufficiency_refuted', 'full')]
  [('AgiBudget.lean', 'plain_not_monotone_in_general', 'full'), ('AgiFullwork.lean', 'plain_not_monotone_in_general', 'full')]
  [('AgiBudget.lean', 'final_not_monotone_in_general', 'full'), ('AgiFullwork.lean', 'final_not_monotone_in_general', 'full')]
  [('AgiCoupled4.lean', 'leak_gate_issued_not_displayed', 'alias'), ('AgiCoupled5.lean', 'leak_gate_issued_not_displayed', 'alias')]
  [('AgiCoupled4.lean', 'leak_gate_rejects_displayed', 'alias'), ('AgiCoupled5.lean', 'leak_gate_rejects_displayed', 'alias')]
  [('AgiCoupled4.lean', 'late_constraint_v4_arithmetic', 'full'), ('AgiCoupled5.lean', 'late_constraint_v5_arithmetic', 'full')]
  [('AgiCoupled4.lean', 'root12_kill_arithmetic', 'full'), ('AgiCoupled5.lean', 'root12_kill_arithmetic', 'full')]
  [('AgiCoupled4.lean', 'first_combo_counting', 'full'), ('AgiCoupled5.lean', 'first_combo_counting', 'full')]
  [('AgiMitm.lean', 'mitm_join_two_states', 'alias'), ('AgiParsework.lean', 'hybrid_join_two_cells', 'alias')]
  [('AgiMitm.lean', 'undeclared_accounting_refuted', 'alias'), ('AgiParsework.lean', 'undeclared_accounting_refuted', 'alias')]
  [('AgiMitm.lean', 'estimate_monotone_in_portfolio', 'alias'), ('AgiParsework.lean', 'estimate_monotone_in_portfolio', 'alias')]
  [('AgiParsework.lean', 'exact_count_active_nonzero', 'full'), ('AgiThinwork.lean', 'exact_count_active_nonzero', 'full')]
  [('AgiParsework.lean', 'cramer_singular_contributes_zero', 'full'), ('AgiThinwork.lean', 'cramer_singular_contributes_zero', 'full')]
  [('AgiThinwork.lean', 'work_optimality_refuted', 'full'), ('AgiThinwork2.lean', 'work_optimality_refuted', 'full')]
  [('AgiThinwork2.lean', 'lowCount_monotone', 'full'), ('AgiThinwork2.lean', 'curve_monotone', 'alias')]
  [('AtlasPartitionBinding.lean', 'scalar_count', 'full'), ('AtlasScopedBinding.lean', 'scalars_count', 'alias')]
  [('AtlasPartitionBinding.lean', 'abb01_partition_complete_disjoint', 'full'), ('AtlasPartitionBinding.lean', 'abb02_partition_complete_disjoint', 'alias')]
  [('AtlasScopedBinding.lean', 'abb01i_count', 'alias'), ('AtlasScopedBinding.lean', 'abb02i_count', 'alias')]
  [('AtlasScopedBinding.lean', 'abb01ii_count', 'alias'), ('AtlasScopedBinding.lean', 'abb02ii_count', 'alias')]
  [('AtlasScopedBinding.lean', 'refute_fnmatch_pattern_length_bound', 'alias'), ('AtlasScopedBinding.lean', 'refute_splitlines_length_bound', 'alias')]
  [('AuditConditional.lean', 'ac7_two_kind_free_L', 'full'), ('AuditConditional.lean', 'ac7_ideal_channel_free_L', 'alias')]
  [('BayesSelect.lean', 'refute_greedy_not_batch_optimal', 'full'), ('InferKernel.lean', 'refute_pair_greedy_not_batch_optimal', 'full')]
  [('Bridge.lean', 'bg_r25b_witness_fails_hH', 'full'), ('Bridge.lean', 'bg7_witness_fails_hH', 'alias')]
  [('Bridge.lean', 'bg7_list_sum_nonneg', 'full'), ('Bridge.lean', 'bg8_list_sum_nonneg', 'alias')]
  [('DifficultyAsymmetry.lean', 'nat_lt_two_pow', 'full'), ('SyndromeWitness.lean', 'nat_lt_two_pow', 'full')]
  [('DifficultyLadder.lean', 'heldout_separation_bound', 'full'), ('GrandProof.lean', 'memorized_collapse_concrete', 'full')]
  [('DifficultyLadder.lean', 'heldout_freshness_forces', 'full'), ('GrandProof.lean', 'leak_gate_closes', 'full')]
  [('EngineVerification.lean', 'ev_decode_encode', 'full'), ('EngineVerification.lean', 'ev_round_trip_describe_generate', 'alias')]
  [('ExactCoverPlanning.lean', 'fitness_local_optimum_not_cover', 'full'), ('GTheoryDirect.lean', 'report_duplicate_before_unbalanced', 'full')]
  [('FinalTraining.lean', 'ft_targeted_beats_generic', 'alias'), ('GeneralTheorems.lean', 'g2_targeted_beats_generic', 'alias')]
  [('FinalTraining.lean', 'ft_replay_threshold_unbounded', 'full'), ('RedCounterexamples.lean', 'red1_fq_replay_unbounded_proved', 'full')]
  [('Fluctuation.lean', 'fl_cheb_frac', 'full'), ('Fluctuation.lean', 'fl_cheb_bound', 'alias')]
  [('Foundation.lean', 'nodup_subset_length_le', 'full'), ('NecessaryGate.lean', 'memorizer_success_bound', 'alias')]
  [('GeneralizedProof.lean', 'generalized_proof', 'alias'), ('GrandProof.lean', 'master', 'full')]
  [('GeneralizedProof.lean', 'generalized_unconditional_refuted', 'alias'), ('GrandProof.lean', 'unconditional_refuted', 'full')]
  [('Master.lean', 'mizan_master_unique_admission', 'alias'), ('UniqueAdmission.lean', 'unique_admission_master', 'full')]
  [('MemorizationCollapse.lean', 'mc_complex_premise_fails_rule_free', 'full'), ('RedCounterexamples.lean', 'red7_complex_premise_fails_rule_free', 'full')]
  [('MqHfeV12.lean', 'guessing_bound_v12', 'full'), ('MqHfeV13.lean', 'guessing_bound_v13', 'full')]
  [('RedCounterexamples.lean', 'red4_acSpecSum_nonneg', 'full'), ('RedCounterexamples.lean', 'red5_specSum_nonneg', 'alias')]
  [('RedCounterexamples.lean', 'red6_two_kind_free_L', 'full'), ('RedCounterexamples.lean', 'red6_ideal_channel_free_L', 'alias')]
  [('RedCounterexamples.lean', 'r6List_map_congr', 'full'), ('RedCounterexamples.lean', 'r7List_map_congr', 'alias')]
  [('RedCounterexamples.lean', 'red7_deviation_mean_always_zero', 'full'), ('RedCounterexamples.lean', 'red7_needs_hH_luck_clause_vacuous', 'alias')]
  [('RedCounterexamples.lean', 'red7_strict_checker_passes_two_kind', 'full'), ('RedCounterexamples.lean', 'red7_strict_checker_passes_ideal_channel', 'alias')]
  [('RedCounterexamples.lean', 'r8_fix_boundary_fam3', 'full'), ('RedCounterexamples.lean', 'r8_fam3_transport_arbitrary_family', 'alias')]
  [('RelationalRules.lean', 'side_allowed_alone_not_unique', 'full'), ('RelationalRules.lean', 'side_forbidden_alone_not_unique', 'alias')]
  [('SyndromeDecodingV9.lean', 'syn_xorVec', 'full'), ('SyndromeDecodingV9.lean', 'refute_mitm_decomposition', 'alias')]
```
