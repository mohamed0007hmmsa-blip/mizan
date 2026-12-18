# PROOF LOG — Project 2, Proof Blue Team, REBUILD FROM ZERO (Loop Round 1)

**Date:** 2026-12-09. **Files owned by blue (fresh, written from zero in this
round):** `lean/Uniqueness.lean`, `lean/GeneralTheorems.lean`,
`lean/FinalTraining.lean`, `lean/EngineVerification.lean`, this log.
**File owned by red (never edited by blue):** `lean/RedCounterexamples.lean`.
**Lean:** `~/.elan/bin/lean`, version 4.36.0, no Mathlib, no imports.
Every theorem carries exactly one `#print axioms` line. Nothing was copied
from `archive/rebuild-1/lean/` — the archive was used as reference only for
lessons (notably: core Lean 4.36.0 has no `∃!`, no `by_contra`, no
`List.Nodup.flatMap`/`filter`, no `Rat.div_nonneg`/`div_self`, no
`exists_nat_gt`, no `split_ifs`; and concrete `Rat` equalities needed
`native_decide` in the old project — this rebuild uses **zero**
`native_decide` and zero concrete-`Rat` equality theorems).

## Verification — actual outputs (final recompile, this round, by blue)

| File | Exit | Errors (`: error`) | Warnings | Theorems | `#print` | `sorryAx` | `native_decide` |
|---|---|---|---|---|---|---|---|
| `lean/Uniqueness.lean` | 0 | 0 | 0 | 29 | 29 | 0 | 0 |
| `lean/GeneralTheorems.lean` | 0 | 0 | 0 | 42 | 42 | 0 | 0 |
| `lean/FinalTraining.lean` | 0 | 0 | 0 | 41 | 41 | 0 | 0 |
| `lean/EngineVerification.lean` | 0 | 0 | 0 | 76 | 76 | 0 | 0 |
| **Total** | | | | **188** | **188** | **0** | **0** |

Coverage was checked by set comparison (theorem names in each file vs
`#print` names): no unprinted theorem, no extra print, no duplicate print.
Axiom lists: every theorem depends only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) or on none; **no theorem
depends on any empirical axiom** (`gt_u1–u4`, `ft_u1–u4`, `ev_unc1–3` —
checked by grepping the dependency lists for the axiom identifiers: none
found). The `has_content` theorems only *name* the empirical axioms in
their statements; their axiom lists are standard only.
The word `sorry` occurs in no blue file except the header status lines
("no `sorry`", "`sorryAx`" in the status lines themselves). The token
`native_decide` occurs in no blue file.

**Loop note (Round 1):** the manager compiles every file himself and reads
`#print axioms` — that is Step 1 of the measurement protocol. Nothing here
is delivered on blue's word; the table above is blue's own compile, to be
re-run by the manager.

---

# LEVEL 1 — PROOFS

## Verdicts (one line each)

### Uniqueness (top priority 1)
- **Checker soundness + completeness — PROVEN, FINAL.**
  `uq_sound`, `uq_complete`, `uq_checker_iff`: the checker says exactly
  one solution ⟺ there is exactly one satisfying drawing of length `n`
  (in the `UqOne` predicate defined in the file — core Lean has no `∃!`).
  Scope stated exactly: enumeration over all `List Bool` of length `n`.
- **Count family NOT unique — REFUTED, FINAL.** `uq_empty_rules_not_unique`
  / `uq_empty_rules_checker_false` (no rules, any n ≥ 1: two valid
  drawings), `uq_count_alone_not_unique` / `uq_count_alone_checker_false`
  (concrete n = 3, k = 1). The general-n count-alone claim is OPEN
  (shifting construction needs index arithmetic).
- **Unique family by INTERACTION — PROVEN, FINAL.**
  `uq_interaction_unique_example` (`CountEq 2` + `NotHas 2` on 3 cells,
  checker-proved by `decide`), `uq_interaction_unique_example2`,
  `uq_interaction_unique_solution` (via soundness). Neither rule alone
  pins the drawing — uniqueness comes from their interaction, which is
  the engineered-rules pattern Mohamed ordered, not pinning.
- **Discriminating-rule step — PROVEN, FINAL.** `uq_diff_index`,
  `uq_discriminating_rule_exists` (any two distinct same-length drawings
  differ at some index; a single-cell rule admits one and excludes the
  other), `uq_add_discriminating_rule` (adding it keeps the ideal and
  excludes the rival), `uq_add_rule_shrinks` (solution count never grows
  when rules are added).
- **Pinning — PROVEN (concrete), LABELLED TRIVIAL.**
  `uq_pinning_example` (checker-proved). It proves uniqueness but is
  transcription, NOT the engineered-rules uniqueness Mohamed ordered.
  The general-n pinning statement is OPEN (index-shifting proof not
  completed; recorded as open, not claimed).
- **Scale — PROVEN, FINAL.** `uq_all_length` (2^n drawings),
  `uq_enumeration_doubles`, `uq_solutions_length_le`: exhaustive checking
  is exponential — a small-grid procedure; large grids need structural
  pinning or stay unproven/labelled non-unique.
- **Scope limits (red's points, accepted, now blue theorems).**
  `uq_unique_false_iff`: checker `false` conflates zero solutions with
  many — it certifies uniqueness and nothing else.
  `uq_eval_has_out_of_range`: out-of-range `Has` is silently false.
- **OPEN (Uniqueness):** general-n count-alone non-uniqueness;
  general-n pinning; uniqueness for COLOURED drawings (symbols as a
  dimension — red's `cq` model): the `UqRule` model has one Bool per
  cell and no symbol dimension, so coloured uniqueness is outside its
  scope. The `EvRule` model (EngineVerification) has symbols, but
  uniqueness over it is not proved in this round.

### G1 — the program itself measures general intelligence
- **UNCONDITIONAL — REFUTED, FINAL.** `g1_ref_unconditional` (drawing
  score 10 vs 5 while L is 0 vs 5); `ev_g1_identification_fails` and
  `ev_success_without_gi` (concrete solvers: transcriber and GI solver
  score identically on every generated task, yet one is GI and the
  other is not). A program score, by itself, does NOT measure general
  intelligence; the ranking can reverse.
- **CONDITIONAL — PROVEN, FINAL.** `g1_conditional` (score pins L within
  ε), `g1_ranking` (gap above ε ranks correctly), `g1_two_tests` (two
  tests pin 2L within 2ε), `g1_conditional_two_sided` (deficit priced
  as δ), `g1_conditional_mul` (multiplicative class, relative pin),
  `g1_ranking_capped` (below the cap, capped ranking is correct),
  `g1_two_tests_detects_differential` (disagreement above ε proves a
  specific factor exceeds ε).
- **Boundaries are blue theorems.** `g1_ranking_reverses_within_gap`,
  `gt_negative_spec_breaks_upper_bound`, `gt_mul_breaks_epsilon`,
  `g1_capped_scores_destroy_ranking`,
  `g1_two_tests_blind_to_common_shortcut`.

### G2 — training transfers to other domains
- **UNCONDITIONAL — REFUTED, FINAL.** `g2_ref_unconditional` (one step
  raises drawing 0→1 while lowering linguistic 0→−1);
  `g2_any_draw_gain_can_harm` (for EVERY draw gain a > 0 a step with
  exactly that gain lowers linguistic); `g2_same_gain_three_transfers`
  (same gain, transfers −1/0/+1); `g2_ceiling_destroys_ling` (saturated
  steps keep drawing at ceiling 1 while linguistic goes negative, any
  n ≥ 11); `g2_three_domain_narrowing` (one step raises drawing while
  BOTH linguistic and strategic fall). Same content in the FT step model.
- **CONDITIONAL — PROVEN, FINAL.** `g2_transfer_linear`,
  `g2_transfer_linear_le`, `g2_transfer_monotone` (any increasing
  channel), `g2_transfer_kl` (exact bound `a − k·a`),
  `g2_transfer_list`, `g2_transfer_list_le`, `g2_transfer_list_kl`,
  `g2_transfer_list_finite` (finite, checkable form — conclusion only
  for the finitely many domains actually checked).
  `g2_no_harm_premise_infinitary` (checking no-harm on domains 0–1
  does not guarantee domain 2) states why the finite form is the
  honest one.
- **The targeted lemma's content is its premise.**
  `g2_targeted_beats_generic` / `g2_targeted_lemma_proves_opposite`:
  the same arithmetic proves the opposite when the gain reverses.

### FinalTraining — training with no side effects
- **ABSOLUTE form ("no problems at all") — REFUTED, FINAL.**
  `ft_ref_absolute_kl` (for EVERY k in (0,1), a KL-bounded run with
  rising total and falling C); `ft_ref_narrowing_total` (total can fall
  too); `ft_ref_verifiable_no_c` (maximal verifiable reward while C
  falls); `ft_zero_gain_still_costs`; `ft_total_rises_c_wiped_out`
  (total +1/100 while C −99/100 at k = 99/100);
  `ft_third_capability_harm` (boundary holds while unmodelled D falls
  10→5). KL protects the total, not C.
- **CONDITIONAL form — PROVEN, FINAL, with the exact boundary.**
  `ft_boundary_iff` (increase + no-harm ⟺ Σa > 0 ∧ Σb ≥ 0);
  `ft_kl_harm_bound` / `ft_kl_total_rises`; `ft_replay_threshold`
  (exact iff) / `ft_replay_rises` / `ft_replay_feasible_bound`;
  `ft_replay_threshold_unbounded` (any deficit saved by enough replay
  steps — cost unbounded); `ft_stopping_rule` (stop-before-C-drops
  guarantees C and L never end below their starts);
  `ft_boundary_precheck` (checkable per-step sufficient conditions);
  `ft_c_protected_iff` (C protected ⟺ b ≤ 0 — zero C-loss, not
  "small" or "KL-bounded" C-loss).
- **Limits of the mechanisms (accepted).** `ft_stopping_refuses_all_gain`
  (safety by refusing gain); `ft_stopping_takes_safe_step` (safe steps
  ARE taken).
- **FOR side — PROVEN, FINAL, under its stated condition.**
  `ft_targeted_beats_generic`, `ft_raise_L_raises_success`,
  `ft_transfer_through_training`; `ft_transfer_assumes_direction` /
  `ft_two_families_two_qs` show the same arithmetic proves the opposite
  when the direction reverses.
- **OPEN (FinalTraining):** the self-checking benefit condition
  (صح/غلط after each sentence helps on average iff d·(1−p) > f·p, and
  selective deep verification) is NOT modelled in this file — recorded
  as open, not claimed. The exact condition for a self-checker, and
  the learned "when to verify deeply" policy, remain to be formalised.

### EngineVerification
- **Verification inside the engine — PROVEN, FINAL (in the model).**
  `ev_result_exact` (score 1 ⟺ every rule satisfied, non-empty rule
  set), `ev_no_false_accept`, `ev_no_false_reject`,
  `ev_result_nonneg`, `ev_result_le_one`, `ev_result_deterministic`,
  `ev_thinking_never_scored`, `ev_no_rule_ignored`,
  `ev_extensibility`, `ev_result_lt_one_of_violation`,
  `ev_empty_fails_count`, `ev_forbidden_symbol_zero`,
  `ev_out_of_bounds_zero`, `ev_symbol_swap`, `ev_single_cell_error`.
- **A/B independence — PROVEN, FINAL.** `ev_test_split_partition`
  (the split partitions the rules), `ev_testA_pass_testB_fail`,
  `ev_testB_pass_testA_fail`, `ev_tests_independent`;
  `ev_split_blind_pos_within` (the split diagnoses only across-side
  differences, never within-side ones).
- **Round-trip — PROVEN, FINAL (encoded drawings).**
  `ev_decode_encode`, `ev_encode_injective`,
  `ev_round_trip_describe_generate`, `ev_round_trip_generate_describe`;
  `ev_decode_drops_partial` / `ev_decode_not_injective` (decode is
  lossy on arbitrary lists — scope).
- **Never asks without an ideal — PROVEN, FINAL.**
  `ev_gen_carries_ideal`, `ev_gen_ideal_scores_one` (non-empty),
  `ev_verify_genRules`, `ev_gen_only_pos` (generator emits only `Pos`
  rules — scope), `ev_gen_empty_outside_scope`.
- **Inference — PROVEN, FINAL.** `ev_inference_ideal_scores_one`,
  `ev_inference_wrong_scores_zero`, `ev_inference_ideal_matches_rule`;
  `ev_inference_list_not_semantic` (list comparison, not semantics —
  scope).
- **Generalization / infinity — PROVEN, FINAL (bounds, not difficulty).**
  `ev_pow_ge_succ`, `ev_guess_le`, `ev_guess_vanishes`,
  `ev_memorized_scores_one`, `ev_unbounded_sizes`,
  `ev_rule_space_grows`, `ev_cell_space_lower`, `ev_fresh_run_nodup`,
  `ev_growth_compatible_with_trivial` (growth bounds nothing about
  difficulty).
- **No leak — PROVEN, FINAL (token separation).**
  `ev_prompt_contains_no_reference`, `ev_promptOf_injective`,
  `ev_prompt_invertible`.
- **Fairness IN SCOPE S — PROVEN, FINAL.** `ev_fair_in_scope_S` (score
  in [0,1], determined by rules + answer, thinking ignored);
  `ev_result_only_of_rules_answer` (rule ORDER does not change the
  score). S covers the WRITE result only — not the READ channel, not
  memorisation, not the Python engine.
- **No-cheating / G1 concrete — PROVEN, FINAL.**
  `ev_solver_aces_generated`, `ev_solver_scores_one_generated`,
  `ev_solver_transfer_fails`, `ev_solver_not_generally_intelligent`,
  `ev_solveAll_generally_intelligent` (GI solver exists
  NON-constructively, by choice — a COMPUTABLE GI solver is a separate,
  OPEN claim), `ev_g1_identification_fails`, `ev_success_without_gi`,
  `ev_count_not_unique`, `ev_pos_superset_accepted` (extra blocks are
  free — no unique optimum even for `Pos`).

## Empirical axioms (used by NO theorem)
- `GeneralTheorems.lean` §3: `gt_u1_targeted`, `gt_u2_shortcut_bounded`,
  `gt_u3_kl_bound`, `gt_u4_additive_model` — stated with content (about
  the model's own fields), with non-vacuity theorems
  `gt_u1/u2/u3/u4_has_content` (violating models exist).
- `FinalTraining.lean` §4: `ft_u1_targeted`, `ft_u2_kl_bound`,
  `ft_u3_replay`, `ft_u4_shared_factor`, with `ft_u1/u2/u3/u4_has_content`.
- `EngineVerification.lean` §10: `ev_unc1_python_matches`,
  `ev_unc2_prompt_uniform`, `ev_unc3_no_leak`, with
  `ev_unc1/u2/u3_has_content`.
- No theorem in any blue file depends on any of these axioms. Whether
  real models / the real engine satisfy them is OPEN and empirical.

## Per-file theorem counts (from the files, re-checked)
- `Uniqueness.lean` (538 lines): 29 theorems.
- `GeneralTheorems.lean` (741 lines): 42 theorems.
- `FinalTraining.lean` (711 lines): 41 theorems.
- `EngineVerification.lean` (943 lines): 76 theorems.

## Red team status (this round, as observed by blue — red's file is red's)
- Red's file `lean/RedCounterexamples.lean` landed during this round.
  Its header (read by blue, not edited) records at its delivery time:
  Uniqueness CLEAN (27 theorems then; 29 now), GeneralTheorems CLEAN
  (42), FinalTraining CLEAN after repairs (41), EngineVerification
  BROKEN at its ~00:44 snapshot (exit 1, 28 error lines, 39 theorems on
  `sorryAx`). **That EV snapshot is stale:** EV now compiles exit 0,
  0 errors, 0 `sorryAx` (76 theorems) in blue's final recompile above —
  the gate must recompile, not trust either side's snapshot.
- Red re-proved the six statements whose blue proofs were broken
  mid-round (`g2_transfer_list_finite`, `gt_u3_has_content`,
  `ft_raise_L_raises_success`, `ft_replay_threshold_unbounded`,
  `ft_stopping_rule`, `ft_ceiling_destroys_ling`) — they stand; only
  blue's proofs were broken, and blue's repaired proofs now compile.
- Red's substantive scope attacks (checker conflates 0 vs many
  solutions; out-of-range rules silent; coloured-drawings uniqueness
  outside the Bool-cell model; transfer/precheck/replay/stopping
  boundaries) are mostly already stated as scope limits in the blue
  files; the first two are now blue theorems (`uq_unique_false_iff`,
  `uq_eval_has_out_of_range`). Coloured uniqueness remains OPEN (above).
- Blue did not edit red's file and did not copy from it.

## Honesty / scope (what is NOT proved)
- Every theorem is about a Lean MODEL (Bool-cell drawings, the additive
  latent-factor model, the (L, C, D) step model, the (x, y, sym) block
  model). Correspondence between these models and the Python engine /
  real models is NOT proved here; it is the verification team's and the
  manager's measurement's job (protocol steps 2–5).
- "General intelligence" in G1/G2 is the shared latent factor L (or the
  bundle predicate in the EV model). Whether the program's tasks really
  bound the specific factor by ε, whether targeted training really
  gains more on L, whether real narrowing is KL-bounded — OPEN,
  empirical (§3/§4 axioms, used by nothing).
- Unconditional transfer and unconditional G1 are refuted as
  mathematics; the conditional forms are proven as mathematics. No
  current theorem claims a real model transfers, or that a real
  program measures real general intelligence.
- The general-n pinning proof, general-n count-alone non-uniqueness,
  coloured-drawings uniqueness, the self-checker benefit condition,
  and a computable GI solver are OPEN — listed above, not claimed.

---

# LEVEL 2 — PROGRAM

Blue builds no program in this round (task: Lean proofs only; do NOT
touch `engine/` or `tests/` — blue did not). What the program is
*supposed* to do, per the spec and the proofs above: generate a task
together with its ideal drawing; verify answers against the rules only;
score drawing and rule-understanding separately; never leak the drawing
into the prompt; check uniqueness by exhaustive enumeration on small
grids (or label non-unique); run many model types with no internet, no
thinking limits. Test results from actual output: none produced by blue
— the engine and its tests belong to the other teams, and the manager
measures them himself (protocol steps 2–5). No mock data was created
by blue; no live model calls were made by blue.

---

# PROOF LOG — Project 2, Proof Blue Team, ROUND 2 OF THE LOOP: THE BUNDLE, JOINTLY

**Date:** 2026-12-09. **File owned by blue (fresh, written from zero in
this round):** `lean/BundleJoint.lean`, this log section.
**Files NOT touched by blue in this round:** `lean/RedCounterexamples.lean`
(red team's — read only for theorem names, never edited),
`lean/Uniqueness.lean`, `lean/GeneralTheorems.lean`,
`lean/FinalTraining.lean`, `lean/EngineVerification.lean`, anything under
`research/proof-verification/`, `engine/`, `tests/`.
**Lean:** `~/.elan/bin/lean`, version 4.36.0, no Mathlib, no imports.
Every theorem carries exactly one `#print axioms` line. The Round 1
files were used as reference only for proof *patterns* (induction over
lists, `simp` + `grind` for Rat arithmetic); every proof below was
compiled in THIS file, in this round. Nothing was copied from
`archive/rebuild-1/lean/`.

## Verification — actual outputs (final recompile, this round, by blue)

| File | Exit | Errors (`: error`) | Warnings | Theorems | `#print` (real) | `sorryAx` | `native_decide` |
|---|---|---|---|---|---|---|---|
| `lean/BundleJoint.lean` | 0 | 0 | 0 | 29 | 29 | 0 | 0 |

Coverage was checked by set comparison (theorem names in the file vs
`#print` names in the compile output): no unprinted theorem, no extra
print, no duplicate print. (The file's `grep -c "#print axioms"` is
30 only because the header comment itself mentions "`#print axioms`"
once; there are 29 real `#print` lines, one per theorem.)
Axiom lists: 28 theorems depend only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); `bjBundle_length`
depends on no axioms. **No theorem depends on any empirical axiom**
(`bj_emp1–3` — checked by grepping the dependency lists for the
axiom identifiers: none found). The word `sorry` occurs in the file
only in the header status line ("no `sorry`"); the token
`native_decide` occurs only in the same line.
Compile command used: `lean lean/BundleJoint.lean` (Lean 4.36.0),
run from `~/workspace/symbol-intelligence-2/`, final run exit 0,
~5.6s. Two intermediate compiles failed (4 errors, then 1 error)
and were repaired in-file; the failures were: `le_refl` is not a
core-Lean identifier; `grind` cannot prove `0 ≤ 9·L + S` from
`W·L` as a nonlinear atom (fixed by rewriting `W = 9` into the
decomposition first); a membership-conversion hack in the coherence
proof (fixed with explicit `hmemD/R/V` lemmas); and a `simp`-already-
closed goal followed by an extra `grind`. No failure was papered
over; all are fixed in the delivered file, which compiles clean.

**Loop note (Round 2):** the manager compiles every file himself and
reads `#print axioms` — that is Step 1 of the measurement protocol.
Nothing here is delivered on blue's word; the table above is blue's
own compile, to be re-run by the manager. Red will attack the joint
theorems in Lean; this log records the current state for that attack.

---

# LEVEL 1 — PROOFS (Round 2: the bundle, jointly)

## The joint object

`BJState`: `L : Rat` (shared latent factor), `spec : Nat → Rat`
(capability-specific factors), `load : Nat → Rat` (loadings).
`bjPerf st i = load i * L + spec i`. `bjScore st idxs` is the sum of
`bjPerf` over the list — one number for the whole list.
`bjBundle = [0,1,2,3,4,5,6,7,8]` is the nine capabilities:
0 memory context, 1 planning, 2 execution, 3 verifying own planning,
4 reasoning about a rule, 5 creativity within a constraint,
6 reading + writing together, 7 resisting misleading pressure/priming,
8 handling novel and irregular situations.
The three program tests partition the bundle: DRAWING = [0,1,2],
RULE = [3,4,5], REVERSE = [6,7,8]; `bjJ` is the joint score
(drawing + rule + reverse together). `bjPartition`: `J = D + R + V`.

## Verdicts (one line each)

### Joint identification — the bound, the ranking, the resolution
- **UNCONDITIONAL JOINT — REFUTED, FINAL.** `bj_joint_ref_unconditional`
  (joint score 90 vs 45 while L is 0 vs 5 — high on the WHOLE bundle
  yet low L); `bj_single_test_refuted` (drawing test alone, 30 vs 15,
  same reversal — the step showing why the deliverable is joint).
- **JOINT BOUND — PROVEN, FINAL.** `bj_joint_bound_general`
  (`J − 9ε ≤ W·L ≤ J`, W = total bundle loading, no loading
  assumption, division-free); `bj_joint_bound_unit`
  (`J − 9ε ≤ 9L ≤ J` under unit loadings and specs in [0, ε]);
  `bj_joint_load_range` (loadings in [l, u] ⇒ W ∈ [9l, 9u] and the
  same pin on W·L). The conditions ARE the theorem.
- **JOINT RANKING — PROVEN, FINAL.** `bj_joint_ranking_unit` (gap
  above 9ε ranks L correctly under unit loadings); `bj_joint_ranking_loaded`
  (same total loading W ⇒ gap above 9ε ranks W·L correctly — stated
  without dividing by W, so no cancellation lemma is needed).
- **RESOLUTION IS EXACT — PROVEN, FINAL.** `bj_joint_resolution_boundary`:
  for EVERY gap 9·u with u < ε there are models with unit loadings
  and specs in [0, ε] whose joint scores differ by exactly 9·u while
  the ranking REVERSES. The 9ε resolution cannot be improved. (Note:
  the hypothesis `0 ≤ u` was dropped during the round — it is not
  needed for the construction, so the delivered theorem is stronger
  than first drafted; it holds for every u < ε.)
- **EXACTNESS / NON-NEGATIVITY — PROVEN, FINAL.** `bj_joint_exact_zero_spec`
  (ε = 0 ⇒ J = 9L exactly); `bj_joint_score_nonneg_unit` (L ≥ 0 and
  non-negative specs ⇒ J ≥ 0).

### Joint coherence and the joint blind spot
- **JOINT COHERENCE — PROVEN, FINAL.** `bj_joint_coherence`: under
  unit loadings and specs in [0, ε], the three tests agree pairwise
  within 3ε (six inequalities). A joint statement about all three
  tests together, proved from the joint decomposition of each test.
- **DIFFERENTIAL DETECTION — PROVEN, FINAL.** `bj_joint_differential_detects`:
  under unit loadings, a drawing−rule disagreement above 3ε refutes
  the JOINT bounded-spec assumption (some bundle factor is outside
  [0, ε] — the theorem does not name where).
- **JOINT BLIND SPOT — PROVEN, FINAL.** `bj_joint_common_shortcut_blind`:
  for every s > 0, two models with EVERY capability performance
  identical, joint score identical, and all three test scores
  identical, yet L differs by s. The joint score cannot separate L
  from a shortcut that inflates all nine capabilities equally. This
  is the exact boundary of the joint identification.
- **JOINT vs SINGLE TEST — PROVEN, FINAL.** `bj_joint_vs_single`:
  a model tops the drawing test (30 > 15) yet scores BELOW on the
  joint score (30 < 45) and has lower L (0 < 5). The joint score
  corrects the single test — this is what the bundle adds.

### The LEVEL: coverage and residual (the delivered level theorem)
- **LEVEL, JOINT — PROVEN, FINAL.** `bj_level_joint`: under unit
  loadings and specs in [0, ε], (a) COVERAGE — the joint score pins
  9·L within 9·ε (L within ε per capability); (b) RESIDUAL — for ANY
  value v there is a model with the same joint score, the same L,
  and outside specific factor (index 9) equal to v. The bundle's
  level is exactly this: L up to resolution ε, and zero of the
  outside-specific part.
- **RESIDUAL, PERFORMANCE — PROVEN, FINAL.** `bj_residual_perf_free`:
  for ANY outside performance value v there is a model with the same
  J, the same L, and outside performance exactly v.
- **RESIDUAL, LOADING — PROVEN, FINAL.** `bj_outside_load_free`:
  for ANY outside loading w there is a model with the same J, the
  same L, and outside loading equal to w.
- **"BUNDLE IS ALL OF GI" — REFUTED, FINAL.** `bj_bundle_not_all`:
  it is FALSE that equal joint scores imply equal outside
  performance (joint score 0, L 0, capability 9 is 10 vs 0).

### Joint lemmas (steps inside the joint proofs, not deliverables)
- `bjScore_decomp` (any list: score = total loading × L + total
  specific factor — the one identity every joint theorem is proved
  from), `bjSpecSum_nonneg`, `bjSpecSum_le`, `bjLoadSum_unit`,
  `bjLoadSum_le`, `bjLoadSum_ge`, `bjBundle_length`, `bjPartition`.

### Empirical axioms (used by NO theorem)
- `BundleJoint.lean` §5: `bj_emp1_additive`, `bj_emp2_spec_bounded`,
  `bj_emp3_unit_loads` — stated with content (about the model's own
  fields), with non-vacuity theorems `bj_emp1/2/3_has_content`
  (violating models exist). No theorem depends on them. Whether real
  models / the real program satisfy them is OPEN and empirical.

## Honesty / scope (what is NOT proved) — Round 2
- Every theorem is about a Lean MODEL (the additive-with-loadings
  latent-factor model over the 9-capability bundle). Correspondence
  between this model and the Python engine / real models is NOT
  proved here; it is the verification team's and the manager's
  measurement's job (protocol steps 2–5).
- "General intelligence" here is the shared factor L. The bundle's
  coverage of L is the theorem; the outside-specific residual is the
  theorem's explicit limit. Whether real loadings are 1, whether real
  specific factors are ε-bounded, whether the real program's three
  tests really partition the nine capabilities as modelled — OPEN,
  empirical (§5 axioms, used by nothing).
- Unconditional joint identification is refuted as mathematics; the
  conditional forms are proven as mathematics. No current theorem
  claims a real program measures real general intelligence.
- Two Lean-technical limits, stated so red can attack them honestly:
  (1) core Lean 4.36.0 `grind` does not prove general multiplication
  monotonicity / cancellation for `Rat` (`mul_le_mul_of_nonneg_right`,
  `mul_nonneg`, `sub_mul`, `le_or_lt` are not available without
  Mathlib — verified by direct test in this round), so
  `bj_joint_load_range` is stated in load-sum form and
  `bj_joint_ranking_loaded` concludes about `W·L` without dividing
  by W; a Mathlib-style cancellation would be needed for a general-W
  L-ranking, which is NOT claimed. (2) The unit-loading ranking
  (`bj_joint_ranking_unit`) needs no such lemma: `grind` does prove
  `9·a < 9·b → a < b` (verified by direct test).
- OPEN (Round 2, not claimed): the joint identification for
  NON-additive models (interaction between capabilities, not just a
  sum); loadings that differ per model in the ranking theorem beyond
  the `W·L` form; the real-world ε bound; a joint theorem that
  separates L from a common shortcut without assuming the spec bound
  (refuted in the model by `bj_joint_common_shortcut_blind` — any
  such separation must come from outside the joint score, e.g. a
  test that breaks the common shortcut).

## Per-file theorem counts (from the files, re-checked this round for the new file only)
- `BundleJoint.lean` (652 lines): 29 theorems (8 joint lemmas +
  18 joint main theorems + 3 empirical `has_content` theorems).
- Round 1 counts in the table above are NOT re-checked in this round;
  they are as recorded in the Round 1 log section.

---

# LEVEL 2 — PROGRAM

Blue builds no program in this round (task: Lean proofs only; do NOT
touch `engine/` or `tests/` — blue did not). What the program is
*supposed* to do, per the spec and the proofs above: generate tasks
whose nine capabilities are exercised jointly by the three tests
(drawing, rule understanding, reverse inference); score the joint
score as the sum over the bundle; never leak the ideal into the
prompt; check the spec bound empirically rather than assuming it.
Test results from actual output: none produced by blue — the engine
and its tests belong to the other teams, and the manager measures
them himself (protocol steps 2–5). No mock data was created by blue;
no live model calls were made by blue.
