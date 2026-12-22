# Infer-kernel misspecification robustness (Team A) — 2026-12-21

Status: PRE-REGISTRATION written before any tuning or final run of
the new variant. Results are appended below after the runs; nothing
in this section is edited afterwards except the dated freeze note
recording which tuned variant was frozen, written before the final
run. `infer_kernel` stays disabled/diagnostic only; no headline
ruler/task/scoring change; no library file is modified. The variant
lives entirely in
`crates/engine-complexity/examples/infer_kernel_robust_measure.rs`
using the public API (`grammar_hypotheses`, `mdl_prior`,
`program_load`, `likelihood_row`, `sim_candidates`,
`KernelPosterior`, `select_kernel`, `select_twin_pair`,
`standard_atoms`) plus posterior code local to the example.

## Problem being attacked

v3 kill criterion 1 is unmet: under the original misspecification
(strict law `exp(-1.35*load)`, rotated profile) grammar held-out
log-loss was 0.6095 vs single-only 0.6014, while matched exact
location was 504/1000 vs 356/1000 and misspecified exact 222/1000
vs 203/1000 (twins: 244/1000, log-loss 0.5953). A richer grammar
overfits a wrong likelihood law: the posterior concentrates on a
wrong program and the predictive is overconfident.

## Variant design (frozen structure; only the grid below is tuned)

Ensemble (Bayesian-model-averaging-style) over 5 likelihood laws.
Each member m is a full grammar posterior (59 hypotheses, MDL prior
lambda 0.7) with its own law parameters
(slope of `sigmoid(slope*(capacity-load))`, contamination epsilon
mixed with the same base `[0.30,0.10,0.20,0.20,0.05,0.15]`,
likelihood tempering exponent alpha in the update
`log_w = log_prior + gamma*(log_w-log_prior) + alpha*ln(mixed_row)`,
forgetting gamma):

| member | slope | epsilon | alpha | gamma |
|---|---|---|---|---|
| 0 (base = v3 law) | 3.2 | 0.05 | 1.0 | 0.98 |
| 1 (flat/tempered) | 1.4 | 0.15 | 0.6 | 0.98 |
| 2 (mid) | 2.0 | 0.10 | 0.8 | 0.98 |
| 3 (steep) | 5.0 | 0.03 | 1.0 | 0.98 |
| 4 (forgetting/contaminated) | 3.2 | 0.25 | 0.5 | 0.90 |

Member rows replicate `likelihood_row` exactly at slope 3.2
(including profile PatternMatch boost, collapse adjustment, row
floor 0.001, flat Unknown row); other members change only the
strict-law slope. Member weights update prequentially:
`log w_m += beta * ln(pred_m(outcome))`, normalized; the weights
actually used are floored toward uniform,
`w_use = (1-floor)*w + floor/5`, so no law is ever fully discarded
and the predictive is a genuine average. Ensemble posterior
`p(h) = sum_m w_use_m * p_m(h)`; ensemble predictive
`sum_m w_use_m * pred_m`. Exact location for the ensemble:
argmax of `p(h)` is the truth label and `p(argmax) >= 0.5` (same
threshold as v3). Stopping rule identical to `simulate_composite`:
stop early once exact-located (checked before each probe, after at
least one probe); held-out log-loss is computed from the posterior
at stopping or at budget exhaustion, exactly as in v3.

Justification: misspecification error is mostly *law* error (strict
curve shape + profile), not hypothesis-space error. Averaging over
bracketing laws (flat..steep, tempered..full, forgetting) bounds
predictive overconfidence: the mixture predictive at any outcome is
at least `floor/5` times the best member's predictive there, so
log-loss is at most `-ln(floor/5)` worse than the best member
pointwise, while a single wrong law has no such bound relative to
the truth-generating law. Tempering (alpha<1) and contamination
(epsilon) additionally slow concentration on a wrong program.

## Pre-registered suite (frozen now)

Truths (same 5 as v3): `weakness:language+noise`,
`weakness:depth3d+rotation3d`, `weakness:symmetry+nesting`,
`weakness:spatial`, `no_weakness`. Candidate pool:
`sim_candidates()` (212 candidates), identical for every strategy.
Budget 16 probes. Held-out reference identical to
`simulate_composite`: all 45 atom-pair loads at (0.65, 0.65),
expected log-loss under the true row (no sampling noise in the
reference). Exact location: argmax label = truth and posterior
>= 0.5 (ensemble posterior as defined above). Component location
reported as in v3. Same RNG construction as v3 (xorshift64,
per-trial seed `base ^ law_index<<48 ^ truth_index<<32 ^ trial ^
0x9E3779B9`, same stream seed for every strategy in a trial).

Laws (truth-generating outcome rows; `load = program_load(truth,
candidate)`; all rows floored at 0.001 and renormalized as in v3):

- `matched`: `likelihood_row(truth, c)` (v3's matched case).
- `misspec_exp135` (original v3 misspecification):
  strict `min(exp(-1.35*load), 0.97)`, profile
  `[0.30, 0.15, 0.35, 0.05, 0.15]`.
- `misspec_step` (threshold law): strict `0.92` if load<=0.55,
  `0.55` if load<=1.0, `0.18` if load<=1.5, else `0.05`; profile
  is the truth's own profile rotated by two positions,
  `profile_true[i] = truth.profile[(i+2) % 5]`.
- `misspec_saturating` (load saturation + shallow exponent):
  `load_eff = load / (1 + 0.6*load)`, strict
  `min(exp(-2.2*load_eff), 0.95)`; profile is the truth's profile
  flattened, `profile_true[i] ∝ sqrt(truth.profile[i])`.
- `misspec_cliff` (steep cliff, capacity ignored): strict
  `sigmoid(8*(0.75 - load))`; profile `[0.05, 0.10, 0.55, 0.25,
  0.05]`. This law is *sharper* than every ensemble member except
  member 3 and is the pre-declared place where tempering/averaging
  is expected to hurt (see refutation).

Strategies, same pools/budgets/seeds: `fixed_rotation`,
`single_only_greedy`, `grammar_greedy`, `grammar_twin_pairs`
(all four replicated from `simulate_composite` using the library
posterior/selectors unchanged), plus the new ensemble variant.

## Tuning protocol (separate seeds, frozen grid, frozen choice rule)

Tuning seed base `0x7A11CE`, 80 trials/type (400 trials/law/
strategy), all 5 laws. Grid (member set fixed as above):

- V1: selection by member-0 (grammar) EIG via library
  `select_kernel`; ensemble update/predict; beta 0.5, floor 0.10.
- V2: selection by ensemble EIG `I(H;Y)` under the mixture
  (p(h) and p(o|h) marginalized over members); beta 0.5, floor 0.10.
- V3: ensemble EIG; beta 1.0, floor 0.05.
- V4: ensemble EIG; beta 0.25, floor 0.20.

Choice rule, frozen: among variants whose tuning matched exact
>= grammar_greedy tuning matched exact minus 3% relative AND
> single_only tuning matched exact, pick the lowest tuning pooled
misspecified log-loss (mean over the 4 misspec laws, equal trials).
If none satisfies the matched constraint, pick the lowest pooled
misspecified log-loss among variants with matched exact above
single-only; if still none, pick V2. The chosen variant is then
frozen in code; final seeds are never used for tuning. Any later
exploratory run is labelled exploratory with separate seeds.

## Final evaluation (frozen)

Final seed base `0xF1A15EED` (fresh; distinct from v3's `0xC0FFEE`
and from tuning), 200 trials/type = 1000 trials/law/strategy,
budget 16. Timing clause: if tuning wall time extrapolates the
final run beyond ~25 minutes, final trials/type may be reduced
uniformly (minimum 100) before the final run, based on timing only
and recorded in the freeze note; no other change.

Success criterion, stated in advance. The variant succeeds iff on
the final seeds ALL of:
1. pooled misspecified held-out log-loss (mean over the 4 misspec
   laws) is strictly below single_only_greedy's pooled value;
2. per-law misspecified log-loss beats single-only on at least
   3 of the 4 misspec laws (per-law values reported regardless);
3. matched exact location >= grammar_greedy matched exact minus
   3% relative, AND strictly above single_only matched exact.
Failure of any clause = failure/refutation of the variant as
specified, reported as such; no post-hoc tuning on final seeds.
Even full success here does NOT open the kill gate: criterion 1
also names v2 (`infer_select`), which is not in this suite, and
criteria 2-3 (real-model arm, leave-one-branch-out) remain
untested. The kernel stays disabled/diagnostic only.

## Refutation / counterexample (stated in advance)

Averaging cannot beat its best member: pointwise, mixture
predictive <= max member predictive, so ensemble log-loss >= best
member's log-loss on every outcome. Under `matched`, member 0 is
the true law, so the ensemble predictive is strictly worse than
grammar_greedy's whenever weights are not concentrated on member 0,
and ensemble exact location can be lost by dilution alone:
e.g. member posteriors for the truth (0.55, 0.10, 0.10, 0.10, 0.10)
with near-uniform weights give ensemble p(truth) ≈ 0.19 < 0.5 even
though the base law located it. Under `misspec_cliff` the true law
is sharper than the model family centre; tempered/flat members are
expected to dilute both exact location and predictive sharpness,
so the ensemble may lose to grammar_greedy (and possibly to
single-only) on that law. These are costs to be measured, not
possibilities to be argued away.

## Limits

Synthetic evidence only: truths are programs from the same grammar,
laws are stated inventions, candidate features are abstract loads.
Nothing here is real-model evidence, and no claim about Mizan
headline measurement follows. Selection/update computation is
heavier than grammar_greedy (5 member posteriors); wall times are
reported from the run output.

## Freeze note (written after tuning, before final run)

Tuning command (from `~/workspace/symbol-intelligence-2/rust`):
`cargo run --release -p engine-complexity --example
infer_kernel_robust_measure -- tune 80`
(seed 0x7a11ce, 80 trials/type, 400 trials/law/strategy,
total wall 195.2 s under parallel-team contention).

Tuning headline numbers (exact / held-out log-loss):

- matched: fixed 35/400, 0.4240; single 144/400, 0.4282;
  grammar 196/400, 0.4115; twins 102/400, 0.4200;
  V1 170/400, 0.4425; V2 170/400, 0.4421; V3 178/400, 0.4349;
  V4 173/400, 0.4522.
- pooled misspec (1600 trials/strategy): fixed 81/1600, 0.5326;
  single 402/1600, 0.5394; grammar 584/1600, 0.5424;
  twins 424/1600, 0.5286; V1 427/1600, 0.5556;
  V2 376/1600, 0.5797; V3 400/1600, 0.5742; V4 366/1600, 0.5838.

Choice rule applied exactly as pre-registered: grammar matched
exact 196 minus 3% relative = 190.1; no variant reaches it
(best V3 178/400), so the first branch is empty. All four
variants exceed single-only matched exact 144/400, so the rule
picks the lowest pooled misspecified log-loss among them:
**V1 (grammar-EIG selection, ensemble update/predict, beta 0.5,
floor 0.10), pooled 0.5556**. V1 is frozen in code
(`FROZEN = GRID[0]`). Honest reading already at tuning stage:
every ensemble variant is worse than single-only on pooled
misspecified log-loss (0.5556-0.5838 vs 0.5394) and worse than
grammar on matched exact; the final run is expected to refute
the variant, and is run unchanged to confirm on fresh seeds
rather than redesigning after seeing tuning results (a redesign
would need its own pre-registration).

Timing clause: final strategies' tuning wall times sum to
~150 s at 80 trials/type, extrapolating to ~375 s at
200 trials/type, under the 25-minute bound, so final stays at
200 trials/type. A member-0 row self-check (replicated row vs
library `likelihood_row` epsilon-mixed, max diff asserted
< 1e-12 over all 59x212 pairs) was added to the example before
the final run; it does not change any strategy.

Full tuning output:

```
mode=tune seed=0x7a11ce trials_per_type=80 budget=16 laws=5 truths=5 pool=sim_candidates
pool_candidates=212 pool_signatures=78 grammar_hypotheses=59 single_hypotheses=14 reference=45
law=matched fixed_rotation exact 35/400 component 36/400 mean_probes_capped 15.65 heldout_log_loss 0.4240 wall_ms 79
law=matched single_only_greedy exact 144/400 component 146/400 mean_probes_capped 12.66 heldout_log_loss 0.4282 wall_ms 716
law=matched grammar_greedy exact 196/400 component 196/400 mean_probes_capped 11.99 heldout_log_loss 0.4115 wall_ms 2377
law=matched grammar_twin_pairs exact 102/400 component 102/400 mean_probes_capped 13.97 heldout_log_loss 0.4200 wall_ms 19976
law=matched ensemble_v1_grammar_eig exact 170/400 component 170/400 mean_probes_capped 13.08 heldout_log_loss 0.4425 wall_ms 2776
law=matched ensemble_v2_ens_eig exact 170/400 component 170/400 mean_probes_capped 13.06 heldout_log_loss 0.4421 wall_ms 2681
law=matched ensemble_v3_ens_eig_b1 exact 178/400 component 178/400 mean_probes_capped 12.72 heldout_log_loss 0.4349 wall_ms 2637
law=matched ensemble_v4_ens_eig_b025 exact 173/400 component 173/400 mean_probes_capped 13.05 heldout_log_loss 0.4522 wall_ms 2608
law=misspec_exp135 fixed_rotation exact 10/400 component 10/400 mean_probes_capped 15.90 heldout_log_loss 0.6024 wall_ms 134
law=misspec_exp135 single_only_greedy exact 76/400 component 76/400 mean_probes_capped 14.45 heldout_log_loss 0.6016 wall_ms 985
law=misspec_exp135 grammar_greedy exact 84/400 component 84/400 mean_probes_capped 14.81 heldout_log_loss 0.6161 wall_ms 3327
law=misspec_exp135 grammar_twin_pairs exact 91/400 component 93/400 mean_probes_capped 14.85 heldout_log_loss 0.5972 wall_ms 25909
law=misspec_exp135 ensemble_v1_grammar_eig exact 34/400 component 34/400 mean_probes_capped 15.66 heldout_log_loss 0.6345 wall_ms 3814
law=misspec_exp135 ensemble_v2_ens_eig exact 17/400 component 17/400 mean_probes_capped 15.84 heldout_log_loss 0.6677 wall_ms 3849
law=misspec_exp135 ensemble_v3_ens_eig_b1 exact 20/400 component 20/400 mean_probes_capped 15.72 heldout_log_loss 0.6754 wall_ms 3490
law=misspec_exp135 ensemble_v4_ens_eig_b025 exact 13/400 component 13/400 mean_probes_capped 15.84 heldout_log_loss 0.6644 wall_ms 3906
law=misspec_step fixed_rotation exact 7/400 component 9/400 mean_probes_capped 15.93 heldout_log_loss 0.5180 wall_ms 135
law=misspec_step single_only_greedy exact 107/400 component 107/400 mean_probes_capped 13.79 heldout_log_loss 0.5259 wall_ms 878
law=misspec_step grammar_greedy exact 164/400 component 165/400 mean_probes_capped 13.11 heldout_log_loss 0.5355 wall_ms 3048
law=misspec_step grammar_twin_pairs exact 81/400 component 83/400 mean_probes_capped 15.01 heldout_log_loss 0.5176 wall_ms 25059
law=misspec_step ensemble_v1_grammar_eig exact 109/400 component 109/400 mean_probes_capped 14.57 heldout_log_loss 0.5488 wall_ms 3344
law=misspec_step ensemble_v2_ens_eig exact 96/400 component 96/400 mean_probes_capped 14.57 heldout_log_loss 0.5852 wall_ms 3480
law=misspec_step ensemble_v3_ens_eig_b1 exact 106/400 component 106/400 mean_probes_capped 14.22 heldout_log_loss 0.5798 wall_ms 3060
law=misspec_step ensemble_v4_ens_eig_b025 exact 89/400 component 89/400 mean_probes_capped 14.65 heldout_log_loss 0.5865 wall_ms 3265
law=misspec_saturating fixed_rotation exact 29/400 component 29/400 mean_probes_capped 15.71 heldout_log_loss 0.7604 wall_ms 79
law=misspec_saturating single_only_greedy exact 67/400 component 70/400 mean_probes_capped 14.63 heldout_log_loss 0.7574 wall_ms 800
law=misspec_saturating grammar_greedy exact 104/400 component 110/400 mean_probes_capped 14.30 heldout_log_loss 0.7585 wall_ms 2778
law=misspec_saturating grammar_twin_pairs exact 105/400 component 108/400 mean_probes_capped 14.39 heldout_log_loss 0.7551 wall_ms 20034
law=misspec_saturating ensemble_v1_grammar_eig exact 57/400 component 59/400 mean_probes_capped 15.31 heldout_log_loss 0.7633 wall_ms 3032
law=misspec_saturating ensemble_v2_ens_eig exact 48/400 component 48/400 mean_probes_capped 15.51 heldout_log_loss 0.7774 wall_ms 3041
law=misspec_saturating ensemble_v3_ens_eig_b1 exact 56/400 component 56/400 mean_probes_capped 15.36 heldout_log_loss 0.7795 wall_ms 2904
law=misspec_saturating ensemble_v4_ens_eig_b025 exact 50/400 component 51/400 mean_probes_capped 15.54 heldout_log_loss 0.7714 wall_ms 2950
law=misspec_cliff fixed_rotation exact 35/400 component 35/400 mean_probes_capped 15.65 heldout_log_loss 0.2497 wall_ms 80
law=misspec_cliff single_only_greedy exact 152/400 component 152/400 mean_probes_capped 12.42 heldout_log_loss 0.2726 wall_ms 883
law=misspec_cliff grammar_greedy exact 232/400 component 232/400 mean_probes_capped 10.63 heldout_log_loss 0.2593 wall_ms 2648
law=misspec_cliff grammar_twin_pairs exact 147/400 component 147/400 mean_probes_capped 13.13 heldout_log_loss 0.2443 wall_ms 22802
law=misspec_cliff ensemble_v1_grammar_eig exact 227/400 component 227/400 mean_probes_capped 11.94 heldout_log_loss 0.2758 wall_ms 2828
law=misspec_cliff ensemble_v2_ens_eig exact 215/400 component 215/400 mean_probes_capped 12.35 heldout_log_loss 0.2887 wall_ms 3072
law=misspec_cliff ensemble_v3_ens_eig_b1 exact 218/400 component 218/400 mean_probes_capped 11.98 heldout_log_loss 0.2623 wall_ms 2758
law=misspec_cliff ensemble_v4_ens_eig_b025 exact 214/400 component 214/400 mean_probes_capped 12.53 heldout_log_loss 0.3129 wall_ms 2989
pooled_misspec fixed_rotation exact 81/1600 heldout_log_loss 0.5326
pooled_misspec single_only_greedy exact 402/1600 heldout_log_loss 0.5394
pooled_misspec grammar_greedy exact 584/1600 heldout_log_loss 0.5424
pooled_misspec grammar_twin_pairs exact 424/1600 heldout_log_loss 0.5286
pooled_misspec ensemble_v1_grammar_eig exact 427/1600 heldout_log_loss 0.5556
pooled_misspec ensemble_v2_ens_eig exact 376/1600 heldout_log_loss 0.5797
pooled_misspec ensemble_v3_ens_eig_b1 exact 400/1600 heldout_log_loss 0.5742
pooled_misspec ensemble_v4_ens_eig_b025 exact 366/1600 heldout_log_loss 0.5838
total_wall_s 195.2
```


## Final results (fresh seeds, frozen V1) — VERDICT: FAILURE / REFUTED

Exact command (from `~/workspace/symbol-intelligence-2/rust`,
PATH including `~/.cargo/bin`):

```
cargo run --release -p engine-complexity --example infer_kernel_robust_measure -- final 200
```

Compiled with no warnings. Exact output:

```
mode=final seed=0xf1a15eed trials_per_type=200 budget=16 laws=5 truths=5 pool=sim_candidates
frozen_variant=ensemble_v1_grammar_eig beta=0.5 floor=0.1 selection=grammar_eig
member0_row_max_diff_vs_library=0.000e0
pool_candidates=212 pool_signatures=78 grammar_hypotheses=59 single_hypotheses=14 reference=45
law=matched fixed_rotation exact 62/1000 component 63/1000 mean_probes_capped 15.75 heldout_log_loss 0.4257 wall_ms 200
law=matched single_only_greedy exact 362/1000 component 364/1000 mean_probes_capped 12.61 heldout_log_loss 0.4285 wall_ms 1773
law=matched grammar_greedy exact 498/1000 component 498/1000 mean_probes_capped 11.84 heldout_log_loss 0.4121 wall_ms 6461
law=matched grammar_twin_pairs exact 265/1000 component 266/1000 mean_probes_capped 13.91 heldout_log_loss 0.4195 wall_ms 54341
law=matched ensemble_v1_grammar_eig exact 449/1000 component 449/1000 mean_probes_capped 12.98 heldout_log_loss 0.4408 wall_ms 7564
law=misspec_exp135 fixed_rotation exact 7/1000 component 7/1000 mean_probes_capped 15.97 heldout_log_loss 0.5991 wall_ms 196
law=misspec_exp135 single_only_greedy exact 174/1000 component 175/1000 mean_probes_capped 14.97 heldout_log_loss 0.6030 wall_ms 1915
law=misspec_exp135 grammar_greedy exact 310/1000 component 312/1000 mean_probes_capped 14.19 heldout_log_loss 0.6088 wall_ms 6344
law=misspec_exp135 grammar_twin_pairs exact 210/1000 component 213/1000 mean_probes_capped 15.05 heldout_log_loss 0.5988 wall_ms 49180
law=misspec_exp135 ensemble_v1_grammar_eig exact 135/1000 component 135/1000 mean_probes_capped 15.50 heldout_log_loss 0.6278 wall_ms 7168
law=misspec_step fixed_rotation exact 28/1000 component 28/1000 mean_probes_capped 15.89 heldout_log_loss 0.5170 wall_ms 193
law=misspec_step single_only_greedy exact 288/1000 component 290/1000 mean_probes_capped 13.62 heldout_log_loss 0.5259 wall_ms 1747
law=misspec_step grammar_greedy exact 418/1000 component 420/1000 mean_probes_capped 13.12 heldout_log_loss 0.5323 wall_ms 5847
law=misspec_step grammar_twin_pairs exact 192/1000 component 201/1000 mean_probes_capped 14.91 heldout_log_loss 0.5184 wall_ms 48791
law=misspec_step ensemble_v1_grammar_eig exact 251/1000 component 251/1000 mean_probes_capped 14.49 heldout_log_loss 0.5495 wall_ms 6685
law=misspec_saturating fixed_rotation exact 59/1000 component 59/1000 mean_probes_capped 15.76 heldout_log_loss 0.7641 wall_ms 193
law=misspec_saturating single_only_greedy exact 173/1000 component 185/1000 mean_probes_capped 14.60 heldout_log_loss 0.7559 wall_ms 1863
law=misspec_saturating grammar_greedy exact 294/1000 component 299/1000 mean_probes_capped 14.09 heldout_log_loss 0.7591 wall_ms 6283
law=misspec_saturating grammar_twin_pairs exact 256/1000 component 269/1000 mean_probes_capped 14.42 heldout_log_loss 0.7570 wall_ms 46852
law=misspec_saturating ensemble_v1_grammar_eig exact 170/1000 component 170/1000 mean_probes_capped 15.23 heldout_log_loss 0.7642 wall_ms 6996
law=misspec_cliff fixed_rotation exact 41/1000 component 41/1000 mean_probes_capped 15.84 heldout_log_loss 0.2506 wall_ms 194
law=misspec_cliff single_only_greedy exact 379/1000 component 379/1000 mean_probes_capped 12.38 heldout_log_loss 0.2722 wall_ms 1596
law=misspec_cliff grammar_greedy exact 565/1000 component 565/1000 mean_probes_capped 11.18 heldout_log_loss 0.2582 wall_ms 5105
law=misspec_cliff grammar_twin_pairs exact 364/1000 component 364/1000 mean_probes_capped 13.27 heldout_log_loss 0.2448 wall_ms 43788
law=misspec_cliff ensemble_v1_grammar_eig exact 550/1000 component 550/1000 mean_probes_capped 12.39 heldout_log_loss 0.2775 wall_ms 5849
pooled_misspec fixed_rotation exact 135/4000 heldout_log_loss 0.5327
pooled_misspec single_only_greedy exact 1014/4000 heldout_log_loss 0.5393
pooled_misspec grammar_greedy exact 1587/4000 heldout_log_loss 0.5396
pooled_misspec grammar_twin_pairs exact 1022/4000 heldout_log_loss 0.5297
pooled_misspec ensemble_v1_grammar_eig exact 1106/4000 heldout_log_loss 0.5548
total_wall_s 317.1
```


### Criterion adjudication (pre-registered clauses)

1. Pooled misspecified log-loss: ensemble 0.5548 vs single-only
   0.5393 — ensemble worse by 0.0155. **FAIL.**
2. Per-law vs single-only: exp135 0.6278 vs 0.6030, step 0.5495
   vs 0.5259, saturating 0.7642 vs 0.7559, cliff 0.2775 vs
   0.2722 — beats single-only on 0 of 4 laws (needed >= 3).
   **FAIL.**
3. Matched exact: ensemble 449/1000 vs grammar 498/1000 minus
   3% relative = 483.1 — below the tolerance band (**FAIL**);
   above single-only 362/1000 (that sub-clause passes).

Verdict: **failure**. Law-ensemble averaging as specified does
not fix kill criterion 1; it makes misspecified predictive
log-loss worse than both single-only and grammar, on every
misspecification law tested, at tuning and final seeds alike.
The kill gate stays closed; criteria 2-3 remain untested and v2
was not in this suite. `infer_kernel` remains
disabled/diagnostic only.

### Why it failed (measured mechanism, not speculation)

V1's probe selection is grammar EIG, so its probe sequence
matches grammar_greedy's until the stopping rule diverges; the
entire gap is posterior/predictive averaging. Members with
different strict-law slopes explain the same outcomes with
different programs (slope trades off against load/capacity), so
member posteriors concentrate on different hypotheses and the
averaged posterior dilutes p(truth) below the 0.5 exact-location
threshold: exp135 exact 135/1000 vs grammar 310/1000 on
essentially the same probes; matched 449/1000 vs 498/1000.
The predictive mixture over disagreeing hypotheses and laws is
flatter than the true reference rows, so held-out log-loss
worsens even though pooled misspec exact (1106/4000) still beats
single-only (1014/4000) and twins (1022/4000). Weight learning
at beta 0.5 with a 0.10 floor is too slow/weak to discard bad
members within 16 probes; tuning V3 (beta 1.0, floor 0.05) was
also worse than single-only pooled (0.5742 vs 0.5394), and
ensemble-EIG selection (V2/V4) was worse still, so this is not
one bad hyperparameter: posterior averaging over laws that
disagree about *which program* is the problem, at this budget,
costs more than the overconfidence it removes. The
pre-declared refutation cases materialized: matched cost
(log-loss 0.4408 vs grammar 0.4121) and cliff dilution
(0.2775 vs grammar 0.2582, vs single 0.2722).

What still works in this suite: twin pairs again have the best
pooled misspecified log-loss (0.5297, beating single-only
0.5393 and grammar 0.5396) and the best or near-best per-law
log-loss on exp135 (0.5988), step (0.5184) and cliff (0.2448),
at the known matched-exact cost (265/1000). Grammar exact
location dominates under step (418/1000) and cliff (565/1000).
Any successor design (e.g. members varying only profile/epsilon
at fixed slope so members agree on the program; predictive-only
averaging with base-posterior stopping; faster stacking
weights) needs its own pre-registration and fresh seeds; none
was run here, exploratory or otherwise.

### Seed-scheme caveat (inherited from v3, verified)

Per-trial seeds differ only in low bits
(`base ^ law<<48 ^ truth<<32 ^ trial ^ 0x9E3779B9`, the v3
scheme plus law index). Verified by replicating the xorshift:
the first uniform of every trial within a (law, truth) cell is
identical to within 1.3e-8 across all 200 trials, so the first
probe outcome is effectively one shared draw per cell; from the
second draw on, streams spread over the full unit interval.
Paired strategy comparisons on identical streams remain valid,
but absolute levels carry extra seed-to-seed variance beyond
binomial n (e.g. grammar exp135 exact 310/1000 here vs 222/1000
in v3 at seed 0xC0FFEE, and 84/400 at tuning seeds). A future
suite should mix the trial index through splitmix64 before
seeding; that is a library change outside this team's files.

### Limits

Synthetic evidence only, as pre-registered: grammar-generated
truths, invented laws, abstract loads, no real-model claim.
Ensemble wall time per 1000 trials/law was ~5.8-7.6 s vs
grammar ~5.1-6.5 s and twins ~44-54 s (contended machine;
ratios indicative only). No headline ruler/task/scoring was
touched; only the two owned files were created.
