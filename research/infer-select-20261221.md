# Generalized weakness inference v2 (infer_select) — 2026-12-21

Local only, NOT published. No model/API calls. Optional and
disabled: same kill gate and purpose separation as v1
(`bayes_select`); headline and locked confirmation rejected;
on `SelectorKilled` the caller keeps fixed-offset order.
This round does not enable anything.

## Why v1 could not infer (measured, prior round)

Templates ignored probe level/intent; one hypothesis set was
forced across heterogeneous branches; static posterior cannot
track drift; misspecified templates concentrate on wrong named
hypotheses. Held-out log-loss 1.578 vs base-rate 1.011
(`bayes-select-wiring-20261221.md`).

## What v2 changes (`crates/engine-complexity/src/infer_select.rs`)

1. Feature-conditional likelihoods: hypothesis = trait
   (pattern, branch scope, difficulty threshold, non-strict
   outcome profile); candidate = features (branch, pattern,
   level, intent Target/Away/Ease/Harden/Generic). Strict
   probability is logistic in threshold-minus-level; pattern
   engagement boosts PatternMatch mass. Probe placement is
   now information.
2. Robust update: contamination mixture (epsilon, default
   0.05) with a base outcome distribution bounds the
   single-reply log-likelihood ratio
   (`max_single_reply_log_shift`, finite iff epsilon > 0);
   forgetting gamma (default 0.92) discounts old evidence
   toward the prior so a switching weakness is trackable.
3. Per-branch posteriors + calibration layer (temperature,
   base-rate mixture, epsilon, gamma) grid-fitted on a train
   sequence by prequential log-loss (`fit_calibration`),
   judged on held-out sequences.
4. Optional two-step lookahead
   `EIG(c) + 0.7 * E_o[max_c' EIG(c'|o)]` over greedy top-k.
   Selection probability logged (1.0, deterministic argmax).

## Simulation (release example, reproducible)

`cargo run --release -p engine-complexity --example infer_sim 200 16`
Budget 16 probes, locate = argmax = current truth with
posterior >= 0.5. 5 true types x 200 = 1000 trials per
scenario (OOM: 200). Fixed rotation is judged by the v2
posterior so ordering is the only difference; v1 uses its own
template posterior. Matched truth is generated from the v2
feature model and FAVOURS v2 by construction — the other
three scenarios are the informative ones.

- Matched: fixed 946/1000 (8.26 probes), v1 581/1000 (8.14),
  v2 greedy 998/1000 (2.38), v2 lookahead 999/1000 (2.43).
- Misspecified (true threshold 6 lower, profile rotated):
  fixed 555/1000 (12.14), v1 657/1000 (8.17),
  v2 greedy 770/1000 (7.50), v2 lookahead 767/1000 (7.41).
- Drift (weakness pattern switches at half budget; locate
  only counts after the switch for weakness types):
  fixed 839/1000 (10.94), v1 381/1000 (12.45),
  v2 greedy 916/1000 (6.77), v2 lookahead 920/1000 (6.80).
- Out-of-model law [50,400,50,50,400,50] per-mille:
  fixed 200/200 (2.16 probes), v1 94/200 (13.44),
  v2 greedy 190/200 (7.34), v2 lookahead 200/200 (5.30).
  Refutation inside the win: fixed rotation locates Unknown
  FASTER than v2 here; lookahead helps OOM (+10/200) but is
  within noise elsewhere (+1, -3, +4 per 1000). Two-step
  lookahead is not proven worth its compute yet.

## Calibration on saved Sol replies (exploratory, not clean)

`tools/infer_calibration_check.py`, same data/split as v1
check: 325 rows = 108 scored + 109 provider-error excluded
(never zero) + 108 unscored duplicates; train 54 / test 54.
Same v1 template rows, isolating inference changes.

- Base-rate test log-loss 1.0114; v1 1.5776.
- v2 fitted on train only (temperature 0.5, mixture 0.6,
  epsilon 0.1, gamma 1.0; train log-loss 1.0206):
  per-branch test log-loss 0.9680 (gain +0.043 vs base,
  +0.610 vs v1). Same params, one global posterior: 1.0975,
  worse than base — per-branch factorization is load-bearing.
- NOT a clean held-out pass: design/grid chosen after the v1
  failure was known and an exploratory prototype saw test
  numbers during development. n=54 test, one model, zero
  observed PatternMatch. This shows the mechanism *can*
  calibrate; enablement still requires fresh labelled
  replies across >= 2 models and all kill clauses re-run at
  the predeclared bars. Selector remains DISABLED.

## Proofs (`lean/BayesSelect.lean` §8, five new theorems)

Standalone Lean 4.36.0 exit 0, `#print axioms` no sorryAx
(propext / Quot.sound / none). New: contamination mixture
lower bound (one reply cannot zero a hypothesis with positive
base), upper bound (single-reply ratio bounded), forgetting
shrink stays positive, refutation that iterated shrink erases
a 1,000,000 weight below 10 in 20 steps (gamma is a trade-off),
calibration mixture preserves normalization (integer model).
Rust<->Lean correspondence is tested, not proven.

## Tests

- infer_select unit tests 6/6: level/engagement move rows;
  bounded influence; forgetting tracks a pattern switch that
  the static posterior misses (refutation included);
  calibration fit beats raw on held-out synthetic shifted
  sequence; gated entry rejects headline + killed evidence;
  simulation smoke across 4 scenarios.
- `tools/test_infer_calibration_check.py` 1/1 pins numbers
  and honesty flags (clean_heldout=false, enabled=false).

## Novelty, honestly

Components are classical: logistic IRT-style response curves,
robust/power posteriors with contamination and forgetting,
temperature scaling, BALD-style lookahead, per-group
hierarchical factorization. No new mathematics is claimed.
The contribution is composition inside Mizan's contract —
certified fresh tasks, deviation-outcome alphabet, kill gate,
purpose separation, logged propensity — plus measured
refutations of where it still loses (fixed rotation on OOM
probe count, lookahead within noise, forgetting erasure,
calibration not yet cleanly held out). It does not prove
anything about general capability; hH remains unproven.

## Next step to enable (unchanged bars)

Fresh labelled per-pattern deviation outcomes across >= 2
models; fit calibration on train, judge on untouched held-out;
re-run every kill clause at predeclared bars (simulation
>= 15% fewer probes or >= 10pp, held-out gain > 0, Unknown
rise, ablation, separation). Until then fixed order stands.
