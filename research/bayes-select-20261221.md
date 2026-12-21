# Deviation-Outcome Bayesian Selector (DOBS) — 2026-12-21

## What was built (local, not yet published)

- `crates/engine-complexity/src/bayes_select.rs`: posterior over
  weakness hypotheses (mandatory `Unknown`), deviation-outcome
  alphabet (Strict/FormOnly/ContentLow/ContentHigh/PatternMatch/
  Other; provider rows never an outcome), per-mille likelihoods
  with epsilon floor, expected-information-gain selection minus
  declared cost/shortcut-risk penalties, hard quota + fresh-seed
  feasibility, logged selection probability. Discovery only:
  never headline, never locked-confirmation selection.
- `lean/BayesSelect.lean`: 9 theorems, compiles standalone,
  `#print axioms` shows no `sorryAx` (propext/Quot.sound only).
  Includes refutations: no-Unknown concentration, greedy !=
  batch-optimal, misspecified-likelihood argmax.
- Tests: 6/6 in-module, including a deterministic synthetic
  simulation identifying a planted symmetry weakness within 12
  probes. This is a smoke simulation, NOT the kill-condition
  comparison below.

## Why

Selection was the weakest algorithmic layer: staircase sees one
bit (strict pass/fail), targeted probes use fixed +/-2 offsets,
and the rich deviation vector never influenced which task comes
next. DOBS makes selection a function of a posterior predicting
the full deviation outcome; contract is branch-agnostic, so it
multiplies every branch and future modalities supply only an
outcome mapping + likelihoods.

## Honesty / novelty

Components are classical (Bayesian active learning, CAT/IRT,
Q-matrix-like diagnostic classification). Novelty is composition
only: deviation-outcome likelihoods + certified fresh generation
+ quota/shortcut constraints + locked-confirmation separation.
Likelihood templates are declared parameters, not calibrated.

## Predeclared kill conditions (not yet run)

1. Simulation vs current heuristic at equal budgets (20/40
   probes, >=3 synthetic weakness types): DOBS must reach
   either >=15% fewer probes to locate OR >=10pp higher
   identification accuracy, else demote to labelled diagnostic.
2. Held-out log-loss on saved real replies not better than
   base-rate + staircase prediction: templates rejected.
3. `Unknown` posterior does not rise under out-of-model
   synthetic weakness: design refuted as specified.
4. Deviation-outcome ablation shows no gain over pass/fail-only
   EIG: central claim refuted; keep simpler selector or none.
5. Any headline contamination, unlogged selection probability,
   or confirmation selection by DOBS: gate failure, revert.

Until 1-4 run, DOBS is not wired into the attack loop.

## Atlas impact fix in the same round

`tools/code_atlas.py::impact`: full-path queries missed the
exact arm and substring-matched symbol nodes first seen in that
file (its dependencies), so reverse impact reported dependents
that were really dependencies. Measured: ui.rs depth-2 impact
70 files / fuzz score 51 before; 3 files / score 38 after.
shortcut_gate 51 -> 44, diversity 50 -> 46. Corrected top
fuzz priorities: scoring 48, drawing/custom/semantic 47,
diversity 46. Regression test added; atlas tests 33/33.
The earlier "ui/shortcut/diversity are top priorities" claim
was an artifact of this bug and is retracted.
