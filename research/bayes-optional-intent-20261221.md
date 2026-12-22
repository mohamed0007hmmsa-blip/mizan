# Bayes selector: optional experimental mode + intent-aware model averaging — 2026-12-21

Local only, NOT published. No model/API calls. Mohamed's rule:
the selector stays **experimental and optional, never
mandatory**; attack discovery is where it earns its keep, and
it keeps developing until the evidence passes. Headline ruler
and locked confirmation are untouched in every mode.

## What changed

1. **Optional experimental mode** (`bayes_select::DiagnosticMode`,
   `order_optional_diagnostic`,
   `error_patterns::adversary_next_round_bayes_optional`).
   Default remains fixed-offset order. With explicit opt-in the
   selector may reorder the same diagnostic probes while
   kill-gate evidence is still failing; the plan is labelled
   `optional_experimental`, `experimental: true`, kill reasons
   stay reported, selection probability logged. Headline and
   locked-confirmation purposes are rejected even with opt-in
   (Rust tests + Lean §9). This is how fresh labelled attack
   data is gathered without pretending the gate passed.
2. **Intent-aware templates** (`ProbeKind` Eased/Hardened/Away/
   Matched, `template_likelihood_kind`). v1 scored eased,
   hardened and away probes as if matched — the largest
   measured inference error (below). Away turns a targeted
   weakness row into its other-target row (PatternMatch mass
   550 -> 30 per-mille).
3. **Model averaging over intent-effect strength**
   (`Hypothesis::Scaled`, `STRENGTH_GRID = [0, 500, 1000]`,
   `expand_strength_grid`, `marginal_probabilities`). The
   posterior averages over "intent does not matter / half /
   full declared effect" instead of betting on one guessed
   size. The attack loop now builds candidates with each
   probe's real intent and reports marginal probabilities.
4. **Optional forgetting** (`Posterior::discount`, gamma in
   (0,1], opt-in only): power posterior toward uniform so a
   moved weakness can be re-located.
5. **Calibration variants** in `tools/bayes_calibration_check.py`:
   per-branch base-rate baseline, warm start, pattern-mass
   marginalization, branch-blend and gamma curves, nested
   split parameter choice, reverse split.

## Intent simulation (exact counts, budget 20, 5 types x 200 = 1000)

Truth generated from the declared intent profiles at effect
strength 0 / 600 / 1000 / 1400 per-mille of the declared
transform. This measures robustness to effect-size
misspecification, not calibration on real models. Candidate
plan shape is the real one (per pattern eased/hardened/away +
generic hardened; no matched probe offered).

- Strength 0 (intent does not matter): fixed 954/1000
  (5.63 probes to locate), level-blind v1 973 (3.74),
  model-averaged 979 (4.19), pass/fail ablation 772 (11.57).
  Model averaging does not collapse when there is no effect;
  it pays a small probe overhead vs level-blind.
- Strength 600: fixed 900 (7.83), blind 742 (6.59),
  model-averaged 934 (6.19), pass/fail 704 (13.57).
- Strength 1000 (declared exact): fixed 802 (9.57),
  blind 396 (9.74), model-averaged 869 (8.09),
  pass/fail 641 (14.64). Level-blind v1 collapses; intent is
  the load-bearing feature.
- Strength 1400 (effect stronger than declared): fixed 673
  (11.90), blind 220 (13.22), model-averaged 744 (10.63),
  pass/fail 529 (16.13).
- Drift (true type switches to beta at probe 20, budget 40,
  1000 trials): static posterior 586/1000 final argmax,
  gamma 0.94 forgetting 753/1000. Forgetting is a trade-off
  (Lean refutation: iterated shrink erases), hence opt-in.

Refutations kept: at strength 0 level-blind locates faster
than model-averaged (3.74 vs 4.19 probes); the declared
profiles are invented parameters, so simulation gains are
conditional on intent really moving outcomes — which the
level ladders suggest but no labelled eased/hardened/away
outcome set on disk yet proves.

## Held-out calibration variants (saved Sol wave-1, train 54 / test 54)

Kill clause 2 unchanged and still FAILED: selector 1.5776 vs
global base rate 1.0114. Variants (test log-loss):

- Per-branch base rate (alpha=1): 1.0034 — branch identity is
  predictive; this is now the stronger baseline to beat.
- Warm start from train posterior: 1.6000 (worse; train
  posterior concentrates on Weakness(other) 0.986).
- Pattern-mass merged into ContentHigh, warm: 1.4175.
- Warm + branch blend curve w=0/.25/.5/.75/1:
  1.6000 / 1.2805 / 1.1352 / 1.0511 / 1.0034 — monotone:
  the selector predictive adds nothing on this data; nested
  split inside train picks w=0.75 without touching test.
- Warm + gamma curve 1/.98/.95/.9: 1.6000 / 1.5429 /
  1.4526 / 1.3667 — forgetting helps here too, still loses.
- Reverse split: selector uniform 1.4920 vs global base
  1.0719, branch base 1.0583, warm+blend 0.5 1.1281.

Independent check of the parallel v2 (`infer_select`,
`research/infer-select-20261221.md`): reran
`tools/infer_calibration_check.py` + its test 1/1 — v2
per-branch fitted test log-loss 0.9680 (gain +0.043 vs base),
global posterior 1.0975, `clean_heldout: false`,
`selector_enabled: false`. Numbers reproduce; the honesty
flags are correct. Per-branch factorization is load-bearing
in both implementations.

## Gates

- bayes_select tests 15/15 (4 new: optional opt-in/separation,
  intent rows/strength-0 identity/away collapse/marginal,
  intent simulation, discount drift).
- error_patterns bayes plan test 1/1 extended: default fixed,
  opt-in experimental permutation with kill reasons retained,
  kill-gate mode labelled.
- Python calibration tests 2/2 with variant numbers pinned.
- Lean `BayesSelect.lean` 22 theorems (4 new §9), standalone
  exit 0, `#print axioms` no sorryAx; `lean/count.sh` INDEX
  match (54 files / 2675 theorems corpus-wide at check time).
- rustfmt clean on both edited Rust files.

## What is NOT proven / not enabled

- Kill gate still fails (held-out clause); standard diagnostic
  policy remains fixed order. Optional experimental ordering
  is opt-in discovery only, never headline/confirmation.
- Intent profiles/strength grid are declared, not fitted;
  no labelled eased/hardened/away outcomes across >= 2 models
  exist on disk yet. Optional mode is the instrument to
  collect them; enablement still requires every kill clause
  re-run at predeclared bars on fresh held-out data.
- Simulation truth comes from declared profiles; gains are
  conditional, not evidence about real models. hH unproven.
- Publish evidence packet is stale after this round (parallel
  publish freeze excluded these files); next publish must
  refresh the packet covering them, quiet tree, live approval,
  file-by-file readback + CI before any completion claim.
