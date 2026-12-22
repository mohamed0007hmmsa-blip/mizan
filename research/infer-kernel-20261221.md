# Compositional intervention inference kernel (v3) — 2026-12-21

## Why v1/v2 could not infer composite weakness

- v1 `bayes_select`: fixed likelihood templates, blind to level/intent;
  disabled by measured evidence (held-out log-loss 1.578 vs base 1.011).
- v2 `infer_select`: feature-conditional single-trait hypotheses with
  hand-coded shifts, robust/forgetting posterior, calibration, lookahead.
  Better inference, but its hypothesis space contains only single named
  traits. A weakness that engages only when two loads combine
  (language+noise, depth3d+rotation3d, symmetry+nesting) is not
  representable, so probe choice cannot identify it; the posterior can
  only crown a wrong single trait or Unknown. Lean refutation:
  `InferKernel.refute_single_only_invisible_composite`.

## What v3 is (`crates/engine-complexity/src/infer_kernel.rs`)

1. **Program hypotheses over generalized load atoms** (language, noise,
   symbol_binding, spatial, symmetry, depth3d, rotation3d, nesting,
   memory, relation). Grammar = no-weakness + form + content + every
   single + every conjunctive pair (`min(x_i,x_j)` activation) + Unknown
   = 59 hypotheses for 10 atoms, `4 + n + n(n-1)/2` in general. MDL prior
   `exp(-0.7 * program_length)`; Unknown prior weight 1.
   A new modality enters as new atoms/candidate features only.
2. **Intervention twins jointly scored**: `select_twin_pair` maximizes
   joint information `I(H;Y1,Y2)` within a matched counterfactual family.
   Myopic selection is refuted in general (XOR: 0 + 0 alone, 1 jointly).
3. **EPIG-style targeted value** (optional): top-k by EIG re-ranked by
   mean mutual information with outcomes on a reference set.
4. **Exact equivalence compression**: identical feature/cost/risk
   signatures share one evaluation; representative is the feasible
   lowest id, so the argmax (tie-break included) is exact, proven in
   `lean/InferKernel.lean` (`compression_preserves_max`) and tested
   against uncompressed selection on a 5,000-candidate pool.
5. Same separation contract: diagnostic discovery only, behind the
   existing kill gate, headline/locked-confirmation rejected. Optional,
   never mandatory. Not wired into any headline path.

## Measured simulation (identical pools/budgets, budget 16 probes)

Command: `cargo run --release -p engine-complexity --example
infer_kernel_measure 200 16` (200 trials/type x 5 truth types = 1000
trials/strategy; truths: language+noise, depth3d+rotation3d,
symmetry+nesting, spatial, no_weakness; locate = argmax is exact truth
with posterior >= 0.5).

Matched (truth from the v3 grammar; favours v3 by construction):

| strategy | exact located | mean probes capped | held-out log-loss |
|---|---|---|---|
| fixed_rotation | 78/1000 | 15.68 | 0.4240 |
| single_only_greedy | 356/1000 | 12.69 | 0.4284 |
| grammar_greedy | 504/1000 | 11.85 | 0.4118 |
| grammar_twin_pairs | 274/1000 | 13.86 | 0.4192 |

Misspecified (different strict law `exp(-1.35*load)`, rotated profile;
the informative scenario):

| strategy | exact located | mean probes capped | held-out log-loss |
|---|---|---|---|
| fixed_rotation | 25/1000 | 15.90 | 0.5994 |
| single_only_greedy | 203/1000 | 14.43 | 0.6014 |
| grammar_greedy | 222/1000 | 14.74 | 0.6095 |
| grammar_twin_pairs | 244/1000 | 14.89 | 0.5953 |

Reading, honestly: grammar representation is the big matched gain
(504 vs 356 exact, +41.6% relative; 6.5x fixed). Under misspecification
the gain shrinks (222 vs 203) and grammar held-out log-loss is *worse*
than single-only (0.6095 vs 0.6014): a richer grammar overfits a wrong
likelihood law. Twin pairs hurt when the model is right (274 vs 504:
control probes spend budget) and help when it is wrong (244 vs 222
exact, best held-out log-loss 0.5953). Twins are insurance, not a free
win. None of this is real-model evidence; it is synthetic-agent
evidence with stated truth families.

## Measured selection speed (exact compression)

Pools of seed-duplicated descriptors over 54 signatures, same
posterior, argmax asserted identical to uncompressed:

| pool | classes evaluated | compressed | uncompressed | wall speedup |
|---|---|---|---|---|
| 10,000 | 54 | ~1.4 ms | ~112 ms | ~76-121x |
| 100,000 | 54 | ~13 ms | ~1.27 s | ~99x (one contended run 20x) |
| 1,000,000 | 54 | ~225-595 ms | not run | evaluation count 18,518x fewer |

Evaluation-count ratio is exactly pool/classes (185x at 10k, 1,852x at
100k, 18,518x at 1M). Wall speedup is smaller because scanning/hashing
the pool is O(pool) and cannot be compressed away. A universal
million-fold claim is refuted (`refute_universal_speedup`): distinct
signatures compress to themselves, ratio 1. Large ratios exist only
where duplication exists, which generated seed pools have by design.

## Information bound (why "millions of times smarter" is not claimed)

One query yields at most log2(6) ~ 2.58 bits with six deviation
outcomes; binary strict yields at most 1 bit. Rich outcomes therefore
buy at most ~2.6x information per query over binary, realistically far
less. Distinguishing M profiles needs Omega(log M / bits-per-query)
queries for any selector. Literature context: Fluid Benchmarking
reported 50x fewer items on MMLU with IRT + dynamic selection
(arXiv:2509.11106); LEGO-IRT reported stable estimates with 3% of items
(arXiv:2510.04051). Those are context-specific, against saturated
fixed batteries, and are not transferable promises for Mizan.
EPIG: Bickford Smith et al., AISTATS 2023. Causal BOED: Zemplenyi &
Miller, Bayesian Analysis 2023. Modern BED review: Rainforth et al.,
Statistical Science 2024.

## Lean (`lean/InferKernel.lean`, 16 theorems, zero sorryAx)

Proven: pair-count quadratic form; MDL price multiplicative/monotone;
compression preserves pool maximum score; duplication counting bound;
indistinguishable hypotheses keep prior ratio forever.
Refuted: universal million-fold speedup; myopic selection sees XOR
twins; single-only grammar represents composite weakness; pair-greedy
is batch-optimal. Outcome-sequence counting bound stated.
Not proven: Rust-Lean correspondence (tested), atom validity
(construct validity), calibration, hH.

## Kill criteria before any enablement

v3 stays disabled behind the kill gate until, on pre-registered
evidence: (1) misspecified-suite held-out log-loss beats v2 and
single-only, not only matched simulation; (2) fresh-seed diagnostic
arm vs fixed arm on a real model at equal budget locates weakness
with fewer probes; (3) leave-one-branch-out transfer is not negative.
Until then it is an optional diagnostic instrument with measured
synthetic gains and measured synthetic failure modes, nothing more.
