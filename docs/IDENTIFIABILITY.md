# Identifiability: when can capability be separated from memorization and shortcut?

Integrated 2026-12-23 from the modern-math round, team 2
(`lean/Identifiability.lean`, 47 theorems, Lean 4.36.0 core only;
mirror code + tests in `crates/engine-audit/src/identifiability.rs`,
correspondence tested, not extracted). This is a **conditional
strengthening, not a discharge**: sculpting stays 28/73, the 12
conditions stay 0/12 closed, and no premise-registry leaf moves (see
"Registry mapping" below). Nothing here measures a real model.

## The model (declared scope)

A model has latent triple `(L, m, a)`: general capability,
memorization/contamination, shortcut. A task with loading row
`(p, q, r)` has mean score `p*L + q*m + r*a`. Linear, additive,
time-invariant; integer grid in Lean (the implication directions
proved also hold over rationals/reals). Interactions, within-battery
drift, and nonlinear shortcuts are outside this model.

## Sufficient conditions (proved)

- **Kernel criterion, both directions** (`kernel_iff_identifiable`):
  the latents are identifiable exactly when no nonzero latent
  direction is invisible to every task.
- **Contrast / anchor** (`LIdentifiable_of_contrast`,
  `identifiable_of_contrasts`, `triangular_identifiable`,
  `anchor_identifiable`): if contrast weights exist whose combined
  loading is `(t, 0, 0)`, `t != 0` — some weighted combination of
  tasks cancels the `m` and `a` loadings and keeps `L` — then `L` is
  separable. `L` alone needs only that one contrast, not full rank
  (`L_identifiable_not_full_example`: `L`-identifiable but not fully
  identifiable). A triangular design (pure-`L` anchor task, then
  `L+m`, then `L+m+a`, nonzero diagonal) suffices for all three.
- **Determinant** (`identifiable_of_det_ne_zero`,
  `LIdentifiable_of_det_ne_zero`, all 9 adjugate identities): for 3
  tasks, a nonzero determinant of the loading matrix supplies the
  contrasts (Cramer). The mirror code computes the determinant,
  the adjugate contrast weights, and exact rational recovery
  (`det3`, `contrast_weights`, `recover_exact`).
- **Stability** (`contrast_noise_bound`): bounded per-task noise is
  amplified by at most the sum of absolute contrast weights (per
  unit determinant in the mirror code, `l_noise_amplification`).
  Near-collinear loadings force large weights: measured exactly,
  adversarial ±1 noise gives max `|Lhat - L| = 21/10` for the
  near-collinear design `[(10,10,0),(10,11,0),(0,0,1)]` vs `1` for
  the anchor design. "Identifiable in principle" can be unusable.

## Impossibility (proved refutations, kept beside the positives)

- **Proportional column** (`not_LIdentifiable_of_m_collinear`,
  `not_LIdentifiable_of_a_collinear`): if the memorization (or
  shortcut) loading is `k` times the capability loading, `k != 0`,
  on **every** task, `L` is not identifiable no matter how many such
  tasks are added. Profile diversity (rank), not task count, is the
  binding constraint. The mirror code flags exactly this case
  (`l_impossible`); a zero determinant is *not* flagged as
  impossibility, because `det = 0 => not identifiable` over the
  rationals, though standard, is not formalized here.
- **No capability loading** (`not_LIdentifiable_of_no_L_loading`),
  **one scalar score** (`single_task_not_identifiable`,
  `unconditional_identifiability_false`), and the **mimic**
  (`mimic_same_score`: `L=0, m=a=10` ties `L=20, m=a=0` on total
  score) are refuted as identification routes.
- **Overlapping support** (`overlapping_support_no_exact`,
  `two_outcome_no_exact_decoder`): exact finite-sample separation is
  false when outcome distributions overlap; some positive-weight
  outcome is misclassified by every decoder.

## Sample complexity (proved bounds + measured sharp scale)

- **Le Cam two-point, count form** (`lecam_two_point`,
  `lecam_both_errors_small`): error counts sum to at least `T - D`,
  so some error is at least `(T - D)/2`.
- **Hybrid bound** (`hybrid_bound`, `sample_lower_bound_hybrid`,
  `sample_lower_bound_numeric`): `n` tasks each moving counts by at
  most `d` need `n*d >= T - 2E` for both errors `<= E`. This linear
  bound is **loose**: at per-task separation `delta = 1/20` it only
  forces `n >= 18`, while the exact measured threshold for 5%
  two-hypothesis average error is `n* = 1079` (and `267` at
  `delta = 1/10`, `64` at `delta = 1/5`; ratios 1079/267 and 267/64
  in the predicted inverse-square band). The sharp `1/delta^2` law
  is measured exactly in the isolated simulation, **not** proved in
  Lean (it needs KL/Pinsker machinery). Sample budgets must use the
  `1/delta^2` scale; a budget built on the linear bound would be
  optimistic by about 60x at `delta = 1/20`.
- **Fano counting core** (`exact_identification_needs_patterns`,
  `no_exact_id_64_from_5_binary`): exact identification of `M`
  latent combinations from `B` outcomes needs `M <= B`
  (pigeonhole proved from scratch), so `n` binary tasks need
  `2^n >= M`. Entropy-form Fano is not formalized. Mirror code:
  `fano_min_binary_tasks` (thresholds `n = 3, 6, 9, 12` for
  `s = 2, 4, 8, 16` values per latent).

## Exact simulation numbers (isolated round, exact arithmetic)

- Collinear design: partner `(L+1, m-1, a)` collides on all tasks for
  343/343 latent triples; anchor design recovers exactly 343/343.
- Le Cam identity holds in 700/700 grid cells.
- Determinant nonzero for 1,647,744 / 1,953,125 = 84.36% of all 3x3
  matrices with entries in -2..2 (exact enumeration; the mirror
  Rust test re-enumerates all of them and recovers exactly whenever
  `det != 0`).
- One sealed prediction (P5 as sealed) was killed by a preregistration
  grid-size design error and is recorded as killed in the isolated
  round; its post-preregistration extension above passes. Toy
  Bernoulli/loading model only: `delta`, loadings, and noise are
  chosen, not measured on a real model.

## Registry mapping (why no leaf moves)

Relevant 12 conditions: C2 (contamination/memorization), C3 (known
shortcuts), C6 (hH generalization), C7 (unknown shortcut), C10
(information/sample budget). Relevant sculpting leaves include
2.2.3, 2.2.4, 4.2.1, 4.2.2, 4.2.3, 8.2.3. **None moves.** No leaf
states these abstract sufficient conditions, and the leaves as
worded are about *real* loadings / real models: no real loading
matrix, anchor existence, contrast weights, noise bound, or
per-task separation has been measured. Binding the abstract
theorems, the mirror code, or its tests to those leaves — even as
`partial` — would repeat the mechanism-is-not-measurement gaming
the premise registry explicitly refuses. The registry therefore
records this file in note-only appends on the relevant unlinked
leaves; statuses and links are unchanged (bound stays 23/73,
unlinked stays 38).

What would actually discharge something: measure a real branch
loading matrix on at least two real model families, exhibit an
`L`-contrast with small weights (or prove none exists for the
current branches, which would itself be a finding), and measure
per-task separation `delta` so the `1/delta^2` budget fits C10.

## Design criteria handed to the engine

1. Report per-branch contrast weights / conditioning, not only
   scores; near-collinear branches amplify noise.
2. Adding tasks with the same loading profile cannot fix
   collinearity; diversify profiles (rank) first.
3. Size sample budgets on the `1/delta^2` scale, not the loose
   linear hybrid bound.
