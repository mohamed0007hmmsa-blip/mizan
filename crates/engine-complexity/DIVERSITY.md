# Generator diversity — measured evidence (2026-12-19)

Reproduce: `cargo run --release -p engine-complexity --example diversity_measure`
Tests listed 2026-12-20 (`cargo test -p engine-complexity
--lib diversity -- --list` / `--test diversity_adversarial
-- --list`, listed in the docs refresh, not re-run there):
17 lib tests matching `diversity`, 10 `diversity_adversarial`
tests. (Earlier wording said 10 and 7.) Implementation: `src/diversity.rs`;
extra rule kinds: `crates/engine-generation/src/drawing.rs`
(`PropagationOptions::extra_rule_kinds`).

## Baseline defect (naive default sampling, seeds 0..240)

240/240 issued, but only 225 distinct exact tasks (duplicate rate 0.0625
across different seeds), 71 structural fingerprints, 2 parameter
combinations. Family entropy 0.998 bits (2/6 families, HHI 0.502), shape
entropy 0 (1/10), one size (13x13), rule kinds 6/11, colours 4/8,
symbols 4/8, mean pairwise similarity 0.4823, max 1.0. Fresh seeds do
not imply fresh tasks. (Re-measured 2026-12-19: identical numbers —
the default generator path is unchanged by the extra-kinds work below.)

## Stratified diverse batch (same count, 240)

240 attempted, 240 issued, 0 rejected, 0 duplicates, 206 structural
fingerprints, 45 combinations (combo entropy 5.486 bits, effective
44.83, HHI 0.022). Families 6/6 (H 2.507, HHI 0.184), sizes 5, rule
kinds **11/11** (presence entropy 3.338 bits, effective 10.11, HHI
0.104; occurrence entropy 2.719, effective 6.58), colours 8/8 and
symbols 8/8 via palette rotation, mean similarity 0.2601, max 0.8799
(ceiling 0.90 enforced), proven-unique rate 1.0, mean position-rule
fraction 0.180 (baseline 0.277). A second seed (120 tasks, 46
combinations, 114 structural) and a rectangular batch (90 tasks, 5
aspect ratios, 45 combinations, 86 structural) also reach 11/11 with
yield 1.0 in both.

Privileges are never traded for diversity: every issued task passes
the re-checked gate (propagation-proven unique, position fraction
< 0.5, filled floor, ideal satisfies all rules). Failed strata and
shortfalls are reported, never filled with weaker tasks.

## Rule-kind gap closed (2026-12-19), with its exact limits

Why it existed: propagation candidates emit only 8 kinds (symmetry,
tiling, construction, equal_division, count, adjacency_ban, position,
exclusion); `percentage`, `mixed` and `adjacency_require` were never
emitted, capping a stratified batch at 8/11. The diverse batch now
requests `extra_rule_kinds` by default (opt-out reproduces the old
batch; the generator default is unchanged, flagged tasks carry an
`-extra-kinds` id suffix). The three kinds are derived
deterministically from the finished ideal — no RNG consumed, same
seed gives the same ideal — and substituted for redundant `count`
rules (the first count rule is kept, so `count` stays covered), under
these honesty constraints:

- Non-vacuous only: every derived rule is satisfied by the ideal and
  has a witness cell. Percentages are exact on the ideal
  (`p * total` divisible by 100: 50 for balanced two-value contents,
  100 for single-value contents and for the mixed remainder), so the
  ideal never depends on the checker's half-up rounding.
- `mixed` needs two used values of one target: present on 159/240
  batch tasks (multi + irregular), impossible — not faked — in
  single content. `percentage` is present on 240/240,
  `adjacency_require` on 240/240 in this batch (conditional in
  general: an isolated filled cell makes it underivable — 1 of 120
  second-seed tasks, a symmetry 9x9, lacks it, which is exactly
  that batch's 46th combination).
  Coverage is therefore batch-level, never a per-task promise.
- The position-fraction gate is applied to the pre-substitution
  rule set, so extra rules cannot dilute it; issuance still requires
  `prove_unique` on the final rule set plus `validate_task_complete`.

Proof-load disclosure (measured, not hidden): `percentage` and
`mixed` have no propagator (`Compiled::Nop` in engine-uniqueness)
and `adjacency_require`, though propagated, is not needed by the
existing proof. Removing all three kinds still proves unique on
**240/240** batch tasks (the example re-runs this). Uniqueness of the
enlarged set is still sound — any satisfying drawing satisfies the
propagated subset, whose forced assignment is the ideal, and
`prove_unique` re-checks every rule on that assignment — but the
closed gap is prompt/scoring coverage (the model must read and
satisfy these rule kinds; they count in contentful-rule scoring),
not independent proof strength. Making them proof-load-bearing would
require sound percentage/mixed propagators plus removing the
equivalent equal_division rules; that is future work, not claimed
here. Mean pairwise similarity rose slightly (0.2520 → 0.2601)
because rule-kind sets are now more alike across tasks; the 0.90
ceiling and zero duplicates are unchanged.

## Rejection surface (20 seeds per family/content/size)

Legal combinations issue 20/20 almost everywhere; exceptions:
pyramid-multi 5x5, irregular 5x5, symmetry_irregular-multi 5x5 issue
0/20 (no proof closes), symmetry_irregular-multi 13x13 issues 19/20.
Illegal family/content pairs error explicitly (irregular is
single-only; combined families are multi-only). Default sampler sizes
therefore start at 9. (Default options, so unaffected by extra kinds;
the stratified batch above still yields 240/240 with them.)

## Held-out combinations

Hash partition (mod 4) of the 240 batch: 176 issued / 64 held-out
tasks, 33 / 12 combinations, overlap 0, leakage 0. Generating with
the reservation active: 156 attempted, 120 issued, 36 held-out
rejections, yield 0.769 (stratum learning; 0.094 before it), zero
reserved combinations issued, rule kinds still 11/11.

## Legacy generator contrast (seeds 0..120)

`generate_task` is far more diverse (shapes 10/10, rule kinds 11/11,
118 combinations, mean similarity 0.105) but only 16.67% of its tasks
carry a uniqueness proof (20/120, re-measured after the
expanded-domain unconstrained uniqueness fix; 18.33% before it,
when unconstrained uniqueness was proven over the palette only). Diversity without the privilege is not
headline measurement; the propagation path keeps the privilege and,
in the stratified batch measured above, has measured diversity with
specific enforced limits (240/240 issued, 0 exact duplicates, 206
structural fingerprints, 45 combinations, families 6/6, rule kinds
11/11, and the 0.90 pairwise-similarity ceiling enforced). That is
not a general non-stereotypy claim, and the broader diversity claim
is killed/limited on the separate battery sample: syndrome K4(i)
surface classification reached macro AUC 0.999907 (239/240 correct),
so prompt surface identifies family; and syndrome K4(iii)
before the semantic placement fix found exact-duplicate
prompt pairs 0/28680 on the original 240-task sample but
1/28680 on a prespecified fresh-seed 240-task sample (one
semantic pair; seeds 900279 and 900435, both «ن» 17x17 `+`),
with near-duplicate pairs 1186/28680 = 4.1353% and
1206/28680 = 4.2050%, both below the 5% bound. After
seed-dependent semantic placement (seed 0 centred; local,
unuploaded, 2026-12-20), the same two samples measured
exact-duplicate pairs **0/28680 on both**, near-duplicates
1156/28680 = 4.0307% (original) and 1187/28680 = 4.1388%
(fresh), both still below 5%; distinct semantic prompts per
(size, symbol) at 17 rose 19901 → 1292454 and expected exact
pairs per 240 fell ~0.377 → ~0.00651, ~58x rarer. That is
**not impossible**: the space is finite (e.g. 1/99 for «ن»
17x17 given the same content draw), so the K4(iii-a) kill
stands and its >0 rule can still fire; guaranteeing zero
needs core-battery `strict_distinct` (which that profile
disabled) or larger content pools. Near-duplication barely
moved and semantic skeleton narrowness is not addressed:
skeleton distinct was 26/36 (original) and 21/36 (fresh) on
the pre-placement samples and was not re-measured
post-placement in the cited reports. Semantic scores
before/after placement are not the same ruler and not
comparable seed-for-seed. See
[`k4iii-current-binary-rerun-20261220.md`](../../research/k4iii-current-binary-rerun-20261220.md),
[`semantic-exact-duplication-20261220.md`](../../research/semantic-exact-duplication-20261220.md)
and [`k1-k7-status-matrix-20261220.md`](../../research/k1-k7-status-matrix-20261220.md).
This qualification is local and unuploaded (2026-12-20).

## Astronomical bounds, without overclaim

Candidate drawings on a W x H grid with 4 colours / 4 symbols:
17^(W*H). log10: 9x9 = 99.7, 13x13 = 207.9, 21x21 = 542.6,
33x33 = 1340.0, 50x50 = 3076.1. Against reference budgets of 10^80
(atoms in the observable universe, order-of-magnitude estimate,
published range roughly 10^78–10^82) and a deliberately generous
10^160 universe-operations budget, enumeration/memorisation of the
candidate space is impossible from 13x13 upward by +47.9 orders of
magnitude, and at 33x33 by +1180 orders. Rule-kind subsets alone
number 2^11 = 2048 before parameters; family x content x size strata
multiply combinations further (45 in the default grid).

Explicit limits: this bounds enumeration and memorisation only. It
is not a lower bound on model thinking (a rule-inferring solver need
not enumerate — that inference is the measured capability), and it
is not a count of proven-unique tasks (that is measured by
yield/rejection, never extrapolated). Engine cost (construction +
propagation proof), enumeration cost, and model thinking cost are
reported separately (`thinking_cost_separation`).

## Adversarial property/fuzz suite (deterministic, beside the proofs)

- 600 fuzzed parameter draws (invalid families/contents/sizes/
  deviations included): 68 issued — every one proven-unique, ideal
  verdict exactly 1, no task-id/seed leak in prompt — 26 none,
  506 errors, 0 panics, 0 unproven issued.
- 8 fuzzed diverse batches (144 tasks): determinism, zero duplicates,
  similarity ceiling, accounting invariant
  (attempted = issued + rejected + errors), held-out reservation
  honoured, all privileges, every round.
- 640 mutations (colour flip / cell removal / rule drop): every one
  changes the exact fingerprint and drops similarity below 1;
  similarity symmetric, self-similarity 1.
- Concentration attack (50 copies): detected as entropy 0, HHI 1,
  duplicate rate 49/50. Leakage attack (issued = held-out): detected,
  leakage 1.0; hash partitions leak 0 for every modulus 2..=9.
- 2000 space-bound draws: finite, monotone in every dimension,
  margin arithmetic exact. Metric bounds (entropy/HHI/coverage)
  hold on random batches.

## Anti-shortcut admission gate + variant drop (2026-12-19)

Coverage is not difficulty. Reproduce:
`cargo run --release -p engine-complexity --example shortcut_gate_measure`
(default 120 tasks, seed 20261218 — the prefix of the 240 batch
above). Implementation: `src/shortcut_gate.rs`; tests listed
2026-12-20 (`cargo test -p engine-complexity --lib
shortcut_gate -- --list` / `--test shortcut_gate_adversarial
-- --list`, listed in the docs refresh, not re-run there):
18 lib tests matching `shortcut_gate`, 6
`shortcut_gate_adversarial` tests. (Earlier wording said 6
and 4.) Batch: 120/120 issued, 45 combinations, rule kinds 11/11,
proven-unique rate 1.0, mean filled fraction 0.5724, mean
position-rule fraction 0.1752.

Cheap baselines (13, all single-pass, prompt-only, no ideal
access, no search, no rule maximisation): `all_empty`,
`all_filled_first`, `greedy` and `template` (reused from
engine-audit), `position_only`, `position_plus_fill_first`,
`exclusion_fill_first`, `count_majority_fill` (most-demanded
colour/symbol from exact count-like rules; percentages ignored,
their cell demand depends on the unknown filled total),
`checkerboard_phase0/1`, `position_symmetry_copy`,
`position_tiling_copy`, `position_closure_copy` (pins closed
under symmetry mirrors + tiling translations). The engine-audit
search family (`local_search`, `lookahead`, `beam8/16/20`,
`beam_repair`, `exhaustive`) is deliberately excluded from
"cheap": it re-checks all rules over candidate grids, i.e.
spends solver-like compute; it bounds a stronger attacker class
via `audit_task`, not this gate. Admission = no cheap baseline
reproduces the ideal exactly (on a proven-unique task, verdict
1.0). The gate also flags any baseline satisfying every rule
without equalling the ideal on a uniqueness-claiming task,
which would break the uniqueness claim itself.

Result: **118/120 admitted, 2 rejected, 4 violations,
uniqueness-broken 0.** Both rejected tasks are tiling tasks
solved exactly by copying the position pins through the tiling
periods: `PROP14e42cf6-tiling-17x17-extra-kinds` and
`PROP79d3aace-tiling-25x25-extra-kinds`, each by
`position_tiling_copy` and `position_closure_copy`. Every other
baseline solves 0/120. So the diverse batch as issued was *not*
headline-clean: 1.7% of it was trivially capturable by a named
cheap strategy. Near-misses are substantial and reported, not
averaged away: mean best cheap content score 0.6478 (content
includes empty-empty matches; `all_empty` alone means 0.4276),
22/120 tasks have best cheap content >= 0.90 and 48/120 >= 0.75,
mean best cheap rules share 0.7509. Closest admitted tasks are
pyramid 13x13 at content 0.9941 (168/169 cells) via
`position_closure_copy`, though only 0.6667 rules share.
Per-baseline means (content / rules share): closure copy
0.5102/0.7060, symmetry copy 0.4502/0.7053, position only
0.4432/0.6852, greedy 0.3752/0.6594, exclusion fill
0.3610/0.5233, count-majority fill 0.2721/0.2889 (max content
0.9792), template 0.1927/0.2743, checkerboards ~0.03 mean but
max content 0.8395/0.9273. No content threshold is part of
admission; choosing one is policy, not measurement.

Admission can be enforced at generation
(`DiverseBatchOptions::reject_cheap_solved`, default off so the
measured batch above is unchanged): same seed/count issued
120/120 from 123 attempts with 3 `rejected_shortcut` (the 2
above plus one replacement candidate), all 120 admitted,
rule kinds still 11/11, 45 combinations, 0 duplicates, mean
best cheap content 0.6426, max 0.9941, >= 0.90 on 20/120.

Variant drop (same 120 tasks; transformed ideal checked
against transformed rules, uniqueness re-proven by propagation
— never inherited — and cheap baselines re-run; delta = variant
best minus original best):

| variant | applicable | ideal ok | re-proven | cheap solves | new solves | mean content delta | max content delta | max rules delta |
|---|---|---|---|---|---|---|---|---|
| relabel | 120 | 120 | 120 | 2 | 0 | 0.000000 | 0.000000 | 0.000000 |
| mirror_h | 120 | 120 | 120 | 2 | 0 | -0.001352 | 0.000000 | 0.052632 |
| transpose | 95 | 95 | 95 | 2 | 0 | 0.000000 | 0.000000 | 0.000000 |
| rotate90 | 95 | 95 | 95 | 2 | 0 | +0.000073 | +0.024691 | +0.178571 |

430/430 applicable variants keep a satisfying ideal and a
re-proven unique solution; the only cheap solves on variants
are the same 2 pre-existing tiling tasks, and no variant
creates a shortcut solve or a content jump above 0.10.
Transpose/rotate90 are inapplicable on the 25 pyramid tasks:
a construction pyramid (apex, widening downward) rotated or
transposed is not a downward pyramid, and the rule vocabulary
cannot state it — those variants are reported inapplicable,
never silently redefined. Adjacency is representable under
transpose/rotate90 only at radius 1, direction `any` (radius 2
and `left`/`right` are horizontal-only with no vertical
spelling); in this batch every adjacency rule is radius 1 /
`any` (302 ban + 120 require), so adjacency blocked nothing
here, but the transform refuses it in general. Mirror_h is
representable for all 11 kinds (left/right swap, pyramid apex
mirrors). `mirror_v` and `rotate180` are implemented and
tested the same way (pyramid inapplicable for both).

Limits: this bounds capture by exactly the named cheap class
and named variants. It does not bound the search family, a
planning model, or schema memorisation, and variant-drop here
is shortcut-success stability, not a measured model score drop
— no model was run. A clean gate is necessary evidence against
trivial capture, not proof of difficulty or validity. Cost on
this machine: gate ~0.8s, all variants incl. 430 re-proofs
~5.4s for 120 tasks.
