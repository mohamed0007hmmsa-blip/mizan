# K3 — Distance vs difficulty: existing-data check (2026-12-20)

Local only. No upload. No model/provider calls; existing replies only.
Script: `runs/k3_distance_difficulty_20261220.py`
Output: `runs/k3-distance-difficulty-20261220.json`
(sorted keys; rerun-identical, sha256
`e5d19e491cbbf95177255650fd36dff3d638ccc3202c02ae0e0abcc2cfd9d643`,
verified by running the script twice and diffing).

## Prespecified clause (quoted before first run)

From `rust/research/syndrome-witness-prior-art-20261219.md` §6, lines 449–454,
also recorded verbatim in the script header before it was first run:

> Setup: vary `r` (hence `d`) holding size/chain/coupling/prompt length as
> constant as possible; measure accuracy/content error. **Kill the difficulty
> claim if:** accuracy is flat or *improves* with larger `r` after controls, or
> correlation of `d` with difficulty is weaker than chain length/coupling.
> Difficulty labels must then come from empirical calibration only.

## Verdict per clause

- **Clause 1 (accuracy flat/improves with larger `r` after controls):
  UNTESTABLE on existing data.** The script's field inventory over 11
  task/result files (dynamic-attack, all-criteria 2026-12-19, final-rust
  battery) found **no** `r`, `d`, redundancy, minimum-distance, chain-length,
  or coupling field anywhere (`any_r_or_d_field_present: false`), and no
  existing run varied redundancy while holding size/chain/coupling/prompt
  length constant. Testing this clause needs new tasks and new model calls.
  No substitute threshold was invented.
- **Clause 2 (correlation of `d` weaker than chain length/coupling):
  UNTESTABLE as written.** `d` does not exist in the data, and the available
  proxies cannot be ranked against each other: across the 21 dynamic-attack
  tasks that received replies, level/size/symbols/rule-count are pairwise
  Spearman rho = 1.0, and even the weakest pair among
  {level, size, symbols, rules, interaction edges, interaction cycles,
  prompt length} has |rho| = 0.923278. Any "which correlates more" ranking
  among them is an artifact of ties/noise, not evidence.
- **Difficulty labels:** per K3's own fallback sentence, they must come from
  empirical calibration only until a controlled `r`-varying run exists.
  Nothing below rescues a distance = difficulty claim.

## Strongest existing-data clause (descriptive only)

Statistic: Spearman rho (average ranks) — predictors are ordinal/coarse,
content error is bounded with heavy ties at 0, and n per cell is small, so
Pearson linearity/normality assumptions do not hold. Two-sided permutation
p-values: 20000 shuffles, fixed seed 20261220 (deterministic).
Provider-error rows and empty replies are excluded from every rate and
counted separately, never scored as zero. Muse replies are in-agent with
prior project knowledge. The dynamic-attack sample is a biased
escalating-attack sample (n = 5 per level per model at most).

### Dynamic attack (relational rules), by level

DeepSeek 1214: 50 rows = 21 kept + 8 provider-error rows + 21 unscored
duplicate rows; 0 empty.

| level | n | strict | content-perfect | mean content error |
|---|---|---|---|---|
| 24 | 5 | 5 | 5 | 0.0 |
| 40 | 5 | 4 | 4 | 0.008333 |
| 56 | 5 | 5 | 5 | 0.0 |
| 80 | 5 | 2 | 2 | 0.6 |
| 120 | 1 | 0 | 0 | 1.0 |

Muse in-agent: 15 rows, all kept; 0 provider errors, 0 empty.

| level | n | strict | content-perfect | mean content error |
|---|---|---|---|---|
| 24 | 5 | 0 | 0 | 0.325 |
| 40 | 5 | 0 | 0 | 0.3125 |
| 56 | 5 | 0 | 0 | 0.659375 |

Spearman vs content error (level and rule count give identical rho, since
they are rank-identical here — that identity is the collinearity problem,
not two independent confirmations):

- DeepSeek (n=21): level/rules rho = 0.566426 (perm p = 0.0053 / 0.00695);
  interaction edges rho = 0.537357 (p = 0.012499);
  prompt length rho = 0.532289 (p = 0.013149).
  Vs strict failure: level/rules rho = 0.530959 (p = 0.018249 / 0.016099).
- Muse in-agent (n=15): level/rules rho = 0.606915 (p = 0.021199);
  interaction edges rho = 0.57554 (p = 0.025549);
  prompt length rho = 0.652334 (p = 0.010699).
  Vs strict failure: undefined — Muse strict-failed all 15, zero variance.

Reading: empirical difficulty does rise with the level bundle for both
models, but non-monotonically in the small cells (DeepSeek perfect at 56
after a miss at 40; Muse mean error slightly lower at 40 than 24), and the
bundle cannot be decomposed: level simultaneously raises board size, symbol
count, rule count, interaction edges/cycles, and prompt length. This says
the level label tracks difficulty in this biased sample; it says nothing
about `r`/`d`, and rule count here is at most a redundancy proxy, not
syndrome `r`.

### Final-rust battery, size vs content error (secondary, descriptive)

Primary numbers exclude the `*_permuted` families (known 2026-12-19 bug:
permuted prompts byte-identical to unpermuted while scoring inverted the
letters); excluded counts are reported. Pooled size correlation mixes
families whose sizes and difficulties differ (semantic/custom are small-size
but high-error), so it is confounded by family composition; per-family-size
cells (mostly n=1–2) are in the JSON.

- DeepSeek: 91 rows = 30 kept (30 duplicate scored rows de-duplicated,
  30 unscored, 1 provider error, 0 empty); permuted excluded 2, primary
  n=28, strict 8/28, content-perfect 10/28, mean error 0.060537.
  Size vs error rho = -0.049409 (p = 0.79851); vs strict failure
  rho = 0.07068 (p = 0.724164).
- Sol: 60 rows = 22 kept + 30 unscored + 8 empty excluded (0 provider
  errors); permuted excluded 1, primary n=21, strict 14/21,
  content-perfect 14/21, mean error 0.041373.
  Size vs error rho = -0.126167 (p = 0.582521).
- Muse in-agent: 30 kept; permuted excluded 2, primary n=28, strict 8/28,
  content-perfect 16/28, mean error 0.03675.
  Size vs error rho = 0.45317 (p = 0.017349); vs strict failure
  rho = 0.444273 (p = 0.018249).
- Astra partial: 60 rows = 11 kept + 34 provider-error rows + 13 unscored
  + 2 empty excluded; primary n=11, strict 11/11, mean error 0.0, so rho is
  undefined (zero variance). This is the partial classic slice only, not a
  fair sample; flat-at-ceiling here is not K3 evidence either way.

The pooled battery numbers disagree in sign across models, which is exactly
what family-confounded pooling produces; they do not test K3 and are not
used in the verdict.

### All-criteria 2026-12-19 (inventory only)

No varying numeric difficulty field: relational level is constant 12
(5 tasks), mosaic and attack level constant 8 (8 and 6 tasks), other tracks
carry no level. Muse 37/37 kept; DeepSeek 75 rows = 36 kept + 3 provider
errors + 36 unscored. Per-track cells are in the JSON; no correlation is
computable or attempted.

## Limits

- K3 as written remains **untested**, not survived and not killed. The only
  honest statement is that its prespecified experiment has not been run.
- Dynamic-attack n is tiny (5/level/model, 1 at DeepSeek level 120), the
  sample is escalating/biased by design, and Muse is in-agent.
- Permutation p-values describe this sample's rank association only; with
  collinear predictors they cannot attribute difficulty to any one quantity.
- What would test K3: generate tasks varying syndrome redundancy `r`
  (hence `d = r+1`) at fixed size/chain/coupling/prompt length, fresh seeds,
  matched across models, provider errors excluded — then apply the quoted
  kill clause as written. That requires new model calls and is out of scope
  for this heartbeat iteration.
