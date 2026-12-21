# Current-engine retest — 2026-12-20

This report contains only the new 2026-12-20 retest values. Older
corrected/recorded values are not repeated here.

## Protocol

- Same 30 task definitions and seeds for both intended models:
  symmetry, tiling, irregular and pyramid at 25/33/41, multi-colour/
  symbol variants, combined couplings, semantic, compositional,
  custom-converted and symbol-permuted tasks.
- Tasks were regenerated and scored by the current Rust engine.
  Prep verification: 30/30 issued with `unique=true`; every ideal
  reply scored verdict 1 and content error 0; every ideal plus extra
  unknown ink scored verdict 0; no issued prompt contained `TASK `
  or `SEED `.
- Execution order was deterministic stratified interleaving across
  families. Raw replies were appended and flushed before scoring.
- Sol route as claimed: OpenMinds relay, model `gpt-6.1-sol`,
  reasoning effort `xhigh`, maximum output tokens 65,536, no tools
  or internet in the task prompt. Returned model was
  `gpt-6.1-sol` on all 30 valid rows.
- DeepSeek intended route: TokenRouter free route, model
  `deepseek/deepseek-v4.1-flash-1214-free`, temperature 0, maximum
  tokens 65,536. The helper exposes no reasoning-effort field, so
  thinking was route-controlled. Its first pilot call returned HTTP
  429 (too many requests). Provider work stopped there: no retry,
  no route switch and no score imputed.
- Context tracker: both run files are FRESH on engine build
  `mizan-current-retest-20261220`.

## New values only

| Model (route as claimed) | Valid | Strict solved | Content-perfect | Mean content error | Mean form error |
|---|---:|---:|---:|---:|---:|
| GPT-6.1 Sol (relay, xhigh) | 30/30 | 4/30 | 6/30 | 12.38% | 30.66% |
| DeepSeek V4.1 Flash 1214 (free route) | 0/30 valid; 2 provider errors | no data | no data | no data | no data |

DeepSeek's 0 valid rows are a provider-rate-limit outcome (the first
call and one later single probe of the same first task both returned
HTTP 429), not a
0/30 model score. The two rows are therefore not a comparable
head-to-head result in this round.

Sol strict tasks: `sym25`, `cust_word`, `pyr41`, `til25m`.
Sol content-perfect tasks: `sym25`, `til33`, `cust_word`, `til41`,
`pyr41`, `til25m`. Thus two content-perfect replies lost strict
verdict on form alone (`til33`, `til41`). Sol returned no empty
replies and no provider errors in 30 valid rows. Independent
re-scoring of all 30 saved raw replies reproduced every verdict,
content error and form error exactly (0 mismatches).

Sol Wilson 95% interval for strict rate 4/30: 5.31% to 29.68%.
This is one round, not a final ranking.

## Tracks and error pattern

Leaderboard admission used `--require-provenance`; every scored Sol
row carries schema-v2 provenance. Track results for Sol:

- Spatial 2D: 22 tasks, strict 3/22, content-perfect 5/22, mean
  content error 11.83%, mean form error 39.53%.
- Symbolic glyph drawing: 1 task, strict 0/1, content-perfect 0/1,
  mean content error 13.94%, mean form error 0%.
- Semantic/compositional: 4 tasks, strict 0/4, content-perfect 0/4,
  mean content error 16.09%, mean form error 11.12%.
- Custom question: 3 tasks, strict 1/3, content-perfect 1/3, mean
  content error 10.96%, mean form error 1.85%.
- Noise/multilingual, READ economy and relational rules were not in
  this 30-task battery: no data, not zero.

The dominant Sol failure mode was form execution on spatial boards,
not empty replies: mean form error 30.66% overall and 39.53% on
spatial tasks, against mean content error 12.38% overall. The worst
content errors were `sym33` 82.00%, `sem_arith` 30.41%,
`irr25b` 29.76%, `cust_mult` 28.21% and `irr41` 25.58%. Tiling
content was comparatively strong (content-perfect 3/4 in the tiling
family) while symmetry content was weak (mean content error 23.52%
over 5 symmetry tasks). This is an observable reply pattern only.

## Observable error-pattern similarity

No similarity percentage is reported for this round. The current
engine's observable error-pattern similarity requires the same task
ids for both models, and the common scored-task count is 0 because
DeepSeek produced no valid reply before the provider 429. Outcome
agreement, magnitude-aware Bray-Curtis pattern-rate similarity and
systematic-weakness Jaccard are therefore all no data. Substituting
an older DeepSeek run would mix rulers and is not done.

When the provider limit clears, resume the same DeepSeek run file
with the same battery; only then compute `compare` and report the
similarity percentage with all three components. Even then it is
observable error-pattern similarity, not internal thinking,
reasoning process or mechanism similarity, and held-out similarity
validity remains untested.

## Route and interpretation limits

Assumption: routed identity is as each provider claims.
Relay results measure model plus relay; hidden instructions may be
injected by that route. Sol usage returned 46,255 input tokens,
267,556 output tokens and 222,050 reasoning tokens across 30 valid
rows. Absolute scores fluctuate between rounds. Premise hH — that
held-out performance is general capability rather than narrow skill
or memorisation — remains unproven, so this round does not prove a
general-intelligence ranking. In short, premise hH remains unproven.

## Files

- Battery: `runs/current-retest-battery-20261220.json`
- Runner: `runs/retest_current_20261220.py`
- Sol raw/scored rows: `runs/current-retest-sol-20261220.jsonl`
- DeepSeek provider-error row:
  `runs/current-retest-deepseek1214-20261220.jsonl`
