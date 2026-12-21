# Sol all-branch measurement — 2026-12-20 night

Model as claimed by provider: `gpt-6.1-sol` via OpenMinds relay, effort
`xhigh`, max output 65536, no tools/internet in prompt. Relay results
measure model + relay (hidden instructions injected by route, ~3456
instruction tokens observed in usage attribution); routed identity is
provider-claimed. Engine build `mizan-current-retest-20261220`,
context tracker FRESH.

Grid fixed before live calls: 12 stratified rounds x 9 branches = 108
tasks, fresh seeds 8812xxxx/8813xxxx, round-interleaved so a quota stop
leaves a representative sample. Prep verified 108/108 unique, ideal
verdict 1, damaged ideal verdict 0, no TASK-id/SEED leak, prompts
distinct. Raw reply saved before scoring; resume by valid id.

## Wave 1 result (108/108 valid, 0 provider errors, 1 empty reply)

Strict 60/108, content-perfect 63/108, mean content error 28.95%,
mean form error 24.18%. Wilson 95% strict rate 46.2%–64.6%.
Usage: 586,463 input / 352,869 output / 337,149 reasoning tokens.

| branch | valid | strict | content-perfect | content err | form err |
|---|---:|---:|---:|---:|---:|
| crosslingual-invariance | 12 | 12 | 12 | 0% | 0% |
| mixed-language | 12 | 11 | 11 | 2.08% | 0% |
| noise-channel | 12 | 11 | 11 | 1.19% | 0% |
| noise-distort-letter | 12 | 9 | 9 | 10.42% | 8.33% |
| read | 12 | 7 | 7 | 41.67% | 41.67% |
| glyph-drawing | 12 | 4 | 7 | 33.43% | 16.42% |
| mosaic | 12 | 3 | 3 | 40.24% | 32.26% |
| relational-rules | 12 | 3 | 3 | 45.45% | 32.81% |
| nested-attack | 12 | 0 | 0 | 86.11% | 86.11% |

READ economy over 7 correct: mean 0.977 (five at 1.0). READ content/form
error is binary in this driver (correct description or not), unlike grid
branches. One READ reply was empty.

## Escalation / attack embedded in grid

Relational levels 8,14,24,40,56,80 twice: strict only at level 8 (1/2)
and 14 (2/2); 0/8 at level >=24. Attack-rounds controller on these
rounds: highest surviving level 14, area 1.5, no confirmed 0% round by
its >=5-task rule (rounds here are 2 tasks), so lower-bound language.
Nested depth 3–6 / levels 8–80: 0/12 strict, partial layers only.
Mosaic levels 8–40: strict at 8 (2/2) and 12 (1/2), 0/8 at >=16,
near misses at 16/32 (content error 0.9%/3.8%).
Error pattern: language/noise decoding near ceiling; spatial-relational
execution and nested composition collapse; one false-impossibility reply
("No valid board exists") on relational level 8. Classifications:
exact 60, both_wrong 9, malformed_board 9, nested_all_layers_wrong 7,
wrong 5, malformed_grid 4, wrong_answer_right_encoding 3, wrong_grid 3,
nested partial 5, near_miss_cells 2, right_glyph_wrong_frame 1.
Diagnose/escalate/attack controllers were also run on derived
observations (diagnostic only, not headline).

## Wave 2 / provider limit

Wave 2 (another 108 fresh-seed tasks, rounds 13–24) was prepared and
verified the same way, but every call returned HTTP 503 "Service
temporarily unavailable" from the relay, including a single probe after
a 60s wait. 0/108 valid, 109 provider-error rows (108 + probe), null
scores — provider outage/quota, not model zeros. Incident: the driver
retried each task twice through the 503s instead of stopping the
provider after repeated identical failures; fix before reuse: stop on
repeated 503 like rate limit. Resume wave 2 with the same tasks file
and run file when the relay recovers; valid wave-1 rows are skipped.

Files: runs/sol-all-branches-20261220.jsonl (raw+scored+error rows),
runs/sol-all-branches-tasks-wave1-20261220.json,
runs/sol-all-branches-tasks-wave2-20261220.json,
runs/sol_all_branches_20261220.py, runs/sol-all-branches-20261220.log.
Leaderboard CLI rejects these rows (family names not mapped to tracks);
analyze CLI reproduces 60/108 strict and branch bands.
