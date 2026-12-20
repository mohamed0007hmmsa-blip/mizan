# Mizan leaderboard by track

> SUPERSEDED NUMBERS: this dated board predates the
> 2026-12-19 permuted-prompt correction (corrected strict: Sol 15/30,
> DeepSeek 9/30, Gemini 4/8 partial). Historical record only; do not
> cite these rows as current results.

Results are split into capability tracks (branches) first; the overall row is reported only alongside them, never as a single merged number. A track shown as — has no scored tasks yet (no data, not zero). Strict = verdict 1 (the proven ideal exactly); content-perfect = content error 0.

## Sol

Relay route, xhigh effort; identity as provider claims; relay injects hidden instructions, so this measures model + relay. Full 30-task battery plus 40-task noise ladder (same seeds as Muse/DeepSeek) and 15 READ taught-format tasks, 2026-12-18.

| Track | Tasks | Strict | Content-perfect | Mean content error | Mean economy (READ) |
|---|---:|---:|---:|---:|---:|
| Spatial 2D | 22 | 14/22 | 14 | 28.9% | — |
| Noise / multilingual decoding | 40 | 32/40 | 38 | 1.5% | — |
| Symbolic glyph drawing | 1 | 0/1 | 0 | 29.2% | — |
| Semantic / compositional | 4 | 0/4 | 0 | 33.9% | — |
| Custom question | 3 | 0/3 | 0 | 40.5% | — |
| READ description economy | 15 | 11/15 | 11 | 26.7% | 0.697 |
| **Overall** | 85 | 57/85 | 63 | 16.3% | 0.697 |

## Astra

PARTIAL: provider quota ran out after 13 of 30 tasks, classic spatial slice only; not comparable with full-battery rows. Relay route, xhigh; identity as provider claims.

| Track | Tasks | Strict | Content-perfect | Mean content error | Mean economy (READ) |
|---|---:|---:|---:|---:|---:|
| Spatial 2D | 13 | 11/13 | 11 | 15.4% | — |
| Noise / multilingual decoding | — | — | — | — | — |
| Symbolic glyph drawing | — | — | — | — | — |
| Semantic / compositional | — | — | — | — | — |
| Custom question | — | — | — | — | — |
| READ description economy | — | — | — | — | — |
| **Overall** | 13 | 11/13 | 11 | 15.4% | — |

Provider-error tasks never scored: 17. Duplicate scored rows collapsed (streaming + batch, identical): 0.

## DeepSeek

Free route; identity as provider claims. Full 30-task battery plus 40-task noise/multilingual ladder and 30-task one-letter distortion ladder (same seeds as Muse), 2026-12-18.

| Track | Tasks | Strict | Content-perfect | Mean content error | Mean economy (READ) |
|---|---:|---:|---:|---:|---:|
| Spatial 2D | 22 | 8/22 | 10 | 8.7% | — |
| Noise / multilingual decoding | 70 | 60/70 | 61 | 3.9% | — |
| Symbolic glyph drawing | 1 | 0/1 | 0 | 23.2% | — |
| Semantic / compositional | 4 | 0/4 | 0 | 12.2% | — |
| Custom question | 3 | 0/3 | 0 | 13.4% | — |
| READ description economy | — | — | — | — | — |
| **Overall** | 100 | 68/100 | 71 | 5.8% | — |

Provider-error tasks never scored: 0. Duplicate scored rows collapsed (streaming + batch, identical): 30.

## Muse

In-agent measurement, fresh seeds; not API-isolated and possible context contamination (prior engine knowledge), so an internal indicator, not a clean isolated comparison. 30-task battery plus 40-task noise/multilingual ladder and 30-task one-letter distortion ladder.

| Track | Tasks | Strict | Content-perfect | Mean content error | Mean economy (READ) |
|---|---:|---:|---:|---:|---:|
| Spatial 2D | 22 | 5/22 | 13 | 7.0% | — |
| Noise / multilingual decoding | 70 | 66/70 | 66 | 5.2% | — |
| Symbolic glyph drawing | 1 | 0/1 | 0 | 18.6% | — |
| Semantic / compositional | 4 | 2/4 | 2 | 6.0% | — |
| Custom question | 3 | 1/3 | 1 | 18.2% | — |
| READ description economy | — | — | — | — | — |
| **Overall** | 100 | 74/100 | 82 | 6.2% | — |



## Gemini

PARTIAL: free-tier quota exhausted during the run; only 8 of 30 spatial tasks scored, noise ladder not reached. Not comparable with full-battery rows. `gemini-flash-latest` resolved to `gemini-3.8-flash`, thinkingLevel high, temperature 0, fresh seeds, stratified order, 2026-12-18. `gemini-pro-latest` (gemini-3.1-pro) returned free-tier quota limit 0 and was not measured.

| Track | Tasks | Strict | Content-perfect | Mean content error | Mean economy (READ) |
|---|---:|---:|---:|---:|---:|
| Spatial 2D | 8 | 3/8 | 3 | 49.6% | — |
| Noise / multilingual decoding | — | — | — | — | — |
| Symbolic glyph drawing | — | — | — | — | — |
| Semantic / compositional | — | — | — | — | — |
| Custom question | — | — | — | — | — |
| READ description economy | — | — | — | — | — |
| **Overall** | 8 | 3/8 | 3 | 49.6% | — |

Provider-error tasks never scored: 22 (3 HTTP 503 high demand, 1 HTTP 429 quota, 18 not attempted after the rate-limit stop). Empty replies scored 0: 3, all finish_reason RECITATION (symmetry_tiling 25, symmetry_irregular 25, permuted tiling 25). Solved strict: tiling 25, symmetry 25, irregular 25; pyramid 25 near miss at 0.48% content error; permuted symmetry 25 content error 96.0%.
