# Independent reproduction — local harness, 2026-12-21

Weakest link named in the roadmap: external validity / independent
reproduction. This round builds the local half of it: a harness that,
from saved artifacts only (no provider/model calls, no trust in
recorded summaries), re-derives the headline numbers and verifies
them against the recorded claims.

- Harness: `tools/independent_reproduction.py`
- Tests: `tools/test_independent_reproduction.py` (10 tests)
- Machine output: `research/independent-reproduction-20261221.json`
  (sha256 `609da25a1000cf4f1a994373e0745969f379954597a28cab2bb8bd7523c54fe2`,
  engine binary sha256
  `df1ea2fe9fddba561c182b161386339b70acde8a99d70b09cf0c55a1c8eb1737`)
- Determinism: harness run twice end-to-end, outputs byte-identical
  (`cmp` clean, same sha256 above), exit 0 both times. ~90 s per run.
- Historical records were not modified; every discrepancy below is
  itemised, none silently overwritten.
- `research/publish-evidence-20261221.json` is stale after the
  bayes/K/difficulty rounds and now also this round; left untouched,
  no publish attempted (detached approval unavailable).

## Leg 1 — regeneration from recorded seeds/specs

406 saved tasks across 8 task files. 393 regenerated with the current
engine, 1 refused by the current certificate gate, 12
non-regenerable from the task file alone. Ideal identity, rules
identity, and prompt identity are reported separately, because prompt
wording legitimately changed after 2026-12-18 while ideals must not
move.

| task file | tasks | regenerated | ideal identical | rules identical | prompt identical |
|---|---|---|---|---|---|
| sol-all-branches wave1 | 108 | 108 | n/a (ideal not saved) | n/a | 108/108 |
| sol-all-branches wave2 | 108 | 108 | n/a | n/a | 108/108 |
| current-retest battery | 30 | 27 | 27/27 | 22/22 | 27/27 |
| final-rust battery | 30 | 27 | 27/27 | 22/22 | 0/27 |
| muse battery | 30 | 27 | 27/27 | 22/22 | 0/27 |
| gemini spatial battery | 30 | 27 | 27/27 | 22/22 | 0/27 |
| noise ladder | 40 | 40 | n/a | n/a | 0/40 |
| distort ladder | 30 | 29 | n/a | n/a | 0/29 |

Totals: ideal identical 108/108 where an ideal is saved; rules and
description identical 88/88; prompt identical 243/393 regenerated.

Findings, exact:

1. **Ideals never moved.** Every spatial ideal that is saved
   (108/108) regenerates byte-identically from seed+family+size+
   content, including the 2026-12-18 batteries. The ruler's answers
   are stable; only prompt wording moved.
2. **2026-12-18 prompts do not regenerate.** 0/27 spatial, 0/40
   noise, 0/29 distort prompts match current wording (prompt-
   correspondence and decoder-rule fixes since). Anyone re-running
   those batteries today presents a *different text* for the same
   ideal. Scores from 2026-12-18 are therefore not same-text
   comparable with a fresh run, even though they are same-ideal.
3. **12 semantic tasks are non-regenerable from the task file**
   (3 per spatial battery × 4 batteries): the saved file holds
   `answer_text` + `ideal_rows` but not the generation inputs
   (a/b/op, glyph char, word). Re-scoring reproduces; regeneration
   would require reading the runner script, which is exactly the
   kind of hidden input an outsider should not need. Fix for future
   batteries: save the semantic spec in the task file (custom tasks
   already save `spec`, compositional save `seed`, and both
   regenerate 27/27-checked).
4. **1 task is refused by the current gate**: distort `L1-93100`
   (seed 93100, insert/en) — "prompt contains engine-private
   metadata `plain_question`". It was issued and scored on
   2026-12-18 (both models verdict 1) and cannot be re-issued or
   re-scored by the current engine. That is the certificate gate
   working as designed against a historical task; it also means
   that one historical strict point per model is now
   non-reproducible by construction.
5. **Permuted-prompt bug re-confirmed from artifacts**: in all three
   2026-12-18 spatial batteries, both permuted tasks' saved prompts
   are byte-identical to the unpermuted `prompt_symbol` (6/6 task
   instances), while the current-retest battery's are correctly
   permuted (0/2 identical). The harness detects this from the saved
   files alone, without trusting the earlier incident report.

Extension task files do not save ideals, so for those 286 tasks the
identity check is prompt identity (216/216 for the 2026-12-20 Sol
waves; 0/69 for the 2026-12-18 ladders) plus regenerated ideal
scoring verdict 1. Saving extension ideals (or their hashes) in task
files would close that gap.

## Leg 2 — re-scoring saved raw replies with the current scorer

442 scored replies re-scored across 14 run files; 0 unexplained
discrepancies. 425 match the recorded row exactly (verdict, content
error, form error); 15 differ for named historical causes; 2 are
unscorable under the current gate (`L1-93100`, above).

Headline checks (recorded → re-scored, same denominator):

- **Sol all-branches wave 1: 108/108 exact match.** Strict 60/108,
  content-perfect 63/108, mean content error 28.95%, form 24.18% —
  identical to recorded. 109 provider-error rows (wave 2) excluded
  from every denominator; 1 empty reply scored 0, not dropped.
- **Current-retest Sol: 30/30 exact.** Strict 4/30,
  content-perfect 6/30, content error 12.38%. DeepSeek retest:
  2 provider-error rows, 0 scored — no-data, correctly not zero.
- **Final-rust Astra partial: 13/13 exact** (strict 11/13, 34
  provider-error rows excluded, 2 empty replies scored 0).
- **Noise ladder Muse 40/40 and DeepSeek 40/40 exact** (both
  strict 37/40). Sol noise 38/40 exact; 2 explained (below).
- **READ Sol 15: 15/15 match** on verdict/content (strict 11/15).
  The 2026-12-18 READ rows never recorded `form_error_rate`, so form
  cannot be verified for that battery — reported as not-recorded,
  never invented as 0. Prompt was not saved either; seed is in the
  task id, family/size in the row.

Explained discrepancies (recorded → current; historical records
unchanged):

- Permuted-prompt bug, 7 replies: scoring the reply as presented
  (corrected) vs as recorded (un-permuted). Final-rust Sol strict
  14→15/30 (content error 30.76%→29.56%), DeepSeek 8→9/30
  (10.10%→5.67%), Gemini 3→4/8 (49.56%→37.56%), Muse battery
  8→9/30 (8.40%→3.88%, jointly with the extra-ink item below).
  These corrected numbers agree with the 2026-12-19 correction
  recorded in memory — now re-derived from artifacts by code.
- Plain extra-ink rule, 1 reply (Muse `comp11`): content error
  12.28%→12.75% under the current rule that counts ink outside the
  declared rectangle; verdict unchanged.
- Noise decoder change, 2 replies (Sol `L2-92103`, `L2-92109`):
  recorded right-answer/wrong-encoding, content error 0; current
  token-based decoder gives both-wrong, content error 66.67% each.
  Strict unchanged 32/40; content-perfect 38→36/40; mean content
  error 1.50%→4.83%. The 2026-12-18 Sol noise content numbers are
  not reproducible under the current decoder semantics.
- Distort chain acceptance class, 5 replies (Muse 2, DeepSeek 3,
  all chain-insert L3): Muse strict 28→27 of the 29 re-scorable
  (full recorded 29/30 including unscorable `L1-93100`), DeepSeek
  22→23 of 29 (full recorded 23/30). Chain-mode acceptance
  (donor/position class) was redefined after 2026-12-18, so L3
  distort scores are not same-ruler before/after.

Duplicate scored rows: DeepSeek final-rust has 60 scored rows for
30 ids (streaming + batch); all 30 duplicate pairs agree exactly.
No duplicate disagreement anywhere.

## Refutations — tamper tests (in-memory copies only)

7/7 detected:

1. Flip one cell of a strict reply (`pyr41`) → verdict 1→0.
2. Flip one seed (sym25 7001→7002) → regenerated ideal/prompt no
   longer match saved.
3. Swap replies of a strict and a failing task → both re-scores
   flag UNEXPLAINED against recorded rows.
4. Truncate the Sol run file mid-line → parse reports bad lines,
   partial row never accepted as scored.
5. Inject a provider-error row → scored denominator unchanged
   (30→30), error count +1.
6. Empty reply → scored verdict 0, content error 1.0, not dropped.
7. Tamper a recorded verdict 0→1 → flagged UNEXPLAINED.

No tamper class tested was missed. Not tested (holes, stated):
tampering that rewrites *both* a reply and its recorded score
consistently is undetectable without an external hash anchor — the
harness records sha256 of task files and of the binary, but run
files have no signed manifest, so a consistent rewrite of a run
file would pass. An integrity seal over run files (the existing
seal tooling) is the fix; this harness does not create one.

## Not covered (uncovered ≠ reproduced)

- transfer/mercury 2026-12-09..11 run files and DeepSeek READ
  rebuild-8 segments: historical Python engine, no task battery
  file in `rust/runs`; seed regeneration needs that historical
  engine, not the current product tree.
- Root `../runs` batteries (all-criteria, relational-compare,
  dynamic-attack, k-*): outside the rust product tree, not shipped
  headline evidence.
- Live re-measurement: none. Sol wave 2 remains provider-503
  no-data; DeepSeek rate-limited; no probes made.

## Limits — what this does and does not prove

- This is **local** reproduction: same machine, same code base that
  produced the numbers, re-deriving them from saved artifacts. It
  proves the saved evidence is internally consistent and that the
  recorded arithmetic follows from the saved replies under the
  current scorer (modulo the 15 named historical semantics changes).
- It does **not** prove the replies came from the named models
  (provider identity is taken from the rows), that prompts were
  presented exactly as saved (no presentation log), or that an
  outsider gets the same numbers.
- An outsider still needs: the published tree at a named commit,
  build instructions that produce the binary (binary sha256 above
  is from this machine's build), the task/run files (present in
  `rust/runs`), this harness, and — for the 12 semantic tasks and
  the extension ideals — the spec/ideal fields noted above, which
  future batteries should save. Third-party reproduction remains
  open; this round makes it *possible to attempt* and names the
  exact gaps that would block it.

## Gates

- `python3 tools/test_independent_reproduction.py` — 10/10 pass,
  exit 0 (pytest not installed in this environment; plain runner,
  same convention as `test_difficulty_calibration.py`).
- `python3 tools/test_difficulty_calibration.py` — 5/5, exit 0.
- `python3 tools/check_organization.py` — exit 0 (ratchet OK).
- No Rust crate touched, so fmt/clippy/cargo gates do not apply to
  this round; the engine binary used is the existing release build.
- Harness full run ×2: exit 0, byte-identical output.
