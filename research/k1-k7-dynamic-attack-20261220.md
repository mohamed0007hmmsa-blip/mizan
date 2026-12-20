# K1/K7 empirical kill check on existing dynamic-attack replies

Date: 2026-12-20. Local only: no model calls, no upload, no Rust/Lean edits.
Script: `runs/k1_k7_dynamic_attack_20261220.py` (rerunnable, ~15 s).
Output: `runs/k1-k7-dynamic-attack-20261220.json`.
Kill criteria: `rust/research/syndrome-witness-prior-art-20261219.md` §6 (K1, K7).

## Verdict up front

- **K1 (syndrome decoding of real errors): downgrade triggered.** At every
  check count r ∈ {3, 5, 7, 9}, more than 50% of pooled content-wrong
  replies lie beyond the decoding radius ⌊r/2⌋ — the prespecified kill
  signal. Syndrome bounded-distance decoding does **not** diagnose the
  dense, systematic errors these attack tasks actually produce; it mostly
  (safely) refuses. Surviving claim: exact recovery of sparse errors plus
  a compact fingerprint, nothing more.
- **K1 miscorrection clause: not triggered.** 0 miscorrections in 20
  strict-wrong replies at every r, under both encodings tested (threshold
  was >10%). The bounded-distance decoder flags beyond-radius instead of
  inventing a sparse story — under these parameters (q > n forced).
- **K7 (similarity): coarse-label cosine is misleading, killed as a
  magnitude measure; syndrome similarity demoted to index/hash.** Coarse
  (position, form) rate cosine = 0.9701 while exact error-vector cosine =
  0.0463 and strict scores are 0/15 vs 14/15 on the same 15 tasks.
- Headline ruler unchanged. Diagnostic only.

## Data and denominators (exact)

Context tracker, verified by running it (and re-run inside the script):
both reply files are **FRESH** on engine build
`prompt-correspondence-fix-20261219`.

- Muse: 15 rows, 15 unique tasks (L24/L40/L56 × 5), 15 valid, 0 strict
  pass, 15 strict-wrong. **In-agent replies with prior project knowledge**
  (contamination caveat recorded in the source file) — not an isolated
  model measurement.
- DeepSeek 1214: 50 raw rows = 21 valid scored replies + 21 unscored
  duplicates + 8 provider-error rows. Deduplicated by task: 25 tasks,
  21 valid (L24–L80 × 5, L120 × 1), 16 strict pass, 5 strict-wrong.
  **L120: 1 valid, 4 provider-disconnected** (`RemoteDisconnected`),
  excluded from every denominator and counted separately.
- Pooled: 36 valid, 20 strict-wrong, of which 19 content-wrong (w > 0)
  and 1 form-only wrong (w = 0). Pooling mixes models and unequal levels
  (Muse L24–L56, DeepSeek L24–L120); per-model numbers are primary.
- This is an attack-escalation sample (levels raised to break each model),
  so error weights are biased dense relative to a fixed battery. Small n
  throughout; Wilson 95% intervals are in the JSON.

## Error-weight definition

Parsing: line index = row, token index within its own line = column; a
token ≠ `..` is colour+symbol, symbol identity = 2nd character. This
reproduces the prior analysis file's `symbol_position_correct` and
classification for every valid reply (asserted in the script; totals
127/360 Muse, 631/644 DeepSeek match).

Primary content weight **w** = number of ideal symbols whose
(row, col, colour) differs from the ideal, plus missing symbols, plus
extra/duplicated occurrences. In this data missing/extra/duplicated = 0
in all 36 valid replies, and colour-only errors (right position, wrong
colour) = 0; only 2 symbols anywhere differ in colour (Muse L56-4, also
displaced). Errors are almost purely symbol displacement. Secondary
cell-Hamming weight (token mismatch over the union grid) is roughly 2w,
as expected for displacements; per-reply values are in the JSON.

Form is kept separate: form-malformed = wrong row count or any row width
≠ ideal width. 7 of 20 strict-wrong replies are form-malformed
(Muse 3/15, DeepSeek 4/21 valid); 6 of those also have content errors,
1 is form-only (DeepSeek L80-5: w = 0, all 44 symbols exactly placed,
extra `..` tokens). A content syndrome is blind to that reply: syndrome
zero, verdict wrong. Form must stay a separate reported object (§3.9 of
the prior-art note, confirmed in data).

Wrong-reply weights w:
- Muse (15): 30, 28, 27, 26, 25, 20, 19, 15, 14, 9, 7, 5, 4, 2, 2
  (n = 16/24/32 symbols by level; median 15).
- DeepSeek (5): 7, 3, 2, 1, 0 (n = 64/44/24/44/44).

## K1 results: beyond-radius fractions

Fraction of content-wrong replies with w > ⌊r/2⌋ (kill signal: > 50%):

| r | radius | Muse (of 15) | DeepSeek (of 4) | pooled (of 19) |
|---|--------|---------------|-----------------|----------------|
| 3 | 1 | 15/15 = 100% | 3/4 = 75% | 18/19 = 94.7% |
| 5 | 2 | 13/15 = 86.7% | 2/4 = 50% | 15/19 = 78.9% |
| 7 | 3 | 13/15 = 86.7% | 1/4 = 25% | 14/19 = 73.7% |
| 9 | 4 | 12/15 = 80% | 1/4 = 25% | 13/19 = 68.4% |

With the strict-wrong denominator (20 pooled, counting the form-only
w = 0 reply as within radius): 90%, 75%, 70%, 65% — still > 50% at
every r. Muse alone triggers the kill at every r; DeepSeek alone
triggers it only at r = 3 (its few wrong replies are sparse — it mostly
either solves exactly or fails on form). Pooled Wilson 95% interval at
r = 9 is [46.0%, 84.6%] (content-wrong denominator), so the point
estimate crosses the prespecified threshold but small-n uncertainty
includes 50%; the honest statement is "kill signal triggered on this
sample, not yet a precise population rate".

Scale note: r = 9 checks against n = 16 symbols (L24) is already
redundancy over half the degrees of freedom, and 80% of Muse's wrong
replies are still beyond radius. Covering w ≈ 25 (typical Muse L56
error, n = 32) would need r ≥ 50 > n — impossible for a syndrome over
those coordinates. Dense systematic error is structurally outside
bounded-distance decoding, exactly the §3.7 error-model mismatch.

## K1 results: simulated syndrome decoding (miscorrection)

Simulation mirrors the engine's actual Vandermonde checks
(`syndrome_witness.rs`, inspected read-only):
s_k = Σ_i (i+1)^k · e_i mod q, bounded-distance decode to weight
≤ ⌊r/2⌋, explicit beyond-radius flag otherwise. Two encodings:
(A) placement-value e (coordinate = symbol slot in ideal scan order,
value encodes row/col/colour, q = 100003 prime > n and > every value,
so e_i = 0 iff the symbol is exactly right);
(B) binary-indicator proxy e_i ∈ {0,1}, q = 67.
Decoder validated against brute-force subset search (r ∈ {3,5} all
content-wrong replies, r = 7 for n ≤ 32) plus 480 synthetic in-radius
patterns: 588 checks, all passed.

Outcomes were identical under both encodings, at every r:
every in-radius error was recovered **exactly** (pooled: 1/20, 4/20,
5/20, 6/20 strict-wrong at r = 3/5/7/9), every beyond-radius error was
**flagged, not decoded**, the form-only reply gave syndrome zero, and
**miscorrections = 0/20 at every r** — the >10% miscorrection kill
clause is not triggered. Caveat: q > n is forced by the construction
(evaluation points 1..n distinct mod q), which makes accidental
in-radius aliasing rare; this safety does not transfer to a small-q
blocking regime (§3.5), which was not simulated. The failure mode here
is not confident misdiagnosis, it is no diagnosis: at r = 9 the decoder
still refuses 13 of 19 content-wrong replies. A syndrome of 9 field
elements (~153 bits at q = 100003) is compact, but what it compactly
stores is mostly "beyond radius" — the exact error vector, which the
engine already has by subtraction, remains the diagnostic object.

Not tested (cannot be, from existing replies): the K1 clause comparing
syndrome decode vs violated-constraint list on cause-label accuracy /
next-task prediction. No cause labels or next-task outcomes were
collected for that comparison. It stays open, and the burden is on the
syndrome to beat the exact diff / constraint list, per §3.1.

## K7 results: exact vs coarse vs syndrome similarity (15 shared tasks)

Shared tasks L24/L40/L56 × 5; 360 symbol coordinates total.
Muse strict 0/15, DeepSeek strict 14/15; outcome agreement 1/15.

- Exact binary error vectors (coordinate = symbol slot within task,
  concatenated): Muse 233 error coordinates, DeepSeek 2, overlap 1.
  **Cosine = 0.0463, Jaccard = 0.0043.** Coordinate agreement including
  both-correct = 0.3528 (dominated by Muse's density, not similarity).
- Coarse labels, engine's exclusive classification: Muse
  (position 0.80, form 0.20), DeepSeek (0.0667, 0.0) →
  **cosine = 0.9701**, reproducing the prior analysis `pattern_cosine`.
  The exclusive classification also hides content errors inside
  malformed replies: Muse's true content-error task rate is 15/15 = 1.0,
  not 0.80. With non-exclusive labels (1.0, 0.20) vs (0.0667, 0.0) the
  cosine is even higher, 0.9806. Cosine is scale-invariant: it sees both
  vectors "mostly position" and erases the 12× magnitude gap and the
  0/15 vs 14/15 outcome gap. As a similarity claim it is misleading in
  exactly the way K7 was designed to catch.
- Syndrome fingerprint similarity (r = 7, placement encoding, fraction
  of equal syndrome components over 15 tasks × 7): 0/105 with engine
  evaluation points i+1, and 0/105 with shifted points i+2 (proxy).
  Directionally it agrees the models differ, but it saturates at zero
  for any nonzero-vs-zero comparison, carries no magnitude, and is
  basis-dependent in principle (§3.6). It adds nothing over exact e,
  which is available and strictly more informative.

K7 verdict: coarse-label cosine killed as a cross-model similarity
measure (report rates and gaps, not their cosine). Syndrome similarity
demoted to index/hash per the prespecified rule (loses to exact e);
the held-out-prediction clause of K7 remains untested — 2 models and
15 shared tasks cannot test it — so no positive similarity claim
survives on this evidence.

## Limits

Attack-escalation bias (dense errors by design), Muse in-agent
contamination, DeepSeek provider-route caveats (route-default effort,
4 L120 disconnects), small denominators (19 pooled content-wrong,
4 DeepSeek content-wrong), one task family (relational rules), and
encodings chosen by us (placement-value / binary proxy) rather than a
shipped SCWG presentation layer. A fair-battery rerun (fixed levels,
isolated models, more wrong replies per model) could move the
beyond-radius fractions, especially DeepSeek's; it cannot plausibly
rescue dense-error decoding at r ≤ 9 for Muse-like failure modes,
where w exceeds the radius by up to 7×.

## Bottom line

On real replies from the current engine, syndrome bounded-distance
decoding is safe but mostly silent: 0 miscorrections, exact recovery
only for the sparse minority, beyond-radius refusal for 68–95% of
content-wrong replies depending on r. K1's >50% beyond-radius kill
signal triggers pooled and for Muse at every r ≤ 9; K7's coarse
similarity is shown misleading (0.97 vs exact 0.046). What survives:
syndrome as compact fingerprint / blind-scoring check with explicit
beyond-radius flagging, exact error vectors for all diagnosis and
similarity, form reported separately. No headline change.
