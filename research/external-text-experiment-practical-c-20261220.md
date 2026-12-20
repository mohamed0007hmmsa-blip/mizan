# Track C practical experiment — external texts (2026-12-20, local, no upload, no core edits)

Question: does the engine's pattern machinery (noise / distortion /
mixed / manual / trace / space) behave accurately on **external**
texts with planted known transformations, and where does it break?

Binary: `target/debug/symbol-engine` built 2026-12-20 12:48 UTC,
sha256 `132c0c010d15a026…` (newer than every Rust source at start;
release binary is from 00:26, pre-fix, and was NOT used).
Script/JSON/summary: `external-text-experiment-practical-c-20261220.py/.json/-summary.json`.
Isolated proof pair: `external-text-ladder-proof-practical-c-20261220.lean/.rs`.

## Sources (8, short excerpts only, searched/fetched 2026-12-20)

1. Pride and Prejudice, Austen — https://www.gutenberg.net.au/ebooks/m00008.html
2. Alice's Adventures in Wonderland, Carroll — http://www.gutenberg.org/files/11/11-h/11-h.htm
3. UDHR Art.1 EN — https://www.ohchr.org/en/human-rights/universal-declaration/translations/english
4. UDHR Art.1 AR — https://www.un.org/ar/about-us/universal-declaration-of-human-rights/
5. UDHR Art.1 DE — https://www.institut-fuer-menschenrechte.de/menschenrechtsschutz/datenbanken/datenbank-fuer-menschenrechte-und-behinderung/detail/allgemeine-erklaerung-der-menschenrechte
6. Photosynthesis, Wikipedia (CC BY-SA) — https://en.wikipedia.org/wiki/Photosynthesis
7. Water cycle, NASA GPM — https://gpm.nasa.gov/category/faq-category/precipitation/climate-hazards-and-water-cycle
8. RFC 9110 abstract, IETF — https://www.rfc-editor.org/rfc/inline-errata/rfc9110.html

Each source: question = excerpt fragment (≤10 words), answer = key
phrase from the same passage (2–4 words). This tests transformation
+ scoring on external text, NOT model comprehension (no model calls;
see Limits).

## Review of previous teams (what this builds on, not repeats)

- Extensions-core audit (2026-12-20): forged acceptance classes,
  empty/whitespace ideals, seed/task leakage, dataset one-question-
  two-answers — fixed, valid-input fingerprints unchanged.
- Manual/trace audit (2026-12-20): 56/56 planted defects reproduced
  then fixed (empty evidence, NaN, cycles, vacuous similarity).
- Prompt/scorer/certificate audit: prompt format statement, battery
  gate binding, extension leakage/distinctness — fixed.
- Track B (pattern discovery, done): ladder L0–L6, current L2 solid /
  L3 demonstrated / L5 partial; systematic detection reliable only
  p≥.5 at n≥20/cell; similarity % alone uncalibrated; vacuous
  Jaccard flagged. Track C is the instrument side of B's ladder:
  these external-text tasks are what would feed B's cells, so C's
  classification conflations (below) cap B's L1–L2 exactly as B
  warned (kind derivation conflates signals).
- Gap C fills: none of the above ran the text extensions on
  non-built-in, external, multilingual text with planted mutants.

## Main matrix: exact counts

160 tasks attempted = noise 80 (5 styles × density 1,3 × 8 sources)
+ distort 48 (6 modes × 8) + mixed 32 (4 styles × 8), one seed per
source (20261220+index). Mutants per task: ideal, plain answer,
one-char, extra token, empty, swapped words, wrong-answer-right-
encoding, plus valid-alternative distortion (distort only).

- Generation: 156/160 accepted, all 156 `unique:true`;
  4 loud rejections, all noise `permutation` on non-Latin text
  (Arabic ي ×2 densities, German ü ×2): "permutation style cannot
  encode letter … only Latin letters and digits are permuted".
  So permutation rung excludes ar/de answers — a coverage limit,
  correctly loud, not silent.
- Prompt leakage: plain answer in prompt 0/156, plain question
  0/156. (Gen JSON metadata does carry plain_question/answer —
  engine-private; only the prompt field may be sent to a model.)
- Verdict accuracy vs planted expectation: **1138/1138**
  (noise 530/530, distort 384/384, mixed 224/224; 2 wrong-encoded
  mutants skipped because the other-language answer cannot be
  permutation-encoded, counted as skipped, not passes).
- Ideal 156/156 verdict 1 "exact". Plain answer 156/156 verdict 0
  "right_answer_wrong_encoding", content mean 1.0 in all three
  modules, form mean noise 0.352 / mixed 0.303 / distort 0.854 —
  content/form separation works; distort plain is form-close.
- One-char mutant: 156/156 verdict 0; classification
  wrong_answer_right_encoding 149, both_wrong 7 (all distort).
  Content mean 0.940/0.940/0.832, form 1.0/1.0/0.992.
- Extra token: 156/156 verdict 0 "both_wrong" (content .67–.81).
  Empty: 156/156 verdict 0 "undecodable".
- Swapped words: 156/156 verdict 0, but classification splits
  wrong_answer_right_encoding 57 vs both_wrong 99 — word-length
  changes shift the gap pattern, so a pure content-order error is
  often labelled form-wrong too. This is B's L1 conflation in C's
  modules: verdict is exact, the error *kind* is not clean.
- Wrong answer, right encoding: 154/154 scored verdict 0
  (noise 74 + mixed 32 all wrong_answer_right_encoding;
  distort 12 that + 36 both_wrong, form mean 0.389 — distort
  form is judged against the original plain, so a correctly
  distorted wrong answer still looks form-wrong).
- Valid-alternative distortion (donor moved to another position,
  non-canonical): **48/48 verdict 1** — the equivalence class is
  honoured, not just the canonical ideal. (Harness bug found and
  fixed en route: alt construction initially skipped 3–6 cases
  nondeterministically via set iteration; final construction is
  deterministic, all 48 attempted.)

## Edge cases + random attacks + the one real hole

- Edge generation 42 = 14 cases × 3 modules (digits, decimal,
  hyphen, apostrophe, uppercase, umlaut/ß, Arabic diacritic, `#`,
  separator chars, one-letter words, punctuation question, long
  answer, `x = y`, percent): 39 accepted, 3 loud rejections
  (noise symbol `#`/`!`/`=` in use by the pattern). Accepted:
  ideal verdict 1 in 39/39; plain answer verdict 0 in 38/39.
- The exception is the finding: mixed `x = y` plain scored
  verdict 1 "exact". Follow-up probe (12 = 4 answers × 3 modules):
  answers whose tokens are all one character (`x = y`, `a b c`,
  `1 2 3`, `I a`) encode to themselves under noise 4/4 and mixed
  4/4 (ideal == plain, plain verdict 1), because encoding only
  inserts noise between characters and such tokens have no gaps.
  Distort 0/4 escape (every part is distorted). A noise/mixed task
  with such an answer measures no encoding at all — vacuous task,
  same family as B's vacuous-Jaccard warning.
- Random mutation attacks: 48 sampled ideals (16/module), one
  random replace/delete/insert/swap each: 46 verdict 0, 1 skipped
  (mutation == ideal), 1 verdict 1 — a distort swap that is a
  legitimate valid-alternative distortion (verified independently),
  not a false accept. False accepts: 0/47 scored.

## Manual / trace / space (planted, external phrases)

- Manual: 8 items (one per source), 7 answer variants × 8.
  Exact 80/80 excellent; UPPER 80/80 (case-insensitive default);
  first-word possible 40/80 pass; upper+period 0/80, extra-word
  0/80, wrong-other 0/80, missing 0/80 with all 8 named missing,
  band null on zero evidence. `headline:false` throughout.
  Sharp edge: punctuation/extra word earn nothing under defaults —
  user must opt into strip_punctuation/overlap; documented
  behaviour, but a manual suite copied from real text will
  zero-score near-misses unless configured.
- Trace: 24 planted traces (error at step 0–5 ×3, clean ×3,
  missing-premise ×3), 6 steps each: first_error correct 24/24,
  propagated set = exactly the downstream chain, cascade exact.
- Space: 30 brute-force spaces (domains from external word
  lengths, 6 constraint kinds): engine count == independent
  Python enumeration 30/30, exhausted 30/30, truth distribution
  0 solutions ×1, 1 ×1, 3–17 ×28. check_no_ideal: 16/16
  (8 planted pass, 8 planted fail). Note: engine `diff` is
  b−a=value; my first Python truth used a−b and "disagreed" 2/30 —
  harness bug, fixed, not an engine defect.

## The last ladder (external-text encoding rungs, aligned with B)

- L0 plain/manual exact on external phrase. Passed (80/80).
- L1 noise fixed d1 / mixed fixed, EN short answer. Scorer exact.
- L2 distort insert + noise alternating/runs d2–3. Scorer exact;
  valid-alt class honoured 48/48.
- L3 distort substitute/chain/inverse, mixed growing/mirrored,
  ar/de answers. Scorer exact; classification conflation appears
  (swapped/wrong-encoded distort → both_wrong).
- L4 noise permutation + mirrored d3 + long/punct/digit answers.
  Latin-only ceiling: ar/de loud-rejected 4/4 attempts.
- L5 adversarial/vacuous audit: single-char-token escape found
  (8/8 noise+mixed), random attacks 0 false accepts, edge
  collisions loud. NOT passed until the guard below lands.
- L6 composed transforms (noise∘distort, mixed∘permutation) +
  model ceiling escalation to a confirmed 0% round (diagnostic,
  separate from headline) feeding B's L2/L3 cells at n≥20/cell.
  Not reached: composition does not exist; no model run here.
Current level: scorer discrimination saturated at L1–L4
(1138/1138); ladder difficulty for models is unmeasured by C.

## Next step: Lean proof guess + Rust same as proof

Guessed next step = close the L5 vacuous-task hole.
Lean `external-text-ladder-proof-practical-c-20261220.lean`
(standalone, compiles, 0 sorry, 7 theorems + 1 refutation):
encode [] = [], encode [c] = [c], all-singleton answer is a fixed
point; length(encode) ≥ length, and length ≥ 2 with nonempty
separator ⇒ encode ≠ identity; insertion at any position removes
back to plain (equivalence fiber); refutation: insertion positions
collide (`insertAt 0 'a' ['a'] = insertAt 1 'a' ['a']`), so class
size is not always length+1; head mutant ≠ original.
Rust mirror `…-practical-c-20261220.rs`: same definitions,
`rustc --test` 4/4 passed, exhaustive over alphabet {a,b,x}
length ≤5 (364 strings: identity iff length ≤1, positional decode
round-trips) and insertion-removal exhaustive length ≤5.
Proposed core change (NOT implemented, core untouched): reject or
reseed noise/mixed tasks whose plain answer has no token of
length ≥ 2, loudly, like noise-symbol collisions; mirror test
`answer_has_encodable_gap` is in the Rust file. Rust↔Lean
correspondence of the engine itself remains tested, not proven.

## Practical Muse / DeepSeek measurement

Not done, honestly: a 12-prompt Muse self-answer sample was
generated but its tool output was flagged by a safety check, so it
was not acted on or scored (prompts file kept, answers none);
in-agent Muse would be contaminated anyway (I authored the
source/answer pairs). DeepSeek needs a vault approval press per
use and no model-call authorization was in this task. The ladder
above is ready for a matched Muse/DeepSeek run at L1–L4 with
B's n≥20/cell requirement; scorer accuracy here (1138/1138)
means model errors on those rungs would be model errors, not
ruler errors — except L5 vacuous answers and L4 permutation
language exclusion, which must be excluded/guarded first.

## Limits

8 short excerpts, 1 seed/source, answers 2–4 words: scorer
discrimination on longer/external-noisier text (OCR errors, RTL
mixing inside a token, combining marks beyond one diacritic) is
untested. Mutants are planted, not model-generated; classification
confusion on real model replies may differ. READ module not
exercised (no CLI entry for external-text READ; description
verification is drawing-based). Counts exact for stated seeds;
binary is debug build of 2026-12-20 12:48 UTC — if core changed
after, rerun the script (deterministic; ~3 min).
