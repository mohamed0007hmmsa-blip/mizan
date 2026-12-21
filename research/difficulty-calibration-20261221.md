# Difficulty calibration — do declared levels order observed difficulty? (2026-12-21, local only)

No model API calls. No headline ruler/level changed. Reproduce:
`python3 tools/difficulty_calibration.py` (exit 0, ~18 s; needs
`target/release/symbol-engine`, rebuilt fresh this round) and
`python3 tools/test_difficulty_calibration.py` (5/5, exit 0).
Full machine output: `research/difficulty-calibration-20261221.json`.
Saved rows recomputed from files, never from summaries: scored rows only
(verdict present, no provider error), deduplicated by task id (first
scored row kept). An *inversion* = a higher declared level looking
easier than a lower one (strict rate strictly higher, or mean content
error strictly lower); ties are neither. Spearman rho is over
individual tasks with tie-averaged ranks.

## Verdict in one paragraph

Levels order difficulty **coarsely and only in some branches**.
Mosaic, nested, and letter-distortion order cleanly in saved data;
relational orders except its lowest rung; the noise ladder barely
orders at all for two of three models; pooled spatial "size" does not
order (sign flips per model) because size is confounded with family.
Structurally, level is mostly a size dial: at fixed
size+symbols+rules, relational level changes almost nothing, and
several proxies saturate (rule kinds at L8, mosaic classes ~L24) while
the content-error metric itself gets *easier* for a cheap empty board
as relational level rises. 4 of 9 Sol branches have no declared
difficulty axis at all, so their ordering is untestable, not calibrated.

## 1. Saved data (exact counts)

### Sol all-branches wave 1 — 108 scored of 325 rows (109 provider-error rows excluded, 0 duplicates; wave 2 = no-data, never zero)

- **mosaic** (level, n=2/level): L8 2/2, L12 1/2, L16 0/2, L24 0/2,
  L32 0/2, L40 0/2. Strict inversions 0/15 pairs; content-error
  inversions 2/15 (L12 cerr 0.163 > L16 0.118; L24 0.615 > L32 0.519).
  rho(level, verdict) = -0.73, rho(level, cerr) = +0.85.
- **nested-attack** (level, depth also rises 3→6 — confounded):
  0/2 strict at every level L8..L80; cerr 0.333, 0.833, then 1.000
  from L24. Inversions 0/15. Ordering is real but saturated: past L24
  the branch cannot distinguish levels for this model (floor effect).
- **relational-rules** (level, n=2/level): L8 1/2 cerr 0.500,
  L14 2/2 cerr 0.000, L24 0/2, L40 0/2, L56 0/2, L80 0/2.
  Strict inversions 1/15, cerr inversions 3/15 — all caused by L8
  looking harder than L14 (and cerr-wise than L24/L40).
  rho(level, verdict) = -0.62, rho(level, cerr) = +0.43.
  With n=2/level this may be one unlucky task (relational-rules-1,
  cerr 1.000); it is not proof L8 > L14, but the ladder as measured
  does not order at its bottom rung.
- **noise-channel** (axis = density 1..4): 3/3, 4/5, 2/2, 2/2.
  Inversions 2/6 strict and 2/6 cerr (density 2 worse than 3 and 4);
  rho ≈ +0.05 / -0.05 — no ordering signal at this n.
- **noise-distort-letter** (axis = insert < substitute < chain-insert):
  4/4, 3/4, 2/4; inversions 0/3; rho -0.47 / +0.45. Orders.
- **No declared axis** (ordering untestable): crosslingual 12/12,
  mixed-language 11/12, glyph-drawing 4/12, read 7/12.

### Noise ladder L1..L4, n=10/level, same seeds

- Muse: 10,10,10,7 of 10; inversions 0/6; rho -0.38/+0.38. Orders
  only at L4 (ceiling L1–L3).
- DeepSeek: 10,8,10,9 of 10; strict inversions 2/6 (L2 < L3, L2 < L4),
  cerr inversions 1/6; rho -0.04/+0.11. **Does not order.**
- Sol: 8,8,9,7 of 10; strict inversions 2/6 (L1,L2 < L3), cerr
  inversions 0/6; rho -0.06/+0.21. **Barely orders; L3 is misplaced
  or noise-dominated at n=10.**

### Distortion ladder L1..L3, n=10/level

- Muse 10,10,9; DeepSeek 10,10,3. Inversions 0/3 both;
  rho -0.23 (Muse, ceiling) and -0.68 (DeepSeek). Orders.

### Relational compare 2026-12-18 (18 tasks/model) — level confounded with mode

Levels 0..20 but each level is a different mode
(board/plan/oracle-plan/plan-board/repair), n=1 at most levels.
DeepSeek strict inversions 7/45, rho(level, verdict) = +0.03;
Muse inversions 14/45 strict and 14/45 cerr, rho = +0.13/-0.13.
**This battery cannot calibrate level** — it varies mode and level
together. Any level claim from it is unsupported.

### Spatial batteries, axis = size (permuted families excluded: 2/30 each, known 2026-12-19 prompt bug; n=28/model)

Pooled across families, size does **not** order:
Sol-final rho(size, verdict) = +0.33 (bigger = easier!), strict
inversions 10/21, cerr inversions 18/21; DeepSeek rho -0.07,
inversions 4/21 and 12/21; Muse rho -0.44, 4/21 and 8/21;
Sol-retest rho -0.13, 5/21 and 14/21.
Cause is confounding, visible in the rows: size 18 is only
semantic/custom, size 41 only classic families, sizes 29/31/36 are
compositional/custom singletons. Per family (n=1–5, too small to
calibrate): e.g. Sol-final symmetry 1/2 at 25, 2/2 at 33, 1/1 at 41
(inversions 2/3) vs DeepSeek symmetry 1/2, 1/2, 0/1 (0/3). The honest
statement: **within-family size ordering is unmeasured at usable n;
pooled size ordering is refuted.**

## 2. Fresh generation proxies (local engine, 5 seeds/level unless noted)

- **relational** L0..L80 (35 tasks, 0 errors): size 5→31, symbols
  4→44, rules 6→166, prompt 1,183→15,723 chars; rho = 1.00 for
  size/symbols/rules/cells (deterministic functions of level:
  size = 5 + level//3, symbols = 4 + level//2, rules = 6 + 2·level).
  But rule *kinds* saturate at 15/15 from L8 (rho 0.61), certificate
  length is ~124→131 chars (near-flat), and the cheap all-empty board
  content score **rises** 0.840 → 0.954 (rho +0.96) because occupied
  fraction falls 0.160 → 0.046. So mean content error across levels
  is biased: the same empty answer "improves" with level.
- **mosaic** L0..L40 (35 tasks): size 9→27 (rho 1.00), classes
  3→8.6 saturating from L24, prompt chars ~1,350→1,517 then flat
  (rho 0.46), certificate ~340 chars flat (rho -0.38), cheap
  majority-token content 0.114 → 0.027 (rho -0.73). Past ~L24 only
  output size grows; compositional difficulty proxies stop moving.
- **nested** depth fixed 3, L8..L80 (30 tasks): prompt
  7,388→48,621 chars, ideal tokens 228→3,288 (rho 1.00). In saved
  wave-1 data depth also rose with level, so saved ordering cannot
  be credited to level alone.
- **spatial** sizes 5..25, 3 seeds (69 tasks; irregular size 5
  refused 3/3, loud): symmetry rules constant 10 and pyramid
  constant 8 at every size, prompt ~1,063→1,081 chars — only output
  cells grow (25→625). Tiling rules 9.7→13.0, irregular 15.7→31.3.
  "Bigger" is output-length difficulty only for symmetry/pyramid.

## 3. Refutations (trying to break the calibration claim)

1. **Level = size relabelled (relational): CONFIRMED in part.**
   Fixed size 13, level sweep L0..L80 (35 tasks): symbols/rules still
   grow, cheap-empty content now *falls* 0.976 → 0.740 (rho -1.00) —
   the default-sweep rise was purely the size effect. Fixed
   size 13 + symbols 16 + rules 54, L0..L80 (25 tasks): every proxy
   identical (cells 169, occupied 0.095, edges 47.4, cycles 32.4,
   certificate 128.4 chars); only prompt grows 5,873→5,894 chars
   (colour-palette names). **Once dimensions are set, level itself
   carries no difficulty.** Level is a bundle dial, not a difficulty
   quantity.
2. **Content error as cross-level difficulty: REFUTED for relational**
   (empty-board baseline drifts 0.840→0.954 with level). Cross-level
   cerr comparisons need baseline normalisation or they misorder.
3. **Pooled spatial size ordering: REFUTED** (sign flips per model,
   family confounding above).
4. **Noise-ladder ordering for DeepSeek/Sol: REFUTED at n=10/level**
   (rho ≈ 0, inversions named above). L2/L3 placement is unsupported.
5. Saturation refutes "level keeps adding difficulty": rule kinds
   cap at L8, mosaic classes/prompt cap ~L24, nested saved cerr caps
   at 1.000 from L24, noise Muse caps L1–L3.

## 4. Proposal (NOT applied — needs Mohamed / evidence gate)

Do not silently change the headline ruler. Proposed, in order:
1. Report relational/mosaic difficulty as the decomposed tuple
   (size, symbols/classes, rules) beside level; treat level as a
   preset name, not a measured quantity.
2. Normalise relational content error against the empty-board
   baseline per task before any cross-level averaging.
3. Spatial: never pool sizes across families; calibrate size within
   family with n≥10/size before claiming a size ladder.
4. Noise ladder: collect n≥30/level (same seeds across models) before
   any L2/L3 remap; current data cannot justify reordering.
5. Give glyph/read/crosslingual/mixed a declared axis (or label them
   "uncalibrated axis" in reports) — 48/108 Sol wave-1 tasks
   currently have no testable difficulty ordering.
6. Mosaic levels above ~24 and relational kinds above L8: either add
   a proxy that still moves (classes/kinds) or declare the cap.

## 5. Limits

Saved n is small (2/level in Sol branches, 10/level in ladders,
1–5 per spatial family-size); several inversions could be single-task
noise. Results are model-as-reached-through-provider (Sol via relay
with hidden instructions, identity not guaranteed; Muse in-agent
context-contaminated; DeepSeek free route). Structural proxies are
not model difficulty; cheap-solver scores bound only trivial
strategies. hH (held-out performance = general capability) remains
the explicitly unproven premise; calibration of levels says nothing
about it. No upload was made or claimed.
