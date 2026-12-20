# K4(iii) rerun on current binary/code — 2026-12-20

Local only. No upload, no model/provider calls. This resolves contradiction
C1 in `k1-k7-status-matrix-20261220.md` (older binary 60 exact-duplicate
pairs vs later binary 0/240) by re-running the exact K4(iii) protocol from
`k4-k5-local-20261220.md` / `runs/k4_k5_local_20261220.py` on (A) the
existing release binary as found and (B) a fresh release build of the
current source. Script: `runs/k4iii_current_binary_rerun_20261220.py`
(sha256 `38f5cddb6e67cda7a2a4aadcb227ba229a73bc3844834dbfdb2e58eb6a94d239`;
protocol, kill rules, adversarial checks and the secondary fresh-seed
sample were prespecified in its header before it was first run).
Two consecutive runs byte-identical (output sha256
`b7ec4bcfd96acc83b567f720f76bdefddd05007df84e71dc521217d79077a307`).

## الخلاصة بالعربي

- **على نفس العينة الأصلية بالحرف (240 مهمة، seed_start 900001):
  صفر تكرار تام.** البنري الحالي الموجود والبناء الطازج من السورس
  الحالي الاتنين: 240 نصًا مختلفًا من 240، صفر أزواج مكررة من 28680
  زوج، صفر تصادم من المحرك نفسه، و240 حلًا مثاليًا مختلفًا.
  يعني نتيجة «60 زوج مكرر» كانت على بنري أقدم فيه عيب semantic،
  ونتيجة «صفر من 240» هي اللي بتوصف الكود الحالي على العينة دي.
- **لكن التكرار التام ما اتلغاش نهائيًا:** في عينة ثانوية محددة
  مسبقًا ببذور جديدة (seed_start 900241، 240 مهمة تانية) على البناء
  الطازج طلع **زوج واحد مكرر تمامًا من 28680**، برضه في semantic:
  مهمتين «ارسم حرف ن» على 17×17 بالرمز +، بذرتين 900279 و900435،
  نفس النص ونفس الحل. فبند القتل المحدد مسبقًا (أزواج مكررة > 0)
  لسه بيطلق على بذور جديدة، لكن بمعدل أصغر بكتير: 1 بدل 60،
  ومش 4 مجموعات من 6 زي العيب القديم. ده تصادم فضاء مهام محدود
  في semantic، مش العيب البنيوي القديم.
- **التشابه القريب** (Jaccard ≥ 0.90): 1186 زوج من 28680
  (4.1353%) على البناء الطازج، تحت حد القتل 5%، فالبند ده نجا
  زي قبل كده (كان 1290 = 4.4979% على البنري الأقدم).
- **هيكل semantic لسه الأضعف:** 26 هيكلًا مختلفًا من 36 في العينة
  الأساسية (نفس رقم K4(i))، و21 من 36 في عينة البذور الجديدة.
  إصلاح التكرار التام ما حلش ضيق قالب semantic.
- فحص مضاد: زرعنا نسخة مكررة فالكاشف لقاها (زوج واحد، 239 مختلف)،
  وزرعنا ثلاثية فعدّ 3 أزواج بالضبط، ونص مختلف بحرف واحد ما اتعدش
  تكرارًا تامًا. الكاشف شغال، والصفر مش عمى أداة.

## Protocol (exact rerun, recoverable in full)

Profile: 8 families (symmetry, tiling, pyramid, irregular,
symmetry_tiling, symmetry_irregular, semantic, compositional) × sizes
[13,17,25] × contents [single,multi] × symbols [+,#], permutation=false,
seed_start=900001, count=240, strict_distinct=false, seed_encoding="slot";
CLI `battery --profile <profile> --allow-collisions`. Kill rules as
prespecified originally: exact prompt-duplicate pairs > 0, OR
near-duplicate pairs (token-set Jaccard ≥ 0.90, tokens = lowercase regex
`[a-z0-9]+|[^a-z0-9\s]`) > 5% of 28680 unordered pairs.

Binaries / source state (all 2026-12-20, UTC):

- A existing `rust/target/release/symbol-engine`: sha256
  `5e431bcd6e0bc6981579cfad15f5ab4577fd7ec40eb36e123fc3bda5c78e32a7`,
  mtime 00:26:49, 5,120,616 bytes. Different from both earlier binaries
  (`572ed20b…` with 60 pairs, `a2690f1a…` with 0) and older than the
  current `battery.rs` (mtime 03:52:47, sha256
  `7b2c9da7c6db9a8317d50ea89837323c7040e5fd5d775e47368fa8f63340b06e`).
- B fresh build of current source: `~/.cargo/bin/cargo build --release
  -p engine-cli --target-dir /tmp/k4iii-target` (exit 0, 2m00s; separate
  target dir, existing binary untouched), sha256
  `65523c97c0010124cd699f87bbb4e4d99b6f7ff72c3c4e9dac132e103f1c0a59`,
  mtime 09:19:49, 5,428,376 bytes. Newest source file mtime before the
  build was 08:53:23 UTC and `battery.rs` hash was unchanged after it,
  so B is a build of the source as found.
- Run command: `python3 runs/k4iii_current_binary_rerun_20261220.py
  /tmp/k4iii-target/release/symbol-engine` (exit 0).

## Results — primary sample (seed_start 900001, seeds 900001–900240)

Both A and B: 240 tasks generated, seeds consumed 240, seeds skipped 0,
grid 78 combinations, 240/240 `unique=true`, engine-reported
distinct_tasks 240, collisions 0, distinct_ideals 240.

- Exact prompt-duplicate pairs: **0/28680** (A and B). Distinct prompts
  240/240, duplicate groups: none. Prompt+ideal pairs 0, ideal-only
  pairs 0, distinct ideals 240/240.
- Near-duplicate pairs (Jaccard ≥ 0.90): A 1185/28680 = 4.1318%;
  B **1186/28680 = 4.1353%**, below the 5% kill bound (old binary:
  1290/28680 = 4.4979%). Tasks with a nearest neighbour ≥ 0.90:
  A 198/240, B 200/240 (old: 201/240). The A↔B difference is exactly
  1 near pair, in compositional (A 0, B 1 within-family).
- Per family (n, exact pairs/within-family pairs, distinct prompts,
  near pairs, skeleton-B distinct — B binary; A identical except
  compositional near 0):
  compositional 36, 0/630, 36, 1, 36/36; irregular 19, 0/171, 19, 94,
  19/19; pyramid 37, 0/666, 37, 250, 34/37; semantic 36, 0/630, 36,
  57, 26/36; symmetry 37, 0/666, 37, 92, 37/37;
  symmetry_irregular 19, 0/171, 19, 112, 19/19;
  symmetry_tiling 19, 0/171, 19, 109, 19/19; tiling 37, 0/666, 37,
  176, 37/37. (Skeleton B = K4(i) definition: ASCII digit→`#`,
  non-alphanumeric/non-space/non-newline→`@`, letters retained.
  Disclosure: the first run of the new script masked Arabic letters
  too, giving semantic 20/36; that descriptive metric was corrected
  to the K4(i) definition and the script rerun — exact/near counts
  were identical before and after the correction.)

## Secondary fresh-seed sample (prespecified, seed_start 900241)

Same profile, count 240, seeds 900241–900480, binary B only:
240 tasks, seeds consumed 240, skipped 0, 240/240 `unique=true`,
engine distinct_tasks 239, collisions 1.

- Exact prompt-duplicate pairs: **1/28680**; distinct prompts 239/240;
  one duplicate group of size 2; prompt+ideal pairs 1; ideal-only
  pairs 1; distinct ideals 239/240.
- The pair: both semantic, size 17, content single, symbol `+`,
  seeds 900279 and 900435; prompt sha256
  `a2abf1464fd79bead94470d7811f10c2f2d10c5464214953e39c8cb483a3817d`,
  beginning "Draw the Arabic letter 'ن' in its isolated form. Draw your
  answer on a 17 by 17 grid … using only the symbol '+' …".
- Per family exact pairs: semantic 1/630 (35 distinct prompts/ideals
  of 36); all other 7 families 0 (compositional 0/630, irregular
  0/171, pyramid 0/666, symmetry 0/666, symmetry_irregular 0/171,
  symmetry_tiling 0/171, tiling 0/666).
- Near pairs 1206/28680 = 4.2050% (< 5%); nearest-neighbour ≥ 0.90
  for 204/240 tasks. Skeleton-B distinct: semantic 21/36, pyramid
  35/37, tiling 36/37, other 5 families full (36/36, 19/19, 37/37,
  19/19, 19/19).

## Adversarial / refutation checks

- Planted duplicate (copy prompt[0] over prompt[1]): detector reports
  exactly 1 exact pair, 239 distinct (primary A and B). Planted triple
  (prompts 0,1,2 identical): exactly 3 pairs, 238 distinct. On the
  secondary sample (base 1 pair): planted copy → 2 pairs/238 distinct,
  triple → 4 pairs/237 distinct, as Counter arithmetic requires.
- Near-miss (prompt[0] + one character): not counted as exact
  duplicate. So the primary 0 is a measured zero, not detector blindness.
- The fresh-seed secondary sample was the refutation attempt against
  "duplication is fixed": it succeeded in finding 1 exact pair, so the
  strong form of that claim is refuted; the weak form (the old
  structural 60-pair semantic defect is gone on the original sample)
  stands.

## Verdict and limits

- C1 resolved for the original sample: current code (both the existing
  release binary `5e431bcd…` and a fresh build `65523c97…`) gives
  0/28680 exact-duplicate pairs at seed_start 900001; the 60-pair kill
  is historical, scoped to the older binary `572ed20b…`.
- K4(iii-a) as a general claim is **not** cleared: on prespecified
  fresh seeds the same current code produced 1/28680 exact-duplicate
  pairs (semantic), which fires the prespecified >0 kill rule. Rate
  comparison: 60/28680 (old, structural) → 0/28680 (original sample,
  current) → 1/28680 (fresh sample, current). With collisions allowed
  (`strict_distinct=false`) semantic's finite task space still collides;
  the default strict-distinct path would skip such a seed, hiding rather
  than removing the narrowness.
- K4(iii-b) near-duplication survived again: 4.1353% and 4.2050% of
  pairs, both < 5%, on one surface metric inflated by template
  boilerplate; survival is not a diversity proof. Semantic skeleton-B
  26/36 (primary) and 21/36 (secondary) remains the weakest family.
- Limits: 2 samples × 240 tasks, 8 battery families only (relational,
  noise/language, READ etc. not sampled), sizes ≤ 25, permutation off,
  one profile. Exact duplication is prompt-text identity; near
  duplication is one token-set metric. No claim about all seeds, sizes
  or families, and no headline claim is changed beyond the above.
