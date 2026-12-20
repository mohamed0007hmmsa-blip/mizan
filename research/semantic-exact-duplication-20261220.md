# Semantic exact duplication: root cause, placement fix, before/after — 2026-12-20

Local only. No upload, no model/provider calls. Ownership respected:
only `rust/crates/engine-text/src/semantic.rs` was edited, plus this
report and `runs/semantic_duplication_20261220.py`. Battery code
(`rust/crates/engine-cli/src/battery.rs`) was read, not edited.

## الخلاصة بالعربي

- **أعدنا إنتاج التصادم بالضبط قبل الإصلاح:** عينة seed_start
  900241 (240 مهمة) فيها زوج واحد مكرر تمامًا من 28680 زوج،
  البذرتين 900279 و900435، الاتنين «ارسم حرف ن» على 17×17
  بالرمز +، نفس النص ونفس الحل. عينة 900001: صفر من 28680.
- **السبب مش تجاهل بذرة في اختيار المحتوى:** اختيار المحتوى في
  battery بيستخدم البذرة فعلًا، لكن فرع الحرف فيه 48 محتوى بس
  (22 عربي + 26 لاتيني) وفرع الكلمة 66 كلمة عند مقاس 13 و17
  و50 عند 25، فتصادم نفس المحتوى متوقع إحصائيًا: العدد المتوقع
  لأزواج التكرار التام في عينة 240 هو 0.377 زوج تقريبًا، فزوج
  واحد مش مفاجأة. العيب البنيوي إن البذرة ما كانتش بتدخل النص
  ولا الحل أصلًا: نفس المحتوى = نفس المهمة حرفيًا مهما اختلفت
  البذرة، لأن كتلة التكوين دايمًا في المنتصف.
- **الإصلاح جوه semantic.rs بس:** البذرة غير الصفرية بتختار
  موضع كتلة التكوين جوه الشبكة اختيارًا حتميًا من كل المواضع
  الممكنة، والنص بيقول إحداثيات الكتلة صراحة زي ما كان. البذرة
  صفر تفضل المهمة المركزية القديمة. حرف ن على 17×17 بقى له
  99 موضعًا بدل موضع واحد؛ البذرتين المتصادمتين بقوا عند
  (1,7) و(1,1) فالنص والحل اختلفوا.
- **بعد الإصلاح على نفس العينتين:** 900241: صفر تكرار تام من
  28680 (كان 1)، تشابه قريب 1187 زوج = 4.1388% (كان 1206 =
  4.2050%). 900001: صفر من 28680 (زي ما كان)، تشابه قريب 1156
  = 4.0307% (كان 1186 = 4.1353%). الاتنين تحت حد 5%.
- **المساحة كبرت فعلًا:** مهام semantic المختلفة لكل (مقاس، رمز)
  عند 17: من 19901 إلى 1292454. العدد المتوقع لأزواج التكرار
  في عينة 240 نزل من 0.377 إلى 0.0065 تقريبًا، يعني حوالي
  58 مرة أقل.
- **لكن التكرار ما بقاش مستحيل رياضيًا:** المساحة لسه محدودة،
  فبذرتين ممكن يرسموا نفس المحتوى في نفس الموضع. المنع التام
  محتاج فرض التميّز على مستوى البطارية (strict_distinct) أو
  توسيع محتوى الفروع، وده برّه semantic.rs وبرّه ملكية الجولة
  دي، فما اتعملش.
- **قابلية المقارنة:** توزيع مهام semantic اتغير (الموضع بقى
  جزء من المهمة، ومسائل حسابية قليلة كانت مرفوضة بسبب تسريب
  إحداثيات المنتصف بقت قابلة للإصدار)، فنتائج semantic قبل
  وبعد مش نفس المسطرة ولا تتقارن بذرة ببذرة.
- اختبارات: `cargo test -p engine-text` — 83 ناجح، صفر فاشل
  (منهم 3 اختبارات جديدة للتصادم والحتمية وحارس التسريب).

## Reproduction (before)

Protocol = K4(iii) profile (`k4iii-current-binary-rerun-20261220.md`):
8 families × sizes [13,17,25] × contents [single,multi] × symbols
[+,#], permutation=false, count=240, strict_distinct=false,
seed_encoding="slot", `battery --profile <p> --allow-collisions`.
Script: `runs/semantic_duplication_20261220.py <binary> 900241 900001`.
Before binary: fresh release build of the source as found, sha256
`44b8cff3a7486de183f8df3869b52a3c9635fb594c5d07a2c10c7e664acc85af`.

- seed_start 900241: exact-duplicate pairs **1/28680**, distinct
  prompts 239/240, semantic exact pairs 1/630 (35/36 distinct),
  near pairs (Jaccard ≥ 0.90) 1206/28680 = 4.2050%, unique 240/240,
  engine collisions 1. The pair: seeds 900279 and 900435, both
  semantic, size 17, content single, symbol `+`, prompt sha256
  `a2abf1464fd79bead94470d7811f10c2f2d10c5464214953e39c8cb483a3817d`
  ("Draw the Arabic letter 'ن' … 17 by 17 … '+' …"), ideals identical.
  Byte-identical to the K4(iii) rerun finding.
- seed_start 900001: exact **0/28680**, near 1186/28680 = 4.1353%,
  semantic 36/36 distinct, unique 240/240.

## Root cause: birthday collision in a small content space

Content selection is in `battery.rs::semantic_task_for_combo`
(read-only here): a SplitMix64 stream seeded from seed+size+symbol+
content draws kind uniformly from {arithmetic, glyph, word}, then
content uniformly within the kind. So the seed is *not* ignored by
selection. The defect is downstream: `semantic.rs` built the prompt
and ideal purely from content+size+symbol, with the composition
block always centred, so the seed never entered the prompt or the
ideal. Same content draw ⇒ byte-identical task.

Effective distinct semantic prompts per (size, symbol) under the
battery parameters, enumerated exactly by the script (word pool and
digit glyphs read from source; arithmetic leak rule replicated —
answer stated as operand, grid dimension, block coordinate or
filled count; content single/multi does not appear in the prompt):

| size | arithmetic | glyph | word band | total before |
|---|---|---|---|---|
| 13 | 19617 | 48 | 66 | 19731 |
| 17 | 19787 | 48 | 66 | 19901 |
| 25 | 19796 | 48 | 50 | 19894 |

(Arithmetic drawable questions: 20295 = 8100 `+` + 4095 `-` +
8100 `*`; the rest are leak-rejected at centred placement, of
which 336/323/319 at sizes 13/17/25 leak only through the centred
block coordinates.)

One 240-task sample holds 36 semantic tasks in 6 (size, symbol)
prompt spaces of 6 tasks each = 90 same-space pairs. Per pair,
same kind with probability 1/9, then same content: glyph 1/48,
word 1/66 or 1/50, arithmetic ~1/20000. Expected exact-duplicate
pairs per sample ≈ **0.377** (script: sum of squared draw
probabilities, leak-redraw ignored as second order). Observing
exactly 1 pair in the fresh sample and 0 in the original is
ordinary birthday behaviour in the glyph/word branches, not a
seed-ignoring selection bug — but it fires the prespecified
>0 kill rule, and the centred-placement design made every
same-content draw a guaranteed exact duplicate.

## Fix (semantic.rs only)

`placement_origin` in `semantic.rs`: seed 0 keeps the canonical
centred task (default-option callers and golden ideals unchanged);
a nonzero seed deterministically selects one of every origin that
keeps the composition block inside the grid, hashed (SplitMix64
finalizer) from seed+kind+answer+symbol+dot+colour+width+height+
scale. `build_semantic_task` renders at that origin; the prompt
already states the block coordinates literally, so prompt, ideal
and private uniqueness rules stay in correspondence, and the seed
never appears in the prompt. `candidate_ideal` anchors candidates
at the task's own block origin (clamped to fit), so
`candidate_ideal(answer)` still reproduces the ideal exactly and
decode distance 0 still means the ideal drawing.

Arithmetic guard: origins whose block coordinates would state the
answer as a standalone number are excluded, so placement never
turns a previously accepted arithmetic task into a leak rejection.
Origins avoiding a centred-placement leak are allowed, so the
336/323/319 centred-coordinate-leak questions per size above
become issuable under nonzero seeds — a deliberate, disclosed
distribution change.

Preserved: unique ideal (private rules pin the placed ideal;
`prove_unique` certification unchanged, battery samples still
240/240 `unique=true` and the prompt-correspondence gate inside
battery generation passed), determinism per seed, scoring
semantics for a given task (verdict/content/form against the
task's own ideal; ideal answer still correct-perfect, decode
distance 0), TASK/SEED never in the prompt.

## After: space and measurement

Distinct semantic prompts per (size, symbol), same enumeration
(each content × its fitting origins; arithmetic × leak-safe
origins):

| size | arithmetic | glyph | word | total after | ×before |
|---|---|---|---|---|---|
| 13 | 704635 | 2408 | 2040 | 709083 | 35.9 |
| 17 | 1283198 | 5896 | 3360 | 1292454 | 64.9 |
| 25 | 3497830 | 3542 | 4680 | 3506052 | 176.2 |

Expected exact-duplicate pairs per 240-task sample ≈ **0.00651**
(same-content probability divided by placement count), ~58× below
the before value 0.377. The glyph branch at 17 went 48 → 5896
distinct prompts; 'ن' alone has 11×9 = 99 placements.

After binary: release build of the edited source, sha256
`7f92cfe5ada8493e135c2257bbf415735ca37fa9bc0e4905695935968a906ff5`,
same script and protocol:

- seed_start 900241: exact **0/28680** (was 1), distinct 240/240,
  semantic 36/36 distinct, near 1187/28680 = 4.1388% (was 1206 =
  4.2050%), unique 240/240, engine collisions 0. The former pair
  now sits at origins (1,7) for seed 900279 and (1,1) for 900435.
- seed_start 900001: exact **0/28680** (unchanged), near
  1156/28680 = 4.0307% (was 1186 = 4.1353%), semantic 36/36,
  unique 240/240.

Adversarial tests added in `semantic.rs` (all passing):
`seed_placement_breaks_k4iii_collision_pair` (the exact pair now
differs in prompt, ideal and bbox; certified unique; no leak; seed
strings absent from prompt; prompt states own bbox; ideal answer
correct-perfect with decode distance 0; determinism byte-for-byte;
seed 0 centred at (5,4,11,12)),
`seed_placement_expands_distinct_space` (99 consecutive seeds on
'ن' 17×17 give 64 distinct prompts/bboxes; asserted ≥ 50),
`seed_placement_never_states_arithmetic_answer` (answer 6 at
17×17: seed 0 leak-rejected, seeds 1..=50 all issued with no
block coordinate equal to 6 and empty leak check).
`cargo test -p engine-text`: **83 passed, 0 failed** (3 new).
`rustfmt --check` on the edited file: clean. Release build of
`engine-cli` (which compiles `engine-complexity` against the
changed module) succeeded.

## Limits and comparability

- Duplication is reduced ~58× in expectation, **not made
  impossible**: the space is finite, so two seeds can still draw
  the same content at the same origin (for 'ن' at 17×17, 1/99
  given the same content draw). Guaranteeing zero exact
  duplicates needs battery-level enforcement (`strict_distinct`,
  which the K4(iii) profile disables) or larger glyph/word content
  pools — both in `battery.rs`, outside this round's ownership,
  so neither was touched. K4(iii-a)'s >0 kill rule can therefore
  still fire on some future sample, with expected rate ~0.0065
  pairs per 240 instead of ~0.377.
- Near-duplication barely moved (4.2050% → 4.1388% on the fresh
  sample): placement changes only the stated coordinates, so
  template boilerplate still dominates the Jaccard metric. The
  semantic skeleton narrowness from K4(i)/(iii) is not addressed
  by this fix.
- Score comparability: the semantic task distribution changed —
  placement is now part of the task (reading exact block
  coordinates matters more than before), a few previously
  leak-rejected arithmetic questions are now issuable, and
  bundle semantic tasks in `engine-complexity` (nonzero seeds)
  also place off-centre. Semantic scores before/after are not
  the same ruler and not comparable seed-for-seed. Other families
  are untouched; seed-0/default semantic tasks are byte-identical.
- Enumeration limits: analytic replication of the battery draw
  and leak rule (ideal-row leak argued impossible: a non-empty
  ideal row contains ".." or a symbol run, neither in the prompt);
  expected-pair figures ignore leak-rejection redraw (~3% of
  arithmetic draws) and assume uniform placement hashing.
  Measurement limits: 2 samples × 240 tasks, one profile, sizes
  ≤ 25, permutation off — same scope as K4(iii).
- Nothing uploaded; existing release binary in `rust/target/`
  untouched (builds went to `/tmp` target dirs).
