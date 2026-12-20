# K4(ii) empirical test: small specialist + transfer gap — 2026-12-20

Local only. No upload, no model/provider calls. Ownership respected:
no code was edited (`diversity.rs` unchanged, sha256
`b83965ce156d7eaa0fa303dfa190e171d2f286920e4eaeac5f0da7c7bc37aacc`);
only `runs/k4ii_specialist_transfer_20261220.py` (sha256
`0880a24d46d2643374c7a55ea5382f07f3acd1b323c048d985a695ce8166546b`)
and this report were created. `DIVERSITY.md` was not touched.

## الخلاصة بالعربي

- **الحكم: البند نجا في الاختبار ده بالذات، بدليل ضعيف.**
  المتخصص الصغير ما وصلش للسقف أصلًا: صفر مهمة صحيحة تمامًا
  من 700 مهمة داخل التوزيع، وصفر من 720 مهمة من عائلات محجوبة،
  في كل الميزانيات الأربع (160 و400 و800 و1280 مهمة تدريب).
  فجوة النقل بالمعيار الصارم صفر نقطة مئوية، لأن الطرفين صفر.
  شرط القتل كان الاتنين مع بعض: 90% على الأقل داخل التوزيع
  وفجوة 20 نقطة على الأقل. ولا شرط منهم حصل.
- **بس ده مش إثبات تنوع:** المتخصص ما حلش ولا مهمة تدريب واحدة
  حلًا تامًا حتى عند 1280 (صفر من 1280 في كل طية)، رغم إن دقة
  الخلايا اتحسنت مع البيانات: داخل التوزيع من 48.48% عند 160
  إلى 64.28% عند 1280، والمحجوب من 33.17% إلى 44.67%.
  فجوة الخلايا الوصفية عند 800 كانت 20.63 نقطة وعند 1280
  كانت 19.60 نقطة، لكن المعيار المحدد مسبقًا كان الحل التام،
  ومش هنحرّكه بعد النتيجة. متخصص أقوى أو ميزانية أكبر لسه
  ممكن يقتل البند؛ اللي اتقفل هو النسخة دي بس.
- **أثر strict_distinct:** الضمان جوه البطارية الواحدة بس.
  كل البرك الـ18 طلعت متميزة تمامًا من جوه (صفر تصادم)، ومع
  كده لقينا 20 مهمة اختبار داخل التوزيع من 720 مكررة حرفيًا
  من بركة التدريب عبر بطاريات مختلفة (10 في طية و10 في طية،
  كلها tiling)، فشيلناها قبل التسجيل وبقى المقام 700.
  يعني strict_distinct ما بيمنعش تسرب التكرار بين التدريب
  والاختبار، وما بيكبّرش فضاء المهام، وما بيمنعش تعلّم القالب.
  نطاق K4(ii) ما اتغيرش بيه؛ هو بس منع التكرار جوه كل بركة.
- **ملاحظة جانبية عن ضيق الفضاء:** tiling عند 13/single/+
  استنفدت strict-distinct عند الخانة 112 من 320 مطلوبة.
  وفي التوزيع الأوسع، بركة تدريب tiling تخطت 503 بذرة عشان
  تجمع 320 مهمة متميزة، وبركة اختبارها المحجوب تخطت 68.
  ده دليل فضاء محدود في tiling، مش حكم K4(ii) نفسه.
- اختبارات: `cargo test -p engine-complexity diversity` —
  17 ناجح وصفر فاشل. ما فيش عيب مثبت في diversity.rs،
  فما اتعدلش.

## Criterion and prespecification

Source: `syndrome-witness-prior-art-20261219.md` §6 K4(ii):
"small specialist model trained on generated tasks: sample
complexity to reach e.g. 90% and transfer gap to matched
nonlinear/held-out-family tasks"; kill if "specialist reaches
ceiling with modest samples and transfer gap is large
(e.g. ≥20 pp)". Thresholds there are illustrative defaults to
preregister. Ambiguities were resolved in the script header
before any specialist result, and not moved afterwards:

- Ceiling = strict exact-task accuracy ≥90% (whole ideal grid,
  colour+symbol per cell). Cell accuracy is secondary only.
- Modest = ≤1280 total training tasks. Budgets 160/400/800/1280.
- Transfer gap = in-distribution strict minus held-out-family
  strict of the same specialist, percentage points. Kill requires
  BOTH ≥90% and ≥20 pp at the same budget.
- Matched = same profile (sizes 13/17/25, contents single+multi,
  symbols +/#), same test count per fold; difficulty and exact
  content mix are not matched (see amendments), stated as a limit.

Amendments, all before any specialist score was seen, criterion /
budgets / folds / seeds / verdict unchanged (full text in script
header): (1) size-13/symbol-+ only pools failed generation —
tiling strict-distinct exhaustion at slot 112 of 320
(seed_start 2100000, 4096 candidate seeds from 2100112 all
duplicate/ungenerated/uncertified) — so pools widened to sizes
13/17/25 × symbols +/#, epochs 40→30. (2) Content single for all
families is impossible by the engine's honourable-combination
rule (`battery.rs::is_honourable`: irregular+multi and
symmetry_tiling/symmetry_irregular+single excluded), so contents
[single, multi] were declared for every family; irregular pools
are single-only, symmetry_* pools multi-only, the other three
mix both. Combo counts per pool are in the script output.
A 48-task-per-family format inspection confirmed the 9 cell
classes; no specialist was trained before the amendments.
One bugfix after the first full run: the label-shuffle control
permuted grids across grid sizes and crashed after all 12 main
fold/budget results printed; the control now permutes within
size, and the full rerun reproduced the 12 main lines
byte-identically before completing (rc=0).

## Design

6 block-format families (semantic/compositional excluded before
running: different grid width/answer format). 3 folds, pairs held
out together, every family held out once: fold0 {symmetry,
tiling}, fold1 {pyramid, irregular}, fold2 {symmetry_tiling,
symmetry_irregular}; train on the other 4. Pools per family from
a fresh current-source release build (binary sha256
`987e892e789e704d4c638b21910541e9ce5c8b62fdeb199662aa1fd3c0c55fe0`,
built into `~/.cache/mizan-k4ii/target`, existing release binary
untouched), `strict_distinct=true`, seed_encoding slot:
train 320 (seed_start 2000000+family_index·100000),
in-distribution test 60 (3000000+…), held-out test 120
(4000000+…). Per fold: in-distribution test 240 raw, held-out
240 raw. Cross-split dedupe before training/scoring, identical
for all budgets: test prompts appearing in the fold's full train
pool or duplicating an earlier test prompt were removed.
Specialist (fixed, no test tuning): hashed token unigram+bigram
embedding-bag (vocab 4096, dim 48, mean pool) + 9 coordinate/size
features, shared per-cell MLP 57→64 ReLU→9 classes, ~200k
parameters, Adam lr 0.005, batch 32 tasks, 30 epochs at every
budget, weight decay 1e-5, seeds 7000+fold·100+budget_index.

## Results (exact counts)

Pooled across 3 folds, strict exact-task accuracy:

| budget | in-distribution strict | held-out strict | strict gap |
|---|---|---|---|
| 160 | 0/700 | 0/720 | 0.0 pp |
| 400 | 0/700 | 0/720 | 0.0 pp |
| 800 | 0/700 | 0/720 | 0.0 pp |
| 1280 | 0/700 | 0/720 | 0.0 pp |

Sample complexity to 90% strict: not reached at any budget
≤1280. Kill conjunction: false at every budget.
**Verdict: survived-this-clause**, scoped exactly to this
specialist, these 6 families, this profile and this budget cap.

Secondary cell accuracy (never part of the verdict), pooled:
in-distribution 123795/255340 = 48.4824% (160),
146679/255340 = 57.4446% (400), 161732/255340 = 63.3399% (800),
164127/255340 = 64.2778% (1280); held-out 86209/259920 =
33.1675%, 107960/259920 = 41.5359%, 111019/259920 = 42.7128%,
116115/259920 = 44.6734%. Descriptive cell gap: 15.31, 15.91,
20.63, 19.60 pp. Per fold at 1280, in-distribution cell rates
66.1900% (57347/86640), 58.3651% (49231/84350), 68.2264%
(57549/84350); held-out 37.3049% (32321/86640), 50.5402%
(43788/86640), 46.1750% (40006/86640). Held-out per family at
1280 (strict 0/120 each): symmetry cell 32.5416%, tiling
42.0683%, pyramid 33.2779%, irregular 67.8024%,
symmetry_tiling 31.9691%, symmetry_irregular 60.3809%.

Why the survival is weak evidence: train strict was 0/160,
0/400, 0/800, 0/1280 in every fold (train cell at 1280: 68.0059%,
61.4493%, 70.8786%). The specialist learns cell-level structure
(it beats the all-empty and per-cell-majority baselines, strict
0 for both baselines everywhere; label-shuffle control fold0/1280:
strict 0/240, cell 42673/86640 = 49.2532% vs real 66.1900%), but
it is far from exact-solution competence, so "did not reach
ceiling" may say more about this embedding-bag MLP and the
1280 cap than about task stereotypy. A stronger specialist
(sequence model, larger budget, more epochs) is a different,
still-open K4(ii) test; this run does not close it generally
and is not diversity proof. K4(i) and K4(iii-a) kills stand
unchanged.

## strict_distinct scope, with evidence

All 18 pools: distinct_prompts = distinct_ideals = pool count,
prompt_collisions = collisions = 0, guarantee string "strict:
prompts, non-empty prompt_symbols, ideals and actual seeds are
pairwise distinct". That guarantee is within one emitted battery
only, and the run proves the boundary matters: fold1
in-distribution test lost 10/240 and fold2 lost 10/240 to exact
prompt overlap with the train pool (all 20 in tiling: its
in-distribution count fell 60→50 in both folds), despite every
pool being internally strict-distinct. Held-out overlap was
0/720; within-test duplicates 0; train-pool cross-family
duplicate prompts 0/1280 per fold, label conflicts 0. So
strict_distinct does not change K4(ii)'s scope: it neither
prevents cross-battery train/test duplication (handled here by
explicit dedupe), nor enlarges the task space, nor blocks
template learning. Finite-space pressure remained visible under
strict mode: tiling train pool skipped 503 seeds (823 consumed
for 320 issued), tiling held pool skipped 68 (188 for 120),
pyramid train skipped 40 (360 for 320); all other pools skipped
0. The earlier single-combination exhaustion (tiling 13/single/+,
slot 112 of 320, 4096-seed window) is ancillary finite-space
evidence, not a proof that the total distinct space equals 112.

## Controls and verification

Planted-overlap detector check: 1/1 detected in each fold.
Label-shuffle control above. Full rerun after the control
bugfix reproduced all 12 main fold/budget lines byte-identically.
`cargo test -p engine-complexity diversity` (separate target
dir): 17 passed, 0 failed, 0 ignored (193 filtered out in the
lib target; two integration targets matched 0 tests under this
filter). No defect in `diversity.rs` was proven by this test —
specialist underfitting is not a code defect — so no code edit
was made and no regression tests were added.

## Limits

One specialist architecture, one seed per fold/budget, 30 epochs
fixed (smaller budgets get fewer steps), ≤1280 training tasks,
6 of 8 battery families, sizes ≤25, contents single+multi with
family-dependent honourable mixes, difficulty unmatched between
in-distribution and held-out sets. Strict 0/700 vs 0/720 is a
floor effect: the strict transfer gap is uninformative at this
competence level, and the descriptive cell gap (~20 pp) must not
be retrofitted into the verdict. Nothing here changes the
headline ruler, the K4(i)/K4(iii-a) kills, or any diversity
claim wording beyond: this prespecified specialist did not reach
90% strict with ≤1280 samples, so K4(ii) as operationalised here
survived, weakly.
