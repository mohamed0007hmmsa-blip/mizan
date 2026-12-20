# K4(i) surface-feature family classifier — local run, 2026-12-20

Local only. No upload, no model/provider calls. Kill criteria:
`syndrome-witness-prior-art-20261219.md` §6, K4(i). Threshold, sample,
features, classifier and CV protocol were prespecified in the header of
`runs/k4i_surface_classifier_20261220.py` before its first execution.
Full numbers: `runs/k4i-surface-classifier-20261220.json` (sorted keys;
two consecutive runs byte-identical,
sha256 `d709e8182f6367af1dd9fe30a55970f45306aecfa96b57af334282548ffcdba4`).

## الخلاصة بالعربي

- **K4(i) اتقتلت (killed) بحدّها المحدد مسبقًا**: متوسط AUC لكل عائلة
  ضد الباقي = 0.999907، والحد كان 0.90. كل العائلات الثمانية فوق
  0.9995، فحتى القراءة البديلة «أي عائلة واحدة ≥ 0.90» بتقتل برضه.
- المصنّف شاف سطح النص بس (أطوال، نسب حروف وأرقام وعربي ولاتيني
  وعلامات، عدد الرموز المختلفة — 44 خاصية، من غير كلمات بعينها ولا
  حل ولا بذرة ولا حجم ولا محتوى)، وبرضه عرف العائلة في 239 من 240
  مهمة (99.5833%)، مقابل صدفة منتظمة 12.5% وأكبر عائلة 37/240 =
  15.4167%. الخطأ الوحيد: مهمة symmetry_tiling اتصنفت tiling.
- **التفسير الصادق**: ده متوقع جزئيًا لأن العائلات مصممة بصيغ نص
  مختلفة أصلًا، فالنتيجة بتثبت إن صيغة النص بتفضح العائلة تقريبًا
  دائمًا، مش إن المهام جوّه العائلة الواحدة مكررة أو إن حلولها
  واستدلالها بيتكرروا. الحكم «اتقتلت» منطبق على ادعاء التنوع بصيغته
  المكتوبة في وثيقة الشروط، ولا يتجاوزها.
- **جوّه العائلة الواحدة (هيكل النص بعد إخفاء الأرقام والرموز)**:
  5 عائلات من 8 كل مهامها هياكل مختلفة تمامًا (نسبة 1.0)، وpyramid
  عندها 34 هيكلًا مختلفًا من 37 (91.89%)، وsemantic هي الأضعف:
  26 هيكلًا من 36 (72.22%) وأكبر مجموعة هيكل واحد فيها 9 مهام من 36.
  ده مقياس صارم (تطابق هيكل تام)، فالتشابه القريب من غير تطابق مش
  بيظهر فيه.
- ملحوظة إفصاح: ترويسة السكربت افترضت وجود نصوص مكررة تمامًا في
  semantic من تشغيل K4(iii) الأقدم، لكن البنري الحالي أنتج 240 نصًا
  مختلفًا من 240 وصفر تصادم، ففحص إزالة التكرار طلع مطابقًا للنتيجة
  الأساسية حرفيًا (240 مهمة، نفس الأرقام) — يعني الفحص ده بلا أثر
  فعلي في التشغيل ده، ومش دليل إضافي. الترويسة لم تُعدَّل بعد
  التشغيل حفاظًا على التسجيل المسبق.
- **K4(ii) تدريب متخصص صغير وقياس فجوة النقل: لم يُختبر** (يحتاج
  تدريب نموذج). لا تغيير في أي ادعاء رئيسي بما يتجاوز هذا الدليل.

## Method

Generation: existing release binary `rust/target/release/symbol-engine`
(sha256 `a2690f1a80d77a13be3ffdbf0dc7f60414ded26eb5e2324190c90d57547f3210`),
`battery --profile <profile> --allow-collisions`, same profile as the
K4(iii) run: 8 families (symmetry, tiling, pyramid, irregular,
symmetry_tiling, symmetry_irregular, semantic, compositional) × sizes
[13,17,25] × contents [single,multi] × symbols [+,#], permutation off,
seed_start 900001, count 240, strict_distinct=false. Grid 78 honoured
combinations, 18 excluded; seeds consumed 240, skipped 0; engine reported
240 distinct tasks, 0 collisions.

n per family: compositional 36, irregular 19, pyramid 37, semantic 36,
symmetry 37, symmetry_irregular 19, symmetry_tiling 19, tiling 37
(total 240).

Features: 44 surface statistics of the prompt string only (full list in
the JSON `method.feature_names`): log lengths (chars/bytes/lines/words),
line-length mean/max/std, blank-line and no-space-line statistics,
character-class fractions (space, newline, digit, Latin lower/upper,
Arabic block U+0600–U+06FF, other alphabetic, ASCII punctuation, other),
14 individual punctuation fractions, distinct char/non-alphanumeric/letter
counts, character entropy, longest same-char run fraction, numeric-token
count and log max numeric value, uppercase-word fraction, lines starting
with a digit fraction. No word identity, no n-grams, and no ideal, seed,
task id, size, content, symbol or certificate field.

Classifier: sklearn is not installed in this environment (checked:
ModuleNotFoundError); numpy 1.26.4 is. Multinomial softmax logistic
regression implemented in the script: train-fold standardisation, zero
init, full-batch Adam (lr 0.05, 2000 iterations), L2 λ=1.0 on weights
only, deterministic. Stratified 5-fold CV, seed 20261220, within-family
shuffle dealt round-robin (test fold sizes 52/50/47/47/44; every task
tested exactly once; pooled out-of-fold metrics).

Prespecified kill rule: macro one-vs-rest AUC ≥ 0.90. The source
document's "family AUC" does not specify macro vs any-single-family, so
per-family AUCs and the any-family reading are reported too; accuracy
against chance/majority is reported but is not a kill clause.

## Results

- Accuracy **239/240 = 0.995833**; balanced accuracy (mean recall)
  0.993421. Baselines: uniform chance 1/8 = 0.125, proportional chance
  Σp² = 0.135104, majority class 37/240 = 0.154167.
- **Macro one-vs-rest AUC = 0.999907 ≥ 0.90 → killed.** Min family AUC
  0.999524, max 1.0; all 8/8 families ≥ 0.90, so the alternative
  any-single-family reading also kills.
- Per family (recall = correct/n; AUC denominator = n_pos × n_neg):
  - compositional: 36/36, AUC 1.0 (36×204)
  - irregular: 19/19, AUC 1.0 (19×221)
  - pyramid: 37/37, AUC 1.0 (37×203)
  - semantic: 36/36, AUC 1.0 (36×204)
  - symmetry: 37/37, AUC 1.0 (37×203)
  - symmetry_irregular: 19/19, AUC 1.0 (19×221)
  - symmetry_tiling: 18/19 = 0.947368, AUC 0.999524 (19×221),
    precision 18/18 = 1.0
  - tiling: 37/37, AUC 0.999734 (37×203), precision 37/38 = 0.973684
- Confusion matrix: diagonal everywhere except exactly 1 task,
  true symmetry_tiling predicted tiling (full 8×8 matrix in JSON).
- Deduplication sensitivity (descriptive): 240/240 distinct prompts,
  0 removed, so it reproduces the primary numbers exactly
  (239/240, macro AUC 0.999907). It provides no independent evidence in
  this run; see the disclosure in the Arabic summary.

## Within-family skeletons (descriptive, no kill threshold)

Skeleton A masks digits (`#`); skeleton B masks digits (`#`) and every
non-alphanumeric, non-space, non-newline character (`@`), retaining
letters and layout. Distinct-skeleton ratios:

- Overall: A 235/240 = 0.979167 (5 duplicate pairs, largest group 2);
  B 227/240 = 0.945833 (42 duplicate pairs, 18/240 tasks in duplicated
  groups, largest group 9).
- Per family, skeleton B distinct/n: compositional 36/36 = 1.0,
  irregular 19/19 = 1.0, symmetry 37/37 = 1.0,
  symmetry_irregular 19/19 = 1.0, symmetry_tiling 19/19 = 1.0,
  tiling 37/37 = 1.0, pyramid 34/37 = 0.918919 (3 duplicate pairs,
  6/37 tasks in duplicated groups, largest group 2),
  semantic 26/36 = 0.722222 (39 duplicate pairs, 12/36 tasks in
  duplicated groups, largest group 9).
- Per family, skeleton A distinct/n: 1.0 for compositional, irregular,
  symmetry, symmetry_irregular, symmetry_tiling, tiling;
  pyramid 36/37 = 0.972973; semantic 32/36 = 0.888889.

Reading: at exact-skeleton granularity, within-family template repetition
is absent in 5/8 families in this sample, small in pyramid, and material
in semantic (a quarter of its tasks share one digit+symbol-masked
template). Exact-skeleton matching is strict: near-duplicate templates
that differ in one word do not register here (that is K4(iii)'s Jaccard
territory), and distinct skeletons do not prove distinct required
reasoning.

## Limits

- One profile, one seed_start (900001), sizes ≤ 25, permutation off, and
  only the 8 battery families — relational, noise/language, READ and
  other tracks are not in this sample. Rates are for this stratified
  sample, not a proof over all seeds/sizes/families.
- AUC is saturated (≥ 0.9995 everywhere): the test can kill the clause
  but cannot rank families or measure how much surface leakage exceeds
  the threshold. A weaker feature set or harder family set would be
  needed for gradation; neither was prespecified here.
- Family classifiability is partly by design (deliberately different
  prompt formats). The verdict kills the diversity claim as worded in
  the source document; it does not show within-family stereotypy, and
  the skeleton analysis above is the (descriptive) within-family
  evidence. Whether format separability should count against diversity
  at all is a claim-wording decision for the parent, not settled here.
- One classifier family (linear softmax on 44 hand-chosen surface
  features). A stronger classifier could only raise AUC; the kill
  direction is therefore not an artifact of classifier weakness, but
  survival under a different feature set is untested.
- K4(ii) specialist training/transfer remains untested. No headline
  claim is changed beyond: surface features identify the battery family
  essentially perfectly in this sample, while exact within-family
  template repetition is concentrated in semantic (and slightly pyramid).
