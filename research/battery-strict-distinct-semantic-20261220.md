# Battery strict_distinct: prompt/ideal enforced separately — 2026-12-20

Local only. No upload, no model/provider calls. Ownership respected:
only `rust/crates/engine-cli/src/battery.rs` was edited, plus this
report and `runs/battery_strict_distinct_semantic_20261220.py`.
Builds/tests ran in `~/.cache/mizan-battery-strict/target`
(`/tmp` was full from parallel workers); the existing
`rust/target` release binary was not touched.

## الخلاصة بالعربي

- **لقينا ثغرة حقيقية وأعدنا إنتاجها قبل الإصلاح:** الوضع الصارم
  كان بيرفض تكرار الحل لوحده، وتكرار النص والحل مع بعض، لكنه
  كان بيقبل نفس النص بالحرف مع حل مختلف. مثال مثبت: سؤالين
  مخصصين نفس السؤال وإجابتين 12 و13 طلّعوا نفس النص تمامًا
  وحلين مختلفين، والبطارية الصارمة قبلتهم الاتنين:
  distinct_tasks=2 وcollisions=0، يعني النموذج يشوف نفس السؤال
  مرتين ولكل مرة إجابة صح مختلفة، والمخرجات ما بتقولش.
- **الإصلاح في battery.rs بس:** النص، ونص الرموز غير الفارغ،
  والحل، والبذرة الفعلية، كل واحد بيتفحص لوحده في الوضع
  الصارم. نفس النص بحل مختلف مرفوض، ونفس الحل بنص مختلف
  مرفوض، والتكرار التام مرفوض. وبوابة الإصدار الأخيرة بقت
  فحصًا حقيقيًا بيرجع خطأ، مش debug_assert بيختفي في النسخة
  النهائية.
- **semantic مثبتة تحت ضغط فعلي:** تركيبة واحدة بس
  (13/single/+) و200 مهمة من بذرة 1: من غير فرض، 197 من 200
  نصوص مختلفة و197 من 200 حلول مختلفة (3 تصادمات). بالوضع
  الصارم: 200 من 200 نصوص و200 من 200 حلول، و142 بذرة اترفضت
  واتقدمت. مسار grid_index لsemantic: 8 من 8 تركيبات ونصوص
  وحلول مختلفة، و9 فوق الشبكة خطأ صريح.
- **إطفاء الضمان بقى صريح في المخرجات:** قبل كده كان بس
  strict_distinct=false وعدّ تصادمات الحلول، وتكرار النص كان
  غير مرئي. دلوقتي المخرجات فيها distinct_prompts و
  prompt_collisions وdistinct_prompt_symbols و
  prompt_symbol_collisions وحقل distinctness_guarantee بيقول
  بالكلام الضمان موجود ولا لأ. الإطفاء بيحصل بس بـ
  strict_distinct=false في الملف أو --allow-collisions؛
  الافتراضي وكل الإعدادات الجاهزة صارمة.
- **قابلية المقارنة:** البطاريات اللي ما كانش فيها نفس نص بحل
  مختلف ما اتغيرتش (مثال semantic فوق: نفس 142 بذرة مرفوضة
  قبل وبعد). اللي اتغير بس بطاريات كانت هتطلع نفس السؤال
  بإجابتين مختلفتين: دلوقتي بتتقدم بذرة أو بتفشل بصوت عالي.
  حقول المخرجات الجديدة إضافية وschema_version فضلت 2.
- اختبارات: قبل الإصلاح 23 ناجح و1 فاشل من 24 (الفاشل هو
  الثغرة). بعد الإصلاح `cargo test -p engine-cli battery`:
  24 ناجح وصفر فاشل، وسكربت التحقق على النسخة المبنية 7 من 7.

## Audit: what was already correct, what was not

Enforcement lives in `generate_battery` (all families, semantic
included; there is no semantic-specific bypass). Before the fix,
strict mode rejected a candidate when any of these duplicated an
accepted entry: actual seed, combined prompt+symbol-prompt+ideal
key, ideal rows alone, and (grid_index only) combination index.
So exact duplicates and same-ideal/different-prompt were already
refused, and the semantic tiny-pool and grid_index behaviour
below already held. The gap was the fourth combination:

- **Same prompt, different ideal: accepted.** The prompt was
  checked only inside the combined key, so a byte-identical
  prompt with a different ideal passed, and the output reported
  `distinct_tasks=2, collisions=0` — the duplication was
  invisible, because `collisions` counted ideals only and there
  was no distinct-prompt count. The same held for a duplicated
  non-empty symbol prompt with a different prompt/ideal.
- Final strict check was `debug_assert_eq!` only: compiled out
  in release, so a future regression would emit silently.

Reproduction before the fix (built binary, then a failing
in-file test): custom specs "What is six plus six?" with answers
12 and 13 (same filled-cell count 96, same grid/block, hence
byte-identical prompt, different ideals), count 2, strict
default. Emitted 2 entries, prompts equal, ideals different,
`strict_distinct=true`, `distinct_tasks=2`, `collisions=0`.
In-file: `cargo test -p engine-cli battery` = 23 passed,
1 failed (`strict_distinct_rejects_same_prompt_different_ideal`).

Semantic reachability note, stated exactly: no same-prompt/
different-ideal pair was found through the semantic generator
itself (its prompt states content, coordinates, symbol and
filled count, so the prompt determines the ideal); the pair is
reachable today through custom specs, which share the same
battery enforcement, and the guarantee is a battery-level
contract for every family, present and future. The semantic
duplicate pressure that does exist — exact prompt+ideal
collisions in a concentrated pool — is forced and measured
below.

## Fix (battery.rs only)

- Strict acceptance now checks separately: actual seed, combined
  key, **prompt alone**, **non-empty symbol prompt alone**,
  ideal rows alone, and combination index under grid_index.
  The empty symbol prompt is absence (semantic/compositional/
  custom have none), never a collision.
- Duplicate accounting is recomputed from the emitted entries in
  both modes, separately for prompt, symbol prompt and ideal:
  new `Battery` fields `distinct_prompts`, `prompt_collisions`,
  `distinct_prompt_symbols`, `prompt_symbol_collisions`.
- The final strict emission gate is a real `Err`, not a
  `debug_assert`: any duplicate prompt/symbol-prompt/ideal/seed
  in a strict battery fails loudly instead of emitting.
- Output JSON gains those four counts plus
  `distinctness_guarantee`, in words:
  `"strict: prompts, non-empty prompt_symbols, ideals and actual
  seeds are pairwise distinct"` or `"none: strict_distinct=false,
  duplicate prompts and ideals are allowed and only counted in
  collisions/prompt_collisions"`. Additive fields;
  `schema_version` stays 2. Default profile semantics unchanged:
  strict remains the default, presets remain strict.

## Which settings disable the guarantee, and how loud is it

- Profile `"strict_distinct": false`, or CLI `--allow-collisions`
  (the K4(iii) profile used this). Nothing else disables it:
  seed_encoding, count, sizes, families and
  max_attempts_per_slot do not; exhaustion under strict is a
  loud error, and grid_index with count > grid_size is a loud
  pigeonhole error in both modes.
- Before: disablement showed only as `"strict_distinct": false`
  plus ideal-only `collisions`; a duplicated prompt was not
  counted anywhere. After: the guarantee field says `none: ...`
  and prompt/symbol-prompt duplicates are counted exactly.
- Read-only observation outside this round's ownership
  (`main.rs`, not edited): if both `--strict-distinct` and
  `--allow-collisions` are passed, `--allow-collisions` wins
  regardless of order. The output JSON now at least states the
  resulting guarantee in words.

## Verification (exact counts)

New in-file tests (4): same-prompt/different-ideal rejected
strict and counted+loud non-strict (1/2 distinct prompts,
1 prompt collision, 2/2 distinct ideals); same-ideal/
different-prompt rejected; semantic tiny pool; semantic
grid_index.

- Semantic tiny pool, one combination (13/single/+), count 200,
  seed_start 1: non-strict distinct prompts 197/200, distinct
  ideals 197/200, prompt_collisions 3, collisions 3 — duplicates
  genuinely forced. Strict: prompts 200/200, ideals 200/200,
  seeds 200/200, prompt_collisions 0, collisions 0,
  seeds_skipped 142, seeds_consumed 342 (identical skipped count
  before and after the fix: those duplicates were exact).
- Semantic grid_index, 8 combinations (sizes 13/17 × contents
  single/multi × symbols +/#), count 8, seed_start 7000:
  combinations 8/8, prompts 8/8, ideals 8/8, collisions 0.
  Count 9: loud pigeonhole error.
- `cargo test -p engine-cli battery`: **24 passed, 0 failed**
  (plus 1 matched extension-battery test passed). Before the
  fix the same filter was 23 passed, 1 failed — the gap test.
- `runs/battery_strict_distinct_semantic_20261220.py <binary>`
  against a fresh debug build: **7/7 checks passed, 0 failed**
  (the three custom duplicate shapes, semantic tiny pool both
  modes, semantic grid_index both counts).
- `rustfmt --check` on the edited file: clean.

## Limits and comparability

- Exact byte equality only: near-duplicate prompts/ideals
  (template boilerplate, placement variants) are not rejected;
  that is the K4 near-duplication question, untouched here.
- The guarantee is within one emitted battery. Two separately
  generated batteries can still share tasks; nothing here
  dedupes across runs.
- Strict batteries that would previously have emitted a
  same-prompt/different-ideal (or same symbol prompt) pair now
  advance the seed or fail with exhaustion, so those specific
  batteries change or stop; every other strict battery is
  byte-identical in task selection (evidenced by the unchanged
  142 skipped seeds above), and non-strict task selection is
  unchanged — only its reporting got louder. Scores from a
  battery containing an identical prompt with two ideals were
  never a fair ruler; after the fix such a battery cannot be
  emitted in strict mode at all.
- Finite-space exhaustion remains: a pool smaller than count
  fails loudly after max_attempts_per_slot instead of emitting
  a duplicate. That is the intended boundary, not a guarantee
  that any declared profile can be filled.
- Nothing uploaded; no model/provider calls; existing release
  binary untouched.
