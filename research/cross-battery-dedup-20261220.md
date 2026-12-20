# Cross-battery dedup: opt-in seen-set file — 2026-12-20

Local only. No upload, no model/provider calls. Ownership respected:
only `rust/crates/engine-cli/src/battery.rs` was edited, plus this
report. Builds/tests ran in `~/.cache/mizan-cross-battery/target`;
the existing `rust/target` binary was not touched.

## الخلاصة بالعربي

- **الفجوة اتعاد إنتاجها بالأرقام قبل الإصلاح:** بطاريتين
  semantic منفصلتين، كل واحدة 6 مهام من بذرة 100، طلّعوا نفس
  النص ونفس الحل في 6 من 6 مهام، رغم إن كل بطارية لوحدها
  صارمة ومفيهاش تكرار داخلي. وبطارية تالتة من بذرة 102
  (مدى متداخل) شاركت الأولى في 4 من 6 مهام بنفس النص والحل.
  ومفيش أي تحذير في المخرجات. ده تسريب تدريب/اختبار صريح:
  النموذج ممكن يشوف نفس المهمة في بطاريتين مختلفتين والمحرك
  ساكت.
- **الإصلاح اختياري بمفتاح بروفايل جديد `seen_set_file`:**
  بصمات مهام البطاريات اللي فاتت بتتحمّل من الملف قبل
  التوليد، وأي مرشح يطابق بصمة سابقة بيترفض والبذرة بتتقدم،
  وبصمات البطارية الجديدة بتتلحق بالملف بعد ما كل البوابات
  تنجح. من غير المفتاح ده السلوك زي ما هو بالحرف في اختيار
  المهام، بس المخرجات بقت تقول صراحة إن مفيش منع تكرار عبر
  البطاريات، بدل الصمت.
- **البصمة على النص والحل، مش البذرة:** SHA-256 على النص
  ونص الرموز والحل مع بعض، وكل مكوّن لوحده كمان. يعني نفس
  النص بحل مختلف مرفوض، ونفس الحل بنص مختلف مرفوض، ونفس
  المهمة جاية من بذرة مختلفة مرفوضة، ومهمة مختلفة من نفس
  البذرة مش مرفوضة. البذرة مش داخلة في البصمة أصلًا.
- **أرقام التحقق:** نفس البروفايل مرتين بالملف: الأولى
  prior=0 وrejected=0 وappended=6، التانية prior=6
  وrejected=21 وappended=6، والتداخل بينهم صفر نصوص وصفر
  حلول من 6. تالت مرة: prior=12 وrejected=57 وappended=6
  والملف بقى 18 سطر، وتداخل صفر مع الاتنين اللي قبلها.
- **الملف التالف بيفشل بصوت عالي ومبيتصلّحش لوحده:**
  6 أشكال فساد اتجربت (نص عشوائي، إصدار غلط، بصمة ناقصة،
  حقل زيادة، حروف كبيرة، بايتات مش UTF-8) وكلها رفضت
  التوليد والملف فضل زي ما هو بايت ببايت. الملف الفارغ أو
  غير الموجود = صفر مهام سابقة، والمخرجات بتقول prior=0
  صراحة.
- اختبارات: 8 اختبارات جديدة، `cargo test -p engine-cli
  battery` بقى 32 ناجح وصفر فاشل (كان 24)، والحزمة كلها
  80 + 7 ناجح وصفر فاشل. والتحقق من الطرف للطرف عبر CLI
  الحالي بملف بروفايل اشتغل من غير لمس main.rs.

## Reproduction (before the fix)

In-file test `cross_battery_gap_reproduction_without_seen_set`,
run before any fix and kept after it (it pins the opt-out
behaviour): semantic, one combination (13/single/+), count 6.

- seed_start 100 twice: **6/6 identical prompt+ideal pairs**,
  each battery internally strict (`distinct_prompts=6`).
- seed_start 100 vs 102 (overlapping range): **4/6 shared**
  identical prompt+ideal pairs.
- No cross-battery field or warning existed in either output.

## Design choices (ambiguity + choice, recorded)

- **Opt-in, not default-on.** A default seen file would need a
  canonical path, would add filesystem side effects to every
  `generate_battery` call (UI included), and would change task
  selection for existing profiles, breaking comparability.
  Choice: `seen_set_file` profile key, default `None` =
  historical selection byte-identical; the output JSON now
  states `cross-battery: none (no seen_set_file; separately
  generated batteries may share identical prompt+ideal tasks)`
  so the absence is loud, not silent.
- **Profile key, not a CLI flag.** This round owned only
  `battery.rs`; `main.rs` was not edited. The profile key works
  through the existing `--profile` CLI today (verified below).
  A `--seen-set-file` flag remains for whoever owns `main.rs`.
- **Component-wise, not combined-only.** Mirroring strict
  within-battery distinctness: prompt, non-empty prompt_symbol,
  ideal and combined prompt+symbol+ideal fingerprints are each
  checked. Same prompt/different ideal and same
  ideal/different prompt are both cross-battery duplicates.
  Consequence, stated: the usable pool shrinks faster than
  combined-only dedup would.
- **SHA-256 (std-only, in-file), not the 64-bit FNV
  `task_hash`.** Cross-battery acceptance rests on the
  fingerprint alone (the prior full text is not stored), so it
  needs collision resistance. No new dependency (Cargo.toml is
  outside ownership). Domain-separated, length-prefixed fields
  so boundaries cannot be smuggled (prompt "ab"+ideal "c" ≠
  prompt "a"+ideal "bc"). Incident, disclosed: the first test
  run caught two mistyped round constants via the known-answer
  vectors ("abc", ""); fixed, vectors pass. That is exactly
  what the vectors are for.
- **Missing/empty file = empty prior set**, created on success,
  with `cross_battery_prior: 0` in the output. The alternative
  (error) makes first use awkward; the stated risk is a
  mistyped path silently starting a fresh set — visible in
  `prior=0` and in `cross_battery_seen_file`, but the operator
  must look.
- **Applies under `strict_distinct: false` too.** Opting into
  the seen file is an explicit leakage guard;
  `--allow-collisions` relaxes within-battery distinctness
  only. Tested.
- **Append only after every gate; append failure = no
  battery.** An unrecorded battery is never handed out. One
  `write_all` + `sync_all`; a torn write leaves a malformed
  last line that the next load rejects loudly (fail-closed).
- **Cross rejections do not consume `max_attempts_per_slot`**
  (a large prior set must not exhaust a slot before fresh
  seeds are reached), but total candidates per slot are bounded
  by `max_attempts_per_slot + prior + count`, so a pool wholly
  covered by prior batteries still fails loudly in finite
  time. Cross-rejected (combination, seed) pairs are cached
  across slots (generation is deterministic in those inputs for
  non-custom families), so rescanning a prior set does not
  regenerate and re-certify every candidate per slot.
- **Seen-file format v1**, one line per task:
  `v1 <combined> <prompt> <prompt_symbol|-> <ideal>`, lowercase
  hex SHA-256. Fingerprints only — no prompt or ideal text is
  stored. Blank lines ignored; duplicate lines collapse;
  anything else is corruption (loud, file untouched).

## Output changes (additive, schema_version stays 2)

New fields always present: `cross_battery_seen_file`
(path or null), `cross_battery_prior`, `cross_battery_rejected`,
`cross_battery_appended`. `distinctness_guarantee` gains a
cross-battery clause stating either the rejection rule with
exact prior/rejected/appended counts, or that cross-battery
dedup is absent. Without `seen_set_file`, task selection is
unchanged; only these additive fields and the guarantee suffix
are new.

## Verification (exact counts)

New in-file tests (8): gap reproduction (6/6 same-seed, 4/6
overlapping); fingerprint covers text+ideal not seed (SHA-256
known vectors, seed-invariance, both component shapes, field
boundary); seen set prevents repeats over 3 batteries
(prior 0→6→12, rejected 21 then 57, appended 6 each, 18 file
lines, zero prompt/ideal overlap); same-prompt/different-ideal
rejected across batteries (custom 12 vs 13, file untouched);
same-ideal/different-prompt rejected (custom, file untouched);
corrupted file fails loudly (6 variants, file byte-identical);
empty file = empty prior (prior 0, appended 3) plus profile
parsing (null ok, empty/non-string loud); seen set applies
with `strict_distinct: false`.

- `cargo test -p engine-cli battery`: **32 passed, 0 failed**
  (24 before + 8 new), plus 1 matched extension-battery test
  passed.
- `cargo test -p engine-cli` (whole crate): **80 + 7 passed,
  0 failed**, doc-tests 0.
- CLI end-to-end, existing binary built from this tree,
  profile with `seen_set_file`, same profile twice: first
  prior=0 rejected=0 appended=6; second prior=6 rejected=21
  appended=6; prompt overlap 0/6, ideal overlap 0/6; seen file
  12 lines. Appending a garbage line then re-running: exit 1,
  `seen_set_file ... is corrupted at line 13 ... refusing to
  generate`.
- `rustfmt --check` on the edited file: clean. No warnings.

## Limits (stated, not hidden)

- **Opt-in only.** Batteries generated without `seen_set_file`
  can still repeat each other; the output now says so, but
  nothing prevents it. There is **no import path yet** for
  seeding a seen file from an already-generated battery JSON,
  so a train battery made before adopting the file is not
  protected against until its fingerprints are recorded —
  that import is the obvious next step.
- **Core battery only.** Extension batteries (relational,
  mosaic, nested, … via the registry) and the UI preset path do
  not use the seen file; `generate_battery` in `battery.rs` is
  the covered surface.
- **Exact byte equality only.** Near-duplicate prompts/ideals
  across batteries are not caught (same boundary as strict
  mode; the K4 near-duplication question).
- **Single writer.** No file locking: two concurrent runs
  sharing one seen file can both pass against the same prior
  set and append duplicates. Sequential use is the contract.
- **The file is the state.** Losing, truncating or deleting it
  loses the protection; the engine cannot detect a deliberate
  reset (a missing file is a legitimate first use). Fingerprints
  cannot be audited back to tasks.
- **Hash-based acceptance across batteries** (within-battery
  still uses full text). SHA-256 collision is negligible, not
  a proof.
- **Cost:** candidate-loop iterations are O(count × prior) in
  the worst case when repeating a profile; generation/certification
  of cross-rejected candidates is cached, but strict-duplicate
  candidates are still regenerated. Rejected counts grow
  quadratically in the repeat-same-profile pattern (21, then
  57, for count 6) even though generation does not.
- The seen-file path appears in the output JSON (operator
  output); sharing that JSON discloses the local path.
- Nothing uploaded; no model/provider calls; existing release
  binary untouched.
