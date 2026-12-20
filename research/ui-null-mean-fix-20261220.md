# UI display-layer audit — null means shown as 0% (2026-12-20, local, no upload)

Owned: `crates/engine-cli/src/ui.html` + `ui.rs` only. Display only;
no scoring/prompt/seed change. Clean-run numbers/wording unchanged
(mean 0 → `0.0%`, 0.1234 → `12.3%`, verified in node).

## Reproduced before fixing (exact values, current expressions in node)

- Empty run mean: backend `mean_content_error: null` → page `0.0%`
  (perfect score for no data). Same for a provider-only family
  (strict 0, total 0, provider_errors 2) → `0.0%`, and its
  provider_errors count was not shown in the per-family line at all.
- Transcript row with verdict null / content_error null and no
  provider_error → "غير صحيحة، خطأ محتوى 0.0%" (fabricated failure
  with perfect content).
- Same unguarded pattern: manual `fraction` null → `0.0٪`, trace
  `redundancy` / `mean_step_similarity` /
  `premise_edge_agreement` null → `0٪`; similarity both-null threw
  TypeError; `tokens_per_correct_step` 0 and null both hidden;
  space `passed/total` with total 0 → `0/0`.
- Run-level `s.error` was never read by `poll()`: a failed run
  rendered as an empty 0/0 report with strength/weakness "لا شيء".
- `provider_errors` bucket also holds engine scoring/generation
  errors but was labelled only "خطأ مزود"; relational provider-error
  rows showed size `0×0`.
- Model list total hid rows without an id (backend `continue`):
  4-row body (2 with id, 1 pricing-only, 1 non-object) reported
  total 2 with no trace of the other 2.
- No comparability warning: final report never named scored vs
  total, so unequal denominators (provider errors removed from the
  denominator) were invisible in the report itself.

## Fixes (ui.html + ui.rs)

- Finite-only helpers `pct()`/`num()`: null/undefined/NaN/Infinity
  render "لا بيانات", never 0%. Applied to run mean, per-family
  mean, transcript content error, manual fraction, error-pattern
  similarity, trace redundancy/similarity/agreement/
  tokens-per-correct-step (0 now shown as data), space_log10.
- `poll()` shows `s.error` in a dedicated line; scored=0 reads
  "لا بيانات مقاسة بعد"; strength/weakness with no scored tasks
  read "لا بيانات — لا مهام مقاسة", not "لا شيء".
- Per-family lines name provider/engine not-measured counts;
  provider-only family reads "لا مهام مقاسة … لم تُقَس: N".
- Final report gains a comparability warning whenever
  provider_errors > 0 or completed < total: scored of total named,
  not-measured excluded from denominator, unequal denominators not
  directly comparable.
- Not-measured bucket labelled "خطأ مزود/محرك" when nonzero
  (clean "أخطاء مزود: 0" unchanged); transcript distinguishes
  engine vs provider error and verdict-null ("لا حكم — بيانات
  ناقصة"); size 0×0 omitted.
- `models_json` counts id-less rows as `counts.skipped`; page
  names them when > 0.
- Tests: 2 new in ui.rs pinning the finite guard, absence of the
  old unguarded expressions, comparability/error strings,
  clean-run wording, and skipped counting.

## Verification

- `node --check` on extracted page script: OK. Helper values:
  null/undefined/NaN/Infinity → لا بيانات; 0 → 0.0%; 0.1234 → 12.3%.
- `cargo test -p engine-cli`: 52 lib + 5 bin passed, 0 failed
  (was 50 + 5; +2 new).

## Comparability note / limits

- Display before/after differs only where data was missing,
  provider/engine errors occurred, or denominators were unequal;
  clean complete runs render identical numbers and wording.
- Cross-run comparability still limited: each UI run draws a fresh
  random seed_start and user-chosen preset/count, and the report
  does not print them; the new warning covers unequal denominators
  within a run, not different task sets across runs.
- Strength/weakness ranges still threshold at ≥50% strict without
  per-range counts (per-family counts are printed directly below).
- Backend values that are NaN formatted into JSON (outside owned
  files) would fail JSON parsing before display; the guards cover
  null/non-finite values that reach the page.
