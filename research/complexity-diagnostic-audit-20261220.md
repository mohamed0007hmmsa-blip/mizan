# Complexity diagnostic-module adversarial audit (2026-12-20)

Scope: `diagnostic.rs`, `diversity.rs`, `held_out.rs`, `levels.rs`,
`shortcut_gate.rs` in `engine-complexity` only. No upload, no
model/provider calls. Tightening only; valid-input outputs pinned
byte-identical by `diagnostic::tests::valid_input_fingerprint_unchanged`
(profile JSON, level JSON, repeated-exam JSON, space-bounds summary;
captured before the fixes).

## Reproduction (before fixes)

13 new adversarial tests were written first; 12 failed on the old
code (the 13th is the valid-input fingerprint pin, which passed),
plus the forged-privilege case was confirmed separately after
setting a description: `passes_privilege_gate` returned true for a
hand-forged task. Baseline crate: 147 lib + 7 + 4 integration =
158 passed. After fixes: 160 lib + 7 + 4 = 171 passed, 0 failed
(`cargo test -p engine-complexity`, TMPDIR under workspace).

## Findings and fixes

### diagnostic.rs
- Non-finite / out-of-[0,1] content/form error rates poisoned the
  means and emitted `NaN`/`inf` into JSON. Now excluded from means.
- Hand-built observations above `MAX_LEVEL` (up to `usize::MAX`)
  classified as strength and overflow-panicked in targeting
  (`p + 2`). Now excluded (parser already rejected them);
  targeting arithmetic is saturating.
- Contradictory bracket (fail at/below a passed level) still
  classified strength (4/5) or weakness (1/3). Now `Uncertain`.

### diversity.rs
- `passes_privilege_gate` trusted stored claims: forged
  `unique=true`, `method="propagation"`, `position_rule_fraction=-1`
  passed when the ideal merely satisfied its (non-unique) rules.
  Now the fraction is recomputed from deduplicated rules, the
  stored field must be finite in [0, 0.5), and the certificate is
  re-proven via `verify_task_certificate`.
- `proven_unique_rate` counted a bare unique flag; now requires a
  recognised certificate method (`is_confirmed_fields`), and the
  doc says flag+method, re-proof is the gate's job.
- Coverage / normalised entropy could exceed 1 with bogus
  categories beyond the universe (12 bogus kinds -> 12/11); clamped.
- Entropy/HHI overflow-panicked on huge counts; f64 totals now.
- Mean position fraction could be NaN; non-finite counts as 1.0
  (worst end). Filled fraction clamped, saturating dims.
- `GenerationStats` yield/rejection could exceed 1 and accounting
  could wrap; rates clamped, accounting compared in u128,
  `rejected()` saturating.
- Duplicate families/contents/sizes/size-pairs in batch options
  silently re-weighted strata; deduplicated preserving order.
- `strata_count` / `thinking_cost_separation` multiplication
  overflow; saturating.
- `HeldOutComboReport::disjoint()` kept as a pure overlap check
  (a hash partition legitimately reserves nothing at some moduli;
  the existing adversarial contract test requires this). Empty-side
  counts remain exposed in the report fields; callers needing
  evidence must check them. This is a documented limit, not a pass.

### held_out.rs
- `families_schema_disjoint` was vacuously true on empty families;
  now false (no evidence, no pass). `schemas_disjoint` required
  nothing non-empty: empty alphabets were "disjoint with
  everything"; every component must now be non-empty both sides.
- `x_holds` could be true with overlapping schemas; now requires
  schema disjointness. Non-finite spec/gain is an error.
- Duplicate task content inside a family was double-counted in
  measurement and accepted during build; now refused/skipped.
  Corrupt candidates (empty shape/alphabets, rules failing the
  checked constructor) are skipped in build and refused in measure.
- `repeated_exam_stats`: NaN/inf totals returned Ok with NaN
  bounds; `delta=inf` reported `luck_bound = 0.0` exactly. Now
  non-finite totals/delta and overflowing variance are errors.

### levels.rs
- `level_from_bands` claimed level 999 / -5 from corrupt bands;
  bands outside 0..=5 are now skipped. NaN/inf verdicts already
  never solved (only exactly 1.0 counts) and are pinned by test.
- `difficulty_band(usize::MAX, usize::MAX)` overflow-panicked;
  saturating. Zero-sized tasks are filtered in `level_report`.

### shortcut_gate.rs
- A uniqueness-claiming task whose uniqueness was broken by a
  cheap baseline was flagged yet still `admitted=true`. Admission
  now also requires: structurally valid task, ideal satisfies
  every rule, and no uniqueness-breaking baseline. Rule-free and
  ideal-violating tasks are never admitted.
- Hand-built corrupt rules (missing params) panicked via
  `Rule::get`; all baseline/transform reads use `get_opt`.
  Out-of-bounds pins/exclusions/apex and ideal/task dimension
  mismatch are `Err`/not-admitted, not underflow panics. A corrupt
  exclusion rectangle spanning i64 extremes is clamped to the grid
  before iterating. Grids above `MAX_GATE_CELLS` (262144) are
  refused instead of allocating unbounded baseline grids.
- Empty variant audit reported `max_*_delta = -inf`; now 0.0 when
  nothing was applicable (negative maxima over applicable variants
  still reported as measured). Duplicate transforms in options are
  audited once. `new_cheap_solve_tasks` attribution is by task
  index, not task id, so duplicate ids cannot misattribute.

## Incidents / external findings (not fixed here, outside ownership)

- The propagation generator can emit a duplicated rule (measured:
  seed 1907042637, tiling 2x7 multi, position pin duplicated;
  1 of 68 issued in the 600-draw parameter fuzz). The privilege
  gate deduplicates rules before fraction/certificate checks so
  duplicates neither dilute nor break the re-proof, but the
  prompt-level duplication itself is a generator issue for the
  generation owner.
- During the run a sibling worker was editing `engine-core`
  (`program.rs` duplicate-rule validation landed mid-run); one
  full-crate run failed inside generation for that reason and
  passed on re-run. Final counts above are from the clean re-run.

## Limits / comparability

- Valid-input outputs are byte-identical on the pinned sample and
  all 158 pre-existing tests pass unchanged in behaviour, except
  one internal assertion updated to the tightened semantics
  (`families_schema_disjoint(&[], ..)` now false).
- Behaviour changes only on corrupt/contradictory/empty evidence:
  such inputs now classify uncertain, refuse, or report bounded
  values instead of passing. Scores measured before/after on
  valid tasks are comparable; any historical number that relied
  on a forged flag, duplicate evidence, or vacuous disjointness
  is not.
- Repeated identical observations/trials in diagnostic and levels
  remain legitimate repeated evidence (indistinguishable from
  copies); deduplication there would change valid semantics.
- `diversity_report` still does not re-prove uniqueness per task
  (cost); it reports flag+method share, and the privilege gate is
  the re-proof point.
