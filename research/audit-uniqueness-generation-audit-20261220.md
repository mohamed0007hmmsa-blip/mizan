# Adversarial audit: audit / uniqueness / generation / rules (2026-12-20)

Scope (owned files only): `engine-audit/src/audit.rs`, `stereotypy.rs`,
`engine-uniqueness/src/independent.rs`, `propagate.rs`, `uniqueness.rs`,
`engine-generation/src/drawing.rs`, `engine-rules/src/rules.rs`.
No upload, no model/provider calls. Tightening only.

## Fingerprint (valid generated tasks unchanged)

21 tasks (6 propagation families x seeds 1/3/42 at 13x13 + 3 legacy
5x5 seeds 1/7/11), FNV-1a over prompt+description+rules:
pre `bdf5fcaf2988ac1e`, post `bdf5fcaf2988ac1e` (identical).
Duplicate-rule scan pre-fix: 140 generated tasks, 0 with duplicate rules.

## Reproduced false certificates / false passes (pre-fix -> post-fix)

1. `check_uniqueness` certified an ideal outside the palette
   (`blue:*`, palette `red`/`*`, count symbol `*` == 1, 1x1) as
   `unique=true, method=exhaustive` -> now `Err`.
2. `check_uniqueness` certified a 2x2 ideal against a 1x1 counted
   grid as exhaustive-unique -> now `Err`.
3. `verify_task_certificate` accepted a hand-mutated empty ideal
   (exclusion + count red == 0, 1x1) -> now `Err` (empty ideal,
   duplicate alphabets, duplicate rules, out-of-grid blocks all
   refused).
4. `propagate` returned `proven` for `symmetry axis=diagonal`
   (silently compiled as horizontal); `prove_unique` then panicked
   in the final checker -> both now `contradiction`.
5. `fuzz_audit(seed, 0).passed()` was `true` with 0 cases/0 states
   -> now `false` (zero evidence never passes).
6. `brute_count(cap=0)` returned count 1, exhausted, 0 solutions;
   `audit_small(max_states=0)` labelled itself
   `independent-exhaustive-small` with 0 states -> cap 0 is `Err`;
   non-exhausted counts/audits are labelled `unproven`.
7. `count_solutions` with empty alphabets returned count 1,
   exhausted (the empty drawing as "unique") -> now count 0,
   not exhausted.
8. Generation with duplicate palettes (`red,red` / `*,*`) issued
   `unique=true` tasks on both paths -> now `Err`.
9. `check_uniqueness` with empty rules/empty ideal/cap 1 and
   `enforce_uniqueness` with empty rules (added 1 rule, claimed
   unique) -> now clean `Err`.

## Reproduced panics / overflow / OOM (pre-fix -> post-fix)

- Duplicate palette in `check_uniqueness`: freedom-witness `unwrap`
  panic -> alphabets deduplicated, verdict returned.
- Zero width in `count_solutions`: division-by-zero panic ->
  count 0, not exhausted. Zero dims/empty alphabets in
  `check_uniqueness`/`propagate`: panic -> `Err`/`contradiction`.
- Unknown rule kind, bad integer, bad radius/axis in
  propagate/count/check: panic -> unsatisfiable / count 0
  not-exhausted / `Err` via new `validate_rule_params`.
- `percent_to_count(i64::MAX/2, 100)`, equal-division total,
  tiling period `i64::MAX`: overflow panic (wrap in release) ->
  i128/checked arithmetic.
- Huge exclusion rectangle: `check_rule` iterated it,
  `validate_rule_set` materialised it (OOM-killed at
  1e6 x 1e6), propagate/spec took ~0.7-1.2 s at 1e8 wide ->
  clamped to the grid, ~0 ms, identical verdicts.
- Construction `rows=0` was vacuously satisfied in both checkers
  -> now unsatisfied in both (independent spec kept in agreement;
  fuzz seed 0x5EED caught the divergence during the fix).
- `beam_search_drawing(task, 0)`: `beam[0]` panic -> width max(1).
- `template_cells("bogus", ..)` / negative size, empty-palette
  template, corrupt-rule greedy/relabel, unknown-kind stereotypy
  signature, huge-dimension `log10_state_space`, out-of-grid
  position witness, empty `find_witness`, all-candidates-taken
  `fresh_novel_symbol`, huge generation dimensions (`w*h`
  overflow): all panics -> clean empty/Err/false results.
- `family_audit_gain(&[])` was `-0.0` -> `+0.0`.
- Stereotypy coverage counted unknown kinds/shapes (could exceed
  1.0; masked by an earlier panic) -> known-only, capped at 1.0;
  rule-less/empty-ideal tasks now flagged degenerate.
- Audit of a rule-less task ran all baselines; now zeroed with
  `shortcut_solves=false`, and `baseline_rule_shares` returns
  zeros without running baselines. Non-finite verdicts in
  `flag_model` are flagged instead of waved through by NaN.

## Tests

7 new adversarial tests (one per owned file).
`cargo test -p engine-audit -p engine-uniqueness
-p engine-generation -p engine-rules` with
`TMPDIR=~/workspace/.tmp/hb-audit`: 36 passed, 0 failed
(8 + 16 + 8 + 4). Clippy `--all-targets` on the four crates:
0 warnings. rustfmt applied to the 7 owned files.
`cargo check --workspace --all-targets`: clean.

## Remaining limits (not fixed, by design or out of scope)

- `check_uniqueness`/`verify_task_certificate` do not enforce the
  difficulty floor (MIN_RULES=2, MIN_FILLED_CELLS=3): a 1-rule,
  1-filled-cell task can still be honestly unique. The floor
  remains `difficulty_floor_ok`'s separate job.
- `propagate` alone can still return `proven` for an all-empty
  assignment (exclusion everywhere); `prove_unique` and the
  certificate gate reject empty ideals.
- Grids above 16,777,216 cells are refused as unproven/too large
  in count/witness/generation paths (valid tasks are far below).
- `pyramid_cells` itself still materialises what it is asked for;
  all internal checkers now bound it analytically first.
- Percentage-over-empty-drawing quirk (satisfied iff p == 0, op
  ignored) is documented semantics, mirrored by the independent
  spec; unchanged.
- Jaccard of two empty rule-kind sets stays 1.0 (identical sets);
  rule-less tasks are now flagged separately.
- Constructors in `engine-core` (not owned) still panic on empty
  ideal/unknown shape; hand-mutated tasks bypassing them are now
  rejected cleanly by the gates above.
