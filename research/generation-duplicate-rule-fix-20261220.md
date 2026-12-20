# Duplicate-rule emission fix in drawing generation (2026-12-20)

Scope: `crates/engine-generation/src/drawing.rs` only, plus this
note. No upload, no model/provider calls. Incident source:
`complexity-diagnostic-audit-20261220.md` (seed 1907042637,
tiling 2x7 multi, position pin duplicated; 1 of 68 issued in
that audit's 600-draw fuzz).

## Reproduction before the fix (exact counts)

Deterministic harness (temporary crate outside the repo,
release build) over both generation paths:

- Named case: seed 1907042637, tiling multi, 2x7 issued
  `PROP71ab294d-tiling-2x7-multi` with 15 rules, 1 exact
  duplicate: `position x=1 y=0 color=blue symbol=+` twice.
  The transposed 7x2 issued 16 rules, also 1 duplicate
  (`position x=0 y=1` twice).
- Broad propagation fuzz: 9 family/content combos
  (symmetry/tiling/pyramid single+multi, irregular,
  symmetry_tiling, symmetry_irregular) x 14 sizes
  (2x7, 7x2, 3x3, 3x5, 5x3, 4x6, 6x4, 5x5, 7x7, 9x9, 13x13,
  2x13, 13x2, 3x13) x 30 seeds = 3780 draws, 2639 issued,
  180 with a duplicated rule (tiling/multi 120 of 390 issued,
  tiling/single 60 of 420 issued, every other family 0).
- `extra_rule_kinds` variant: 360 draws, 260 issued, 30
  duplicated (tiling/multi 20 of 40, tiling/single 10 of 40).
- Legacy `generate_task`: 200 draws (6 shapes x 20 seeds at
  5x5, 4 rule-kind sets x 20 seeds at 6x6), 199 issued,
  0 duplicated, 1 unbuildable-request error.
- Total: 4342 draws, 3100 issued, 212 tasks with a duplicate,
  212 duplicate rule instances, all 212 of kind `position`,
  exactly 1 per affected task.

Root cause: the tiling candidates (single and multi) probe
fixed seed cells `[(0,0), (0,height/2), (0,height-1)]` or
`[(0,0), (width/2,0), (width-1,0)]`. On a dimension of 2 the
last two probes coincide (`2/2 == 2-1`), and because the
repeated cell is filled the list still has length 3, so the
distinct-cell fallback never runs and the same position pin
is emitted twice. Every other constructor was checked:
symmetry/irregular/symmetry-irregular sample distinct cells,
pyramid apex/corners are distinct at its row bounds,
exclusion rects are disjoint by construction (stripes,
holes, cover intervals, balance cells), content rules differ
by target/value, extra kinds are kind-guarded, and the legacy
derive loop / structural extras / discriminator search
already refuse exact duplicates (`rule_kinds` repeats are
rejected up front).

## Fix (drawing.rs only)

1. `prop_position_rules` pins each cell once (source fix;
   covers any repeated probe cell in any family).
2. `dedupe_rules` backstop at issuance: propagation
   candidates are deduplicated before the position-fraction
   gate and before `prove_unique`, and again after
   extra-kind substitution; the legacy path deduplicates
   before returning (recomputing the position fraction),
   guards structural-rule pushes, and skips a floor-repair
   discriminator already present. First occurrence and
   relative order are preserved; no RNG is consumed.

Removing an exact copy does not change the solution set, and
the propagation path re-runs `prove_unique` on the exact
deduplicated set it prints and scores, so the certificate
claim is proven for the issued text, not inherited from the
duplicated set.

## After the fix (same harness, same draws)

- Total: 4342 draws, 3100 issued (same count), 0 tasks with
  a duplicate, 0 duplicate instances, same 1 legacy error.
- Named case: 2x7 issues 14 rules (was 15), position pins 2
  (was 3 with one repeated), `verify_task_certificate`
  re-proves Ok; 7x2 issues 15 rules (was 16).
- Clean-task invariance: FNV-1a fingerprint over task id,
  dims, rules in issued order, ideal cells, description,
  prompt and position fraction (uniqueness detail excluded,
  it carries elapsed seconds). All 2888 previously clean
  issued tasks are byte-identical after the fix
  (aggregate hash `18b7568e3a400d18` before; per-task compare
  2888 same, 0 changed, 0 missing). The 212 previously
  duplicated tasks all still issue, now duplicate-free;
  only their text changed (one redundant rule line removed,
  position fraction recomputed on the smaller set).

## Comparability impact

Only tasks that previously carried a duplicate change at
all: same seed, same ideal, same solution set, one fewer
printed rule. Scores on clean tasks are on the identical
ruler before/after. A historical score on a duplicated task
was measured against a prompt that stated one pin twice;
the ideal and the correct answer are unchanged, so content
scoring is comparable, but the printed rule count and
position fraction of those tasks differ by that one line.

## Tests

4 new tests in `drawing.rs` (12 total in the crate, all
passing, `cargo test -p engine-generation`):

- `dedupe_rules_preserves_clean_lists_and_order`
- `named_duplicate_position_pin_seed_is_fixed_and_reproven`
  (14 rules, 2 position pins, `prove_unique` = proven)
- `no_family_issues_duplicate_rules_on_small_grids`
  (9 combos x 5 sizes incl. dimension-2 grids x 20 seeds x
  extra-kinds on/off; >500 issued, 0 duplicates)
- `clean_tasks_unchanged_by_duplicate_rule_fix`
  (pre-fix fingerprints pinned for tiling/multi 13x13,
  symmetry/single 5x5, irregular/single 13x13, legacy
  rectangle_solid 5x5)

`rustfmt --check` clean on the owned file; `cargo clippy
-p engine-generation --all-targets` clean, no warnings.
Downstream `cargo test -p engine-complexity` also passes
(172 + 7 + 4 = 183 tests, 0 failed).

## Limits

- The fuzz is finite (4342 draws, sizes up to 13x13, default
  palettes); the backstop, not the fuzz, is what makes
  duplicate issuance impossible from this file's paths, and
  it only removes exact kind+params copies -- near-duplicate
  rules that merely imply each other are untouched (by
  design; several are load-bearing redundancy).
- Legacy deduplication at return could in principle issue
  fewer rules than `n_rules` requested if a duplicate ever
  reached it; no such case was observed (0 of 199 issued),
  and the alternative was issuing the duplicate.
- Hand-built tasks outside this generator can still carry
  duplicates; that remains the certificate gate's job, as
  before.
