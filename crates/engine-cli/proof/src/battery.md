# Proof certificate card — `crates/engine-cli/src/battery.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/battery.rs` (3584 lines, 80 functions, 37 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `4bd12bfd1594350b1782fb3a2eb07375b655a2db96f178206848c44ee8ed05ad`

## Canonical Lean file(s)

- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/Leaderboard.lean`](../../../../lean/Leaderboard.lean)

## Capability covered

Distinct battery/admission/track separation; mandatory shortcut-gate admission accounting with gate-rejection cache (2026-12-21).

## Explicit gap / refutation boundary

CLI orchestration/provider behavior tested; gate bounds named baselines only.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
