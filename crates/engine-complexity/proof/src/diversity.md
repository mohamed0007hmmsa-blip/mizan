# Proof certificate card — `crates/engine-complexity/src/diversity.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/diversity.rs` (2280 lines, 73 functions, 17 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `36ed6d90f0373c03f7c0f739dbe1b544219a5eb728470d755dcd94ff799a8271`

## Canonical Lean file(s)

- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)
- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)

## Capability covered

Diversity/counting/reporting invariants.

## Explicit gap / refutation boundary

Actual distribution/effective space must be measured.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
