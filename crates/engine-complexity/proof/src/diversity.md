# Proof certificate card — `crates/engine-complexity/src/diversity.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/diversity.rs` (2372 lines, 78 functions, 17 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `49bcef38ee679ada0906d6d6c35050b766b7295a1bbbe93671bf5615b86f84e5`

## Canonical Lean file(s)

- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)
- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)

## Capability covered

Diversity/counting/reporting invariants.

## Explicit gap / refutation boundary

Actual distribution/effective space must be measured.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
