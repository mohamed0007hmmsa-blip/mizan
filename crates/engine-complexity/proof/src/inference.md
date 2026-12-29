# Proof certificate card — `crates/engine-complexity/src/inference.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/inference.rs` (979 lines, 24 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `3d5f8b9c7e9f41037bcfe3e9c7b45a7db131c39494043172de64ffc91292a60d`

## Canonical Lean file(s)

- [`lean/InferenceLevelsFortify.lean`](../../../../lean/InferenceLevelsFortify.lean)
- [`lean/Identification.lean`](../../../../lean/Identification.lean)

## Capability covered

Inference strip/hint/normalise fortification; ideal-leak fixed.

## Explicit gap / refutation boundary

Model ≠ executed Rust; correspondence by fuzz/vectors/tests, not extraction. Residuals in fortify reports 2026-12-22..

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
