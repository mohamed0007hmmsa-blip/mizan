# Proof certificate card — `crates/engine-audit/src/stereotypy.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/stereotypy.rs` (1447 lines, 51 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `c69cd5774271387482c8dec2bad07554eca1c63d0f5ef3e2e5dc7a97a0f3f9f7`

## Canonical Lean file(s)

- [`lean/DatasetStereotypyFortify.lean`](../../../../lean/DatasetStereotypyFortify.lean)
- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)

## Capability covered

Stereotypy signature/sampling fortification.

## Explicit gap / refutation boundary

Model ≠ executed Rust; correspondence by fuzz/vectors/tests, not extraction. Residuals in fortify reports 2026-12-22..

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
