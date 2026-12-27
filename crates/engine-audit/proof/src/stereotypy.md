# Proof certificate card — `crates/engine-audit/src/stereotypy.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/stereotypy.rs` (1449 lines, 51 functions, 9 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `cb4c2118885669abc5cc276bb77714b9d94679b2e7f8536b30cde10640259777`

## Canonical Lean file(s)

- [`lean/DatasetStereotypyFortify.lean`](../../../../lean/DatasetStereotypyFortify.lean)
- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)

## Capability covered

Stereotypy signature/sampling fortification.

## Explicit gap / refutation boundary

Model ≠ executed Rust; correspondence by fuzz/vectors/tests, not extraction. Residuals in fortify reports 2026-12-22..

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
