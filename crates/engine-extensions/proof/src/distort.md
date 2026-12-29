# Proof certificate card — `crates/engine-extensions/src/distort.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/distort.rs` (2115 lines, 44 functions, 13 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `1bf177a8bd4c5b6abede1722d777ddea974744a6d0a9f95b9a675a4330d0cd99`

## Canonical Lean file(s)

- [`lean/LetterDistortion.lean`](../../../../lean/LetterDistortion.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

One-letter distortion (insert/substitute, inverse/chain variants): donor+positions seed-derived, encoding injective given position+letter, generation/scoring share one per-part rule (every whitespace part distorted exactly once incl. signed/decimal numbers and punctuation parts; invisible-substitution parts get donor inserted instead, stated in prompt), certificate re-verifies question words/donors/positions/ideal plus regeneration from seed+params and fairness raw prompt/line-whitespace equivalence. File grew 1599->2115 lines.

## Explicit gap / refutation boundary

Lean (LetterDistortion/FairnessArchitecture) proves invertibility given position and governing conditions only; concrete generator/scorer, context-recovery difficulty and the new per-part exception paths are tested, not mirrored. Admission-gate metadata threshold unchanged. Branch headline=false/diagnostic (headline 0/11 refused).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
