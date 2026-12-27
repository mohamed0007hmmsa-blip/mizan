# Proof certificate card — `crates/engine-generation/src/drawing.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-generation/src/drawing.rs` (4387 lines, 77 functions, 14 inline tests at snapshot)
- **Crate:** `engine-generation`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `79f09c2d4e77fafd84659f70819bf47757f506837d97d65fe228df7d9fc580c9`

## Canonical Lean file(s)

- [`lean/Propagation.lean`](../../../../lean/Propagation.lean)
- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)
- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/UnboundedEngine.lean`](../../../../lean/UnboundedEngine.lean)

## Capability covered

Witness/propagation issuance and distinctness models.

## Explicit gap / refutation boundary

Legacy path, RNG order, distribution and difficulty empirical.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-generation
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
