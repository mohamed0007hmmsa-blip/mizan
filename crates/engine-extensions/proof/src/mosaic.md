# Proof certificate card — `crates/engine-extensions/src/mosaic.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/mosaic.rs` (4778 lines, 144 functions, 29 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `f842d8f76f520ee38a5500aa00fb0fc8e4285a079c742860afd217b303ecadf2`

## Canonical Lean file(s)

- [`lean/MosaicExplosion.lean`](../../../../lean/MosaicExplosion.lean)
- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)

## Capability covered

Explosion and interlocking-law bounds.

## Explicit gap / refutation boundary

Concrete mechanisms/surface diversity empirical.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
