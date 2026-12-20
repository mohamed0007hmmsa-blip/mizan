# Proof certificate card — `crates/engine-generation/src/drawing.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-generation/src/drawing.rs` (4339 lines, 76 functions, 13 inline tests at snapshot)
- **Crate:** `engine-generation`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `3398460429bbf701d1747dbe0e29fb8a32b716405c80b4f761a875d720ef5977`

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
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
