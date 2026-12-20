# Proof certificate card — `crates/engine-text/src/compositional.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/compositional.rs` (3355 lines, 58 functions, 13 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `5db62a40a549f914e8c70351d17d197ad5847526a5c2c0be41987a463dc44eff`

## Canonical Lean file(s)

- [`lean/Infinitude.lean`](../../../../lean/Infinitude.lean)
- [`lean/AxesCardinality.lean`](../../../../lean/AxesCardinality.lean)
- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)

## Capability covered

Composition/product task-space bounds.

## Explicit gap / refutation boundary

Concrete generator distribution/difficulty empirical.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
