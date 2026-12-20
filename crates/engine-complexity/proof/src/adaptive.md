# Proof certificate card — `crates/engine-complexity/src/adaptive.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/adaptive.rs` (591 lines, 24 functions, 9 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `c8ff0bb3125a03f950499a21f14393f04880bed8065aae83c45708f444b552b8`

## Canonical Lean file(s)

- [`lean/AdaptiveDifficulty.lean`](../../../../lean/AdaptiveDifficulty.lean)

## Capability covered

Staircase bracket/uncertainty shrinkage.

## Explicit gap / refutation boundary

Model response/difficulty calibration empirical.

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
