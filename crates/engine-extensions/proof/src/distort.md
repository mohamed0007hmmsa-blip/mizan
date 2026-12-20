# Proof certificate card — `crates/engine-extensions/src/distort.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/distort.rs` (1373 lines, 31 functions, 10 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `38a833fc1e65f92904c2d228bf216941a0891e07937727bc950dbcf461bf215e`

## Canonical Lean file(s)

- [`lean/LetterDistortion.lean`](../../../../lean/LetterDistortion.lean)

## Capability covered

Distortion invertibility given position.

## Explicit gap / refutation boundary

Context recovery difficulty empirical.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
