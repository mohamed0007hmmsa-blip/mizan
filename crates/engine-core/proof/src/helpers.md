# Proof certificate card — `crates/engine-core/src/helpers.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/helpers.rs` (158 lines, 7 functions, 2 inline tests at snapshot)
- **Crate:** `engine-core`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `94292ae3bd0daf3fde42fd1bc72a611792b304ba7d7bfda40db9962716a850d9`

## Canonical Lean file(s)

- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)

## Capability covered

String helper boundary named in correspondence model.

## Explicit gap / refutation boundary

Exact Rust string mechanics tested, not proven.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-core
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
