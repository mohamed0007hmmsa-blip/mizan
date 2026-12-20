# Proof certificate card — `crates/engine-core/src/blocks.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/blocks.rs` (665 lines, 30 functions, 6 inline tests at snapshot)
- **Crate:** `engine-core`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `8fc896762438a48fa9fae55b80c44cc6641008d6478a00fffb72ff24eb038aaf`

## Canonical Lean file(s)

- [`lean/Foundation.lean`](../../../../lean/Foundation.lean)
- [`lean/SymbolLanguage.lean`](../../../../lean/SymbolLanguage.lean)

## Capability covered

Cell/block vocabulary model.

## Explicit gap / refutation boundary

Rust struct/layout/string behavior not extracted.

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
