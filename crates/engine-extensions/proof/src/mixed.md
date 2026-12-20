# Proof certificate card — `crates/engine-extensions/src/mixed.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/mixed.rs` (907 lines, 28 functions, 7 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `ae8298e1382c37da172a973badf464f24554691e439b261b66d96f1ef9816b89`

## Canonical Lean file(s)

- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)

## Capability covered

Separator decoding and injectivity premises.

## Explicit gap / refutation boundary

Dataset/language semantics empirical.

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
