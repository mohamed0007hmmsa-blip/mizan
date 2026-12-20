# Proof certificate card — `crates/engine-extensions/src/glyph.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/glyph.rs` (645 lines, 17 functions, 6 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `b21511b9292d76142342477d21f7cf68f3ebb765a00cf913d04af810b9b4252f`

## Canonical Lean file(s)

- [`lean/SemanticDrawing.lean`](../../../../lean/SemanticDrawing.lean)

## Capability covered

Glyph composition uniqueness premises.

## Explicit gap / refutation boundary

Glyph tables/rendering tested.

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
