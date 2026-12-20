# Proof certificate card — `crates/engine-text/src/semantic.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/semantic.rs` (3269 lines, 56 functions, 21 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `1bf168bd1359fea2592bd6c6f7cfd681c3892747b4bda2353a5f86e857eb2462`

## Canonical Lean file(s)

- [`lean/SemanticDrawing.lean`](../../../../lean/SemanticDrawing.lean)
- [`lean/CustomQuestions.lean`](../../../../lean/CustomQuestions.lean)

## Capability covered

Glyph composition injectivity under premises.

## Explicit gap / refutation boundary

Font/glyph tables and rendering tested.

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
