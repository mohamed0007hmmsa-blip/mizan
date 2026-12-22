# Proof certificate card — `crates/engine-text/src/custom.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/custom.rs` (4650 lines, 100 functions, 15 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `403a3d1e1cda06de1f091b61d2b73f5ebb6ce1b1f590d47e52e2c569a78f9beb`

## Canonical Lean file(s)

- [`lean/CustomQuestions.lean`](../../../../lean/CustomQuestions.lean)
- [`lean/ManualTests.lean`](../../../../lean/ManualTests.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Known-answer encoding preservation under injectivity; declared line-whitespace equivalence and prompt-wording fairness fixes (2026-12-21).

## Explicit gap / refutation boundary

Free-text semantics/user ideal uniqueness not proven.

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
