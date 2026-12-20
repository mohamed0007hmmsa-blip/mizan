# Proof certificate card — `crates/engine-text/src/custom.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/custom.rs` (4620 lines, 100 functions, 15 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `7b3e35e486e760d1e30cc3d4e8a38870bfd0b0b53724537e7799e105a4d0cf5f`

## Canonical Lean file(s)

- [`lean/CustomQuestions.lean`](../../../../lean/CustomQuestions.lean)
- [`lean/ManualTests.lean`](../../../../lean/ManualTests.lean)

## Capability covered

Known-answer encoding preservation under injectivity.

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
