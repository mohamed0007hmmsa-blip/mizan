# Proof certificate card — `crates/engine-extensions/src/distort.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/distort.rs` (1603 lines, 34 functions, 12 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `d0503b18f770be358e70402b7653bde30956ab45c331ff67fa7d8ef122c0b85c`

## Canonical Lean file(s)

- [`lean/LetterDistortion.lean`](../../../../lean/LetterDistortion.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Distortion invertibility given position; worked-example collision avoidance; certificate re-checks fairness raw prompt and declared line-whitespace equivalence (2026-12-21).

## Explicit gap / refutation boundary

Context recovery difficulty empirical; admission-gate metadata threshold unchanged, generator-side example check carries no threshold.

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
