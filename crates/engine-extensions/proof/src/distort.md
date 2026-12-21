# Proof certificate card — `crates/engine-extensions/src/distort.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/distort.rs` (1589 lines, 34 functions, 12 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `9bb99bc3a0b4f985096f4cc2a2ca004f5e3ab4aea9140f7a358595690189174d`

## Canonical Lean file(s)

- [`lean/LetterDistortion.lean`](../../../../lean/LetterDistortion.lean)

## Capability covered

Distortion invertibility given position; worked-example collision avoidance (alternate example when the primary would quote the task, tested 2026-12-21).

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
