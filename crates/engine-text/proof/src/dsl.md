# Proof certificate card — `crates/engine-text/src/dsl.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/dsl.rs` (1157 lines, 25 functions, 5 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `7132c7cf2d01e296c529d45bf2dec53d3291d109687f6bcc26b1d7b0918acd77`

## Canonical Lean file(s)

- [`lean/DescriptionDSL.lean`](../../../../lean/DescriptionDSL.lean)

## Capability covered

Description language semantics/optimality boundary.

## Explicit gap / refutation boundary

Parser/renderer Rust behavior tested.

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
