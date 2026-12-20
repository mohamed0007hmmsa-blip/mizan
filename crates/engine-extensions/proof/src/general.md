# Proof certificate card — `crates/engine-extensions/src/general.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/general.rs` (1328 lines, 93 functions, 6 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `828cad9917b3e6b650ecb750e2d36c1aafe566c4da09bb5d32399dca10daafed`

## Canonical Lean file(s)

- [`lean/GeneralWitnessKernel.lean`](../../../../lean/GeneralWitnessKernel.lean)

## Capability covered

Witness-first kernel acceptance class.

## Explicit gap / refutation boundary

Future modality adapters not implemented/proven.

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
