# Proof certificate card — `crates/engine-extensions/src/extension.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/extension.rs` (1807 lines, 87 functions, 12 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `e24e07b0aa6547c5836f96dda39721d2606d61a0163f2e3f5964814ad96939ff`

## Canonical Lean file(s)

- [`lean/GeneralWitnessKernel.lean`](../../../../lean/GeneralWitnessKernel.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/NoiseChannel.lean`](../../../../lean/NoiseChannel.lean)

## Capability covered

Extension admission/kernel conditions.

## Explicit gap / refutation boundary

Extension self-claims require actual-task re-verification.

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
