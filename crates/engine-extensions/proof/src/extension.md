# Proof certificate card — `crates/engine-extensions/src/extension.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/extension.rs` (2177 lines, 94 functions, 12 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `abf96a821777a0ba44f0f19a35fba5da0a8c5df1b33454f24628a2c36398e6b5`

## Canonical Lean file(s)

- [`lean/GeneralWitnessKernel.lean`](../../../../lean/GeneralWitnessKernel.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/NoiseChannel.lean`](../../../../lean/NoiseChannel.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Extension admission/kernel conditions; registry fairness certificate + declared line-whitespace equivalence and mandatory shortcut gate at issuance (2026-12-21).

## Explicit gap / refutation boundary

Extension self-claims require actual-task re-verification; fairness gate proves spec/prompt/ideal/scorer correspondence on attacked variants, not semantic determination of the ideal.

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
