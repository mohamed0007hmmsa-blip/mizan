# Proof certificate card — `crates/engine-extensions/src/extension.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/extension.rs` (2172 lines, 93 functions, 12 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `3c4048826287e7c2e89667cff35600ca58b99def1b3361a9d74b1322643cc731`

## Canonical Lean file(s)

- [`lean/GeneralWitnessKernel.lean`](../../../../lean/GeneralWitnessKernel.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/NoiseChannel.lean`](../../../../lean/NoiseChannel.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)
- [`lean/WhitespaceTranslationValidation.lean`](../../../../lean/WhitespaceTranslationValidation.lean)

## Capability covered

Extension admission/kernel conditions; registry fairness certificate + declared line-whitespace equivalence and mandatory shortcut gate at issuance (2026-12-21); whitespace-equivalence segment (lines 282-343, 62 lines) translation-validated at model level: Rust-model step machine = declarative spec for all inputs given std lines/trim models (WhitespaceTranslationValidation.lean, 19 theorems).

## Explicit gap / refutation boundary

Extension self-claims require actual-task re-verification; fairness gate proves spec/prompt/ideal/scorer correspondence on attacked variants, not semantic determination of the ideal; executed Rust = Lean still 0/93 files, one segment model-level only, score_with_equivalence float logic unproven.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
