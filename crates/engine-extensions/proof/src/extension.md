# Proof certificate card — `crates/engine-extensions/src/extension.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/extension.rs` (2336 lines, 94 functions, 12 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `619c60afadaf99afa90e2efc5bc5c3eea47ebbf512762fb3bb4b5c1717b565ba`

## Canonical Lean file(s)

- [`lean/GeneralWitnessKernel.lean`](../../../../lean/GeneralWitnessKernel.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/NoiseChannel.lean`](../../../../lean/NoiseChannel.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)
- [`lean/WhitespaceTranslationValidation.lean`](../../../../lean/WhitespaceTranslationValidation.lean)

## Capability covered

Extension contract/registry: admission/kernel conditions, registry fairness certificate + declared line-whitespace equivalence, mandatory shortcut gate at issuance, HEADLINE_EXCLUDED_BRANCHES now covering the four old language branches plus spatial-coupled/semantic-transform (2026-12-28, diagnostic/headline=false), duplicate-key/unknown-param loud rejection. File grew 2172->2336 lines.

## Explicit gap / refutation boundary

Extension self-claims require actual-task re-verification; fairness gate proves spec/prompt/ideal/scorer correspondence on attacked variants, not semantic determination of the ideal; executed Rust = Lean still not established (one whitespace segment model-level only), score_with_equivalence float logic unproven. New exclusion/registration paths unmodelled; headline 0/11 refused.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
