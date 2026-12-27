# Proof certificate card — `crates/engine-verify/src/verify.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/verify.rs` (1963 lines, 58 functions, 15 inline tests at snapshot)
- **Crate:** `engine-verify`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `7d83785190ac998b268325947be8f8a5577c465df07157197f7fed18b74946c9`

## Canonical Lean file(s)

- [`lean/EngineVerification.lean`](../../../../lean/EngineVerification.lean)
- [`lean/EvaluationSoundness.lean`](../../../../lean/EvaluationSoundness.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Verdict/content/form and parser models; declared line-whitespace equivalence (blank lines/edge whitespace = form defect, not verdict zero, 2026-12-21).

## Explicit gap / refutation boundary

DEMOTED direct->partial next33: segment changed in integration (safety/anticheat/language), Lean mirror no longer exact for new code. f64/string/Rust control flow correspondence tested; concrete whitespace normalization tested, abstract equivalence invariance modelled in FairnessArchitecture.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-verify
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
