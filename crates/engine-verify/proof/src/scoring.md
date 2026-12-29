# Proof certificate card — `crates/engine-verify/src/scoring.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/scoring.rs` (2103 lines, 57 functions, 20 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-verify`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `622a459d157793152b0348c80deeff883797b38051358ccd55f23d7f70d0cbd2`

## Canonical Lean file(s)

- [`lean/EvaluationSoundness.lean`](../../../../lean/EvaluationSoundness.lean)
- [`lean/ConfigurableScoring.lean`](../../../../lean/ConfigurableScoring.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)

## Capability covered

Fixed verdict and configurable relative scoring; try_rule/form_violation_count checked Option twins (rocket-fortify team2, panic wrappers unchanged).

## Explicit gap / refutation boundary

DEMOTED direct->partial next33: segment changed in integration (safety/anticheat/language), Lean mirror no longer exact for new code. f64 arithmetic and profile parsing tested.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
