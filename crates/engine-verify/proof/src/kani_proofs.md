# Proof certificate card — `crates/engine-verify/src/kani_proofs.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/kani_proofs.rs` (862 lines, 20 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-verify`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `de72ff730bc48d1d583c2bedb676ce04a639fdf40b29221dfd2e381a26a42228`

## Canonical Lean file(s)

- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)
- [`lean/ScoringFortify2.lean`](../../../../lean/ScoringFortify2.lean)

## Capability covered

Governing scoring laws model-proven in Lean (validate consistency contract, exact-ideal characterisation, penalty non-negativity/monotonicity, NON_IDEAL_CAP reservation, closeness verdict dominance, saturating cast; 6 refutations) beside the bounded Kani harness statements.

## Explicit gap / refutation boundary

Executed Rust not proven equal to the Lean model; Kani harnesses not rerun in this audit and not cited as proven; f64 rounding/overflow, JSON parsing and Kani/CBMC execution not modelled.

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
