# Proof certificate card — `crates/engine-complexity/src/error_patterns.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/error_patterns.rs` (2760 lines, 69 functions, 22 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `8a3adc7c8caeaf3a10bc3bbd2b07161c7c4c82d748c12c48e3858f7adcd250cc`

## Canonical Lean file(s)

- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)

## Capability covered

Escalation, pattern partition, comparison boundaries, modality-general pattern laws, Bray-Curtis observable error-pattern similarity and precise score; adversary_next_round_bayes may only reorder the fixed-offset diagnostic probe plan (same probes/seeds), defaults to identical fixed order with no kill-gate evidence, and the optional-experimental variant reorders only on explicit opt-in with kill reasons reported.

## Explicit gap / refutation boundary

Similarity calibration/sample size empirical and observable behaviour only, never internal mechanism; bayes selector disabled by kill gate by default (see bayes_select card), headline and locked confirmation have no selector call path.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
