# Proof certificate card — `crates/engine-audit/src/dif_twin.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/dif_twin.rs` (390 lines, 13 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `148cb9b26d873f1c7f7bcd2c5b9bf1d12315b31e237bfc1e2fdb9f061ca790d9`

## Canonical Lean file(s)

- [`lean/DifTwinCalibration.lean`](../../../../lean/DifTwinCalibration.lean)
- [`lean/DifTwinDirect.lean`](../../../../lean/DifTwinDirect.lean)

## Capability covered

Direct Lean mirror of every public item (DifTwinDirect.lean, 26 theorems, 8 refutations) plus calibration algebra (DifTwinCalibration.lean): flag_scale in exact squared form with antitone law, n_required exact least count and monotonicity, logit_clipped clip+odds sign law, analyze step-for-step (means, sample variances, inverse-variance Q >= 0, split halves, variance ratio, no_data never zero), verdicts H1/H3/H4; differential vs executed Rust 813/813 rows shared with leaderboard (team4-direct REPORT), 0 diffs.

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; exact Rat vs f64 (non-finite is one none class, sd/flag scale carried squared, logit ln itself differential-checked via odds, not modelled); fresh-task DIF is a false-flag baseline, never contamination evidence, calibration bounds false flags without proving invariance; no sculpting leaf discharged.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit dif_twin
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_organization
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
