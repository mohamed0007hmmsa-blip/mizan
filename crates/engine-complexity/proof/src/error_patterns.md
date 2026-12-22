# Proof certificate card — `crates/engine-complexity/src/error_patterns.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/error_patterns.rs` (2740 lines, 72 functions, 22 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `218d8097910a4fe8651f1aae598476c1360516a4dd6e2de3e1c14c2d454af145`

## Canonical Lean file(s)

- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)

## Capability covered

Escalation, pattern partition, comparison boundaries, modality-general pattern laws, Bray-Curtis observable error-pattern similarity and precise score; adversary_next_round_bayes may only reorder the fixed-offset diagnostic probe plan (same probes/seeds), defaults to identical fixed order with no kill-gate evidence, and the optional-experimental variant reorders only on explicit opt-in with kill reasons reported.

## Explicit gap / refutation boundary

Similarity calibration/sample size empirical and observable behaviour only, never internal mechanism; bayes selector disabled by kill gate by default (see bayes_select card), headline and locked confirmation have no selector call path.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
