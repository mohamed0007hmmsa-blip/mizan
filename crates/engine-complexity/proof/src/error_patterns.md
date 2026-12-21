# Proof certificate card — `crates/engine-complexity/src/error_patterns.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/error_patterns.rs` (2624 lines, 70 functions, 22 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `0c8f064d3d7980e521c07f3c68564850f16901696709d61a9ccdefa2110734d3`

## Canonical Lean file(s)

- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)

## Capability covered

Escalation, pattern partition, comparison boundaries; adversary_next_round_bayes may only reorder the fixed-offset diagnostic probe plan (same probes/seeds) and defaults to identical fixed order with no kill-gate evidence.

## Explicit gap / refutation boundary

Similarity calibration/sample size empirical; bayes selector disabled by kill gate (see bayes_select card), headline and locked confirmation have no selector call path.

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
