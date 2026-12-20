# Proof certificate card — `crates/engine-complexity/src/error_patterns.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/error_patterns.rs` (2346 lines, 68 functions, 21 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `7c5a141512049f44b0843f6e2b0d7df4448c10ac178a78f1ecd525f98293e390`

## Canonical Lean file(s)

- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)

## Capability covered

Escalation, pattern partition, comparison boundaries.

## Explicit gap / refutation boundary

Similarity calibration/sample size empirical.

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
