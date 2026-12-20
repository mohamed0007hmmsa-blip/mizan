# Proof certificate card — `crates/engine-cli/src/analysis.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/analysis.rs` (1549 lines, 55 functions, 19 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `d6e4a96eb173d75459b966f5954596c9c956371c39470c1c2294a36bc7034ae9`

## Canonical Lean file(s)

- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)
- [`lean/Fluctuation.lean`](../../../../lean/Fluctuation.lean)

## Capability covered

Wilson/Pareto/bands/fluctuation models.

## Explicit gap / refutation boundary

Descriptive analysis, not construct validity.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
