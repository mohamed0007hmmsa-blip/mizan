# Proof certificate card — `crates/engine-complexity/examples/infer_kernel_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/infer_kernel_measure.rs` (117 lines, 1 functions, 0 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `1939d09609c0b4ca2acd1221efdfb3a84e9d5f9533767731e281ddf400e3d365`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Reproducible v3 simulation and exact-compression speed measurement.

## Explicit gap / refutation boundary

Synthetic agents only; wall timings machine/load dependent, evaluation-count ratios exact.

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
