# Proof certificate card — `crates/engine-complexity/examples/infer_kernel_robust_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/infer_kernel_robust_measure.rs` (971 lines, 26 functions, 0 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `5124425877cc3bb4a99a509362e01f63e8804e0979c5fb4889b18da50d3b8bfa`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Pre-registered misspecification-robustness measurement for infer_kernel v3: five-likelihood-law ensemble (model averaging with prequentially updated floored weights) implemented in-example over the public infer_kernel API, tune grid on tuning seeds and frozen variant on fresh final seeds; library unchanged.

## Explicit gap / refutation boundary

Synthetic agents only and ensemble robustness refuted 2026-12-21: misspecified held-out log-loss 0.5548 vs single-law 0.5393, per-law wins 0/4, matched exact 449/1000 vs grammar 498/1000; no Lean theorem claim for the ensemble, kernel stays disabled diagnostic-only.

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
