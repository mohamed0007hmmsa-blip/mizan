# Proof certificate card — `crates/engine-complexity/examples/infer_kernel_pred_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/infer_kernel_pred_measure.rs` (986 lines, 26 functions, 0 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `39c0c20a8cac14fda0beede47523939d5eb0f29d08a80c3e57f1bbd2087a8984`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Pre-registered predictive-only robustness successor for infer_kernel: base grammar selection/stopping/exact with predictive variants (law-average at stop, grammar full-budget, grammar+single predictive mix, twin+grammar hybrid), splitmix64 trial-seed mixing, tuning/final/adversarial seed bases disjoint from prior runs; library unchanged.

## Explicit gap / refutation boundary

Synthetic only and kill criterion 1 not passed 2026-12-21: frozen full-budget predictive pooled misspec log-loss 0.5309 vs single 0.5392 but per-law wins 1/4 (needed 3/4), adversarial pooled 1.0447 vs single 1.0433; matched exact structural (same stream as grammar); no Lean theorem claim, kernel stays disabled diagnostic-only.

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
