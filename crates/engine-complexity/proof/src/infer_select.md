# Proof certificate card — `crates/engine-complexity/src/infer_select.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/infer_select.rs` (1231 lines, 38 functions, 6 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `710fab697040963b06f257c56bbeec19da2b949733b801ee03eb8102ee6cc5b5`

## Canonical Lean file(s)

- [`lean/BayesSelect.lean`](../../../../lean/BayesSelect.lean)

## Capability covered

v2 generalized weakness inference: feature-conditional logistic likelihood rows (trait threshold/profile vs candidate branch/pattern/level/intent), robust contamination+forgetting posterior, per-branch calibration grid fit by prequential log-loss, optional two-step lookahead; gated entry rejects headline and locked confirmation and requires kill-gate evidence (Lean BayesSelect section 8 bounds contamination influence, forgetting shrink/erasure and calibration-mixture normalization in the integer model; section 7 kill gate and purpose separation).

## Explicit gap / refutation boundary

Diagnostic only, not enabled: clean held-out not passed (research/infer-select-20261221.md clean_heldout=false, enabled=false); logistic rows, calibration fit, lookahead value and simulation gains are empirical, matched simulation favours v2 by construction, Rust-Lean correspondence tested not proven.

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
