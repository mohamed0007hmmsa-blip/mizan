# Proof certificate card — `crates/engine-complexity/examples/infer_sim.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/infer_sim.rs` (22 lines, 1 functions, 0 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `bcb4616528a15488dbc3955d64e8f277c8a662b478c78bae7c82e0a4c6ae63ea`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Thin CLI printing the infer_select simulate_strategies table (v2 vs fixed vs v1) across matched, misspecified, drift and out-of-model scenarios.

## Explicit gap / refutation boundary

Synthetic table only; matched scenario is generated from the v2 feature model and favours v2 by construction; not real-model evidence and no theorem claim.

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
