# Proof certificate card — `crates/engine-complexity/src/dual_witness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/dual_witness.rs` (1318 lines, 46 functions, 16 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `33696c9d2f91d820d64811d13cb3c47586ad13eb1e7ebad3473f462cf73c3f47`

## Canonical Lean file(s)

- [`lean/DualCycleWitness.lean`](../../../../lean/DualCycleWitness.lean)

## Capability covered

Dual regret unique optimum/margin/stability.

## Explicit gap / refutation boundary

Explicit matrix shortcut; scale calibration empirical.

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
