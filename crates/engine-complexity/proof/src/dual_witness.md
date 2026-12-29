# Proof certificate card — `crates/engine-complexity/src/dual_witness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/dual_witness.rs` (1316 lines, 46 functions, 16 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `a907166c010a9150207ccbb56d75421070e2f6c55952e717aa12f3366ec79e58`

## Canonical Lean file(s)

- [`lean/DualCycleWitness.lean`](../../../../lean/DualCycleWitness.lean)

## Capability covered

Dual regret unique optimum/margin/stability.

## Explicit gap / refutation boundary

Explicit matrix shortcut; scale calibration empirical.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
