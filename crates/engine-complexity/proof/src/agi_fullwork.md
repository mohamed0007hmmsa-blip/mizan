# Proof certificate card — `crates/engine-complexity/src/agi_fullwork.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_fullwork.rs` (2476 lines, 52 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `d24304874f7cdadfe1450aece455233e3a8e1f3fbde1dcfbac8f6dd575f9360e`

## Canonical Lean file(s)

- [`lean/AgiFullwork.lean`](../../../../lean/AgiFullwork.lean)

## Capability covered

Root 5: charges full work for whole seven-stage composite (scan/init/decode/arith/edge/merge/memo/selection/output), success = final answer equals certified ideal.

## Explicit gap / refutation boundary

Review found MITM outside portfolio 300/300 below bars, so task-level low-work claim not counted (v6 header); declared pseudocode units not CPU, Lean abstract. Headline refused (memorization ruler pass 0/11, fail 11/11); .

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
