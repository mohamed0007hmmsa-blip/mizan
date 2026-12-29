# Proof certificate card — `crates/engine-complexity/examples/infer_kernel_robust_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/infer_kernel_robust_measure.rs` (1033 lines, 27 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `3676e661da8a992cc7e7eb23ff74e07ecec2e9838ec01f86af591113ebe6bfde`

## Canonical Lean file(s)

- [`lean/EmpiricalMeasure.lean`](../../../../lean/EmpiricalMeasure.lean)

## Capability covered

Governing laws of its pure helpers in lean/EmpiricalMeasure.lean with Rust empirical_laws correspondence tests and fuzz round 2 fixes; the measurement/dump output itself remains empirical.

## Explicit gap / refutation boundary

Example output may contain private task data and is not headline evidence; f64 arithmetic, wall timings, downstream library behaviour and simulation outcomes are empirical, not proven.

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
