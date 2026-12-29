# Proof certificate card — `crates/engine-complexity/examples/row_merge_library_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/row_merge_library_measure.rs` (291 lines, 7 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `7762306efec9caba078494cd83f9dd99e52f9181cb3fd73138e17e3b6b30f8ff`

## Canonical Lean file(s)

- [`lean/EmpiricalMeasure.lean`](../../../../lean/EmpiricalMeasure.lean)
- [`lean/RowMergeLibraryMeasureDirect.lean`](../../../../lean/RowMergeLibraryMeasureDirect.lean)

## Capability covered

Governing laws of its pure helpers in lean/EmpiricalMeasure.lean with Rust empirical_laws correspondence tests and fuzz round 2 fixes; the measurement/dump output itself remains empirical Direct mirror RowMergeLibraryMeasureDirect.lean integrated next33, differential-verified (team2-binding report)..

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; stub-oracle scope declared in source report. Example output may contain private task data and is not headline evidence; f64 arithmetic, wall timings, downstream library behaviour and simulation outcomes are empirical, not proven.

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
