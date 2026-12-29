# Proof certificate card — `crates/engine-complexity/examples/shortcut_gate_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/shortcut_gate_measure.rs` (494 lines, 15 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `d9856a162934ebf5f0a2af80e89593e12b50caf1997bfd80ab70e59cadaab1ed`

## Canonical Lean file(s)

- [`lean/EmpiricalExamples.lean`](../../../../lean/EmpiricalExamples.lean)
- [`lean/ShortcutGateMeasureDirect.lean`](../../../../lean/ShortcutGateMeasureDirect.lean)

## Capability covered

Governing laws of its pure helpers in lean/EmpiricalExamples.lean with Rust empirical_laws correspondence tests and fuzz round 2 fixes; the measurement/dump output itself remains empirical Direct mirror ShortcutGateMeasureDirect.lean integrated next33, differential-verified (team2-binding report)..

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
