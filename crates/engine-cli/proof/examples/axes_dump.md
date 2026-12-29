# Proof certificate card — `crates/engine-cli/examples/axes_dump.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/examples/axes_dump.rs` (668 lines, 15 functions, 2 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-cli`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `18092c279dc3df099b8accbae9bc68a44230d0f29dfa8db44e33d40a1ae8494e`

## Canonical Lean file(s)

- [`lean/AxesDumpDirect.lean`](../../../../lean/AxesDumpDirect.lean)
- [`lean/EmpiricalExamples.lean`](../../../../lean/EmpiricalExamples.lean)

## Capability covered

Governing laws of its pure helpers in lean/EmpiricalExamples.lean with Rust empirical_laws correspondence tests and fuzz round 2 fixes; the measurement/dump output itself remains empirical Direct mirror AxesDumpDirect.lean integrated next33, differential-verified (team2-binding report)..

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; stub-oracle scope declared in source report. Example output may contain private task data and is not headline evidence; f64 arithmetic, wall timings, downstream library behaviour and simulation outcomes are empirical, not proven.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
