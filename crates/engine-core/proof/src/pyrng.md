# Proof certificate card — `crates/engine-core/src/pyrng.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-core/src/pyrng.rs` (642 lines, 30 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-core`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `b602cb3049e05f8e966bc309db1799b8f48b18e231807c2e53b9798c7524990f`

## Canonical Lean file(s)

- [`lean/SeedCoverage.lean`](../../../../lean/SeedCoverage.lean)
- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/PyRngFortify.lean`](../../../../lean/PyRngFortify.lean)
- [`lean/PyRngDirect.lean`](../../../../lean/PyRngDirect.lean)

## Capability covered

Direct Lean mirror of full MT19937 state/init_by_array/twist/temper and every draw method (PyRngDirect.lean, 36 theorems, 6 refutations); seed coverage/distinctness consequences in SeedCoverage/SeedDistinctness; arithmetic layer in PyRngFortify.lean. Differential vs executed Rust: team-3 2026-12-23 report.

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; uniform float rounding, panic paths, rejection termination probability unmodelled (declared in PyRngDirect.lean).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-core
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
