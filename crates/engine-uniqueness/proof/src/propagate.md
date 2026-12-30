# Proof certificate card — `crates/engine-uniqueness/src/propagate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/propagate.rs` (2657 lines, 55 functions, 12 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `516b6766e7d49a4d85cf865d9331284351edc49fe9a2ea7783ee4fa758e38cfe`

## Canonical Lean file(s)

- [`lean/Propagation.lean`](../../../../lean/Propagation.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)
- [`lean/PropagatorCompleteness.lean`](../../../../lean/PropagatorCompleteness.lean)

## Capability covered

Sound contracting propagation forcing uniqueness; declared completeness scope (2026-12-23): completeness claimed only for Horn/forced-cell encodings (PropagatorCompleteness.lean), outside Horn sound but incomplete, stalled never means non-unique; scope classifier fuzz-tested against its spec Setup caps + deterministic work budget typed refusal (next16 team4)..

## Explicit gap / refutation boundary

DEMOTED direct->partial next33: segment changed in integration (safety/anticheat/language), Lean mirror no longer exact for new code. Every Rust propagator branch not extracted; Horn completeness is about the abstract clause model, not a claim that drawing rule kinds encode as Horn clauses Grids >1,048,576 cells now stalled+refusal (safe direction)..

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-uniqueness
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
