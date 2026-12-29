# Proof certificate card — `crates/engine-complexity/src/held_out.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/held_out.rs` (1147 lines, 37 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `6e0d76b308deed402c8d1e8c786026eb826d64d0904646bf8aa9a0ad0a0948ff`

## Canonical Lean file(s)

- [`lean/Identification.lean`](../../../../lean/Identification.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)
- [`lean/MemorizationCollapse.lean`](../../../../lean/MemorizationCollapse.lean)

## Capability covered

Held-out identification boundary hH.

## Explicit gap / refutation boundary

Construct validity remains empirical premise.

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
