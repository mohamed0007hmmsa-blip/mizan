# Proof certificate card — `crates/engine-complexity/src/manual_tests.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/manual_tests.rs` (1285 lines, 39 functions, 11 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `74a31b07950f68376121166b8b5d1bab0a7810cb689d142cdab8f0cf067f771e`

## Canonical Lean file(s)

- [`lean/ManualTests.lean`](../../../../lean/ManualTests.lean)

## Capability covered

Manual credit bounds and headline separation.

## Explicit gap / refutation boundary

User ideal uniqueness explicitly unproven.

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
