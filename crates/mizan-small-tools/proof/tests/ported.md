# Proof certificate card — `crates/mizan-small-tools/tests/ported.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-small-tools/tests/ported.rs` (995 lines, 38 functions, 30 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-small-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `6972ac99ef7ae1529db327390d99610098eb3fe18691bba6cc23e665395a874f`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Small Python tools converted to Rust (next31); differential vs Python, one declared float last-digit case.

## Explicit gap / refutation boundary

Tests only; no Lean model, equivalence evidence is differential testing vs Python (one declared float last-digit case). A test file is empirical evidence, not an interface/boundary segment.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-small-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
