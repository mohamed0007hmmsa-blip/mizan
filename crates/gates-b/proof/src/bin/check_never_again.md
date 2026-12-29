# Proof certificate card — `crates/gates-b/src/bin/check_never_again.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/gates-b/src/bin/check_never_again.rs` (134 lines, 1 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `gates-b`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `0de0db813f7afebe94233ea46e9f1ea69ac0c583c4b63fae992585ba41dd5ca5`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

CLI for never-again registry validation, claim-line form, and headline fail-closed check; wired in CI traceability job 2026-12-26.

## Explicit gap / refutation boundary

Validates registry structure/claim form, not that each registered gate catches its class in product.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p gates-b
  cargo run --locked -p gates-b --bin check_never_again
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
