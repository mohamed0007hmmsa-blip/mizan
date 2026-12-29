# Proof certificate card — `crates/mizan-tools-shared/src/pytext.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-tools-shared/src/pytext.rs` (806 lines, 55 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-tools-shared`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `d29e3e7ed320d229ef129d12d14046b9c0f52f18294f41d99cff000b78195026`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Shared tool helpers unified (next31 dedup); differential 8055/8055 vs five crate copies.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-tools-shared
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
