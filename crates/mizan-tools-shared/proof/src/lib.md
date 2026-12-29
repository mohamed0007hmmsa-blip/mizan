# Proof certificate card — `crates/mizan-tools-shared/src/lib.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-tools-shared/src/lib.rs` (753 lines, 64 functions, 12 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-tools-shared`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `89041b0c84e76fe5860745acf84dcb3fc8ebb27eaa0569d85e7d1f4e856ecc53`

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
