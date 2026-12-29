# Proof certificate card — `crates/engine-uniqueness/src/lib.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/lib.rs` (24 lines, 0 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `c74445076aa92e8c4d58c9608c542505b586b5e5a5ae7849ee4fa45b5793d68b`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Crate boundary/responsibility documentation; no independent theorem.

## Explicit gap / refutation boundary

Modules below carry their own cards; facade types remain forgeable plain data.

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
