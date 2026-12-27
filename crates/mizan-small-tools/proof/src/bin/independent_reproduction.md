# Proof certificate card — `crates/mizan-small-tools/src/bin/independent_reproduction.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-small-tools/src/bin/independent_reproduction.rs` (52 lines, 1 functions, 0 inline tests at snapshot)
- **Crate:** `mizan-small-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `83d40db690a7d3e4f984fd8e690910407c19c7143dfe557c6cd16f3703f701b5`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Small Python tools converted to Rust (next31); differential vs Python, one declared float last-digit case.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
