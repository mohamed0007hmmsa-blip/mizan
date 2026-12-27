# Proof certificate card — `crates/mizan-tools-shared/src/regex/mod.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-tools-shared/src/regex/mod.rs` (1216 lines, 44 functions, 0 inline tests at snapshot)
- **Crate:** `mizan-tools-shared`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `d97f1866442e6465be4fd77a9eb69c70c016db3f1fe40a686bd2341a880c4a58`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Shared tool helpers unified (next31 dedup); differential 8055/8055 vs five crate copies.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
