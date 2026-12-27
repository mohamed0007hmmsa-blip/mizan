# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_modes.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_modes.rs` (3165 lines, 75 functions, 0 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `ade066c179b7d2fc02e9db5fd03011fc31ba33acd8a3fe486cf7b68d013317d8`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Atlas graph builder, impact and modes converted to Rust (next31); differential vs Python 68/68 + 1047/1047.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
