# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_impact.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_impact.rs` (323 lines, 8 functions, 0 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `dcec4300e1901f3e945d1119747493fe050330d68822e323288a5c8d7bb11b22`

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
