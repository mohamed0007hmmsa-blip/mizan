# Proof certificate card — `crates/mizan-atlas-tools/src/bin/gen_code_map.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/bin/gen_code_map.rs` (796 lines, 17 functions, 0 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `3dda0aba82f893b47b1537e3c8641ae1ca53adf016c94da0585c3b4dc155f674`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Rust conversion of atlas_remote_diff, gen_code_map, code_atlas core subset; differential-tested vs Python original.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only, shared Python-semantics helpers duplicated across tool crates pending dedup.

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
