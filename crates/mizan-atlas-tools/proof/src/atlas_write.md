# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_write.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_write.rs` (1740 lines, 55 functions, 4 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `4ebf154d65d17bdf49f445f0ed6a2de7c11d630295b682583329d1bb9d16f245`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Atlas write/cache/fuzz-execution/SCIP modes converted from Python, differential 283/283 exact (next32).

## Explicit gap / refutation boundary

Interface-only: no Lean model; bin wiring integrated next32; foreign-root fingerprint frame not Python-interchangeable.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
