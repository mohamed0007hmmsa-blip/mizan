# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_repair.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_repair.rs` (323 lines, 15 functions, 12 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `538cff18ae7e2863f573f43d706ac0542a2c7fdf15b273fb09188566c6c6d838`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Planted-fault tests for Atlas repair closures (fabrication, tier inversion, banned labels, duplicate keys, saturation).

## Explicit gap / refutation boundary

Tests only; no theorem claim.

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
