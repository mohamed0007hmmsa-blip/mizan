# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_repair.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_repair.rs` (651 lines, 20 functions, 0 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `a9ff942d545b0e57882dadbe6c5c6fb6fe86d10ad45fd081dd04ffe4f716be66`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Atlas repair closures library: gate intersection, trust/tier re-derivation, calibrated trust display, strict schema, semantic identity, freshness ledger.

## Explicit gap / refutation boundary

Library not yet wired into code_atlas segment verification; signed intent/anchor/governance not integrated; trust constants unmeasured on real segments.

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
