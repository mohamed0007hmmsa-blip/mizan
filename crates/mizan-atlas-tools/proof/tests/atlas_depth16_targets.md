# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_depth16_targets.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_depth16_targets.rs` (83 lines, 3 functions, 3 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `4998d567cf82103c2cf8f786b161e441e4bf5a13eea23f86ffe158882dcd3eea`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Co-authored targeted tests rung atlasdepth16 (mapped 2026-12-29): one direct-call test per selected uncovered target with concrete expected literal; header records B3 fails honestly, nothing counted progress.

## Explicit gap / refutation boundary

Tests only; no theorem claim; selection pool supplied 3 targets against 68 required per header.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
