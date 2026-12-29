# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_cli.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_cli.rs` (162 lines, 9 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `e68275b83847facad9ef992ecd832649cfca05b8426890f5bc6b2dc95a2914e8`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

Atlas CLI regression tests (6) for the 2026-12-26 wiring fixes (int options, fuzz defaults, query+write, bare report, baseline count, empty dimensions).

## Explicit gap / refutation boundary

No Lean model; executable tests/differential evidence only, correspondence not extracted; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
