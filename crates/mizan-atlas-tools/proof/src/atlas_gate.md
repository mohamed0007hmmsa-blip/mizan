# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_gate.rs` (1024 lines, 25 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `bc0898642666ff423a84d7fdb8aac5c0718d48aa9b8139615d8d8606471dad48`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

Atlas registration-gate decision layer (v3 mandatory layers plus v4 exact-default, orphan, autoParam-elaboration and sorry-atom residuals, fail-closed on missing or malformed evidence) and triple-binding self-registry with no Atlas exemption; planted gate and registry attacks refused in inline tests.

## Explicit gap / refutation boundary

Decision and registry layer only: no Lean execution, sandboxed compile/checker/kernel-recheck runner and checker build not wired in product, honest cost on real segments unmeasured, registry root anchor outside the registry still pending; no Lean theorem claim for this segment; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor.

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
