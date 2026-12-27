# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_gate.rs` (1024 lines, 25 functions, 6 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `bc0898642666ff423a84d7fdb8aac5c0718d48aa9b8139615d8d8606471dad48`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Atlas registration-gate decision layer (v3 mandatory layers plus v4 exact-default, orphan, autoParam-elaboration and sorry-atom residuals, fail-closed on missing or malformed evidence) and triple-binding self-registry with no Atlas exemption; planted gate and registry attacks refused in inline tests.

## Explicit gap / refutation boundary

Decision and registry layer only: no Lean execution, sandboxed compile/checker/kernel-recheck runner and checker build not wired in product, honest cost on real segments unmeasured, registry root anchor outside the registry still pending; no Lean theorem claim for this segment.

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
