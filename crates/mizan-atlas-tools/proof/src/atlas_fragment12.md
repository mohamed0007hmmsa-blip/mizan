# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_fragment12.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_fragment12.rs` (5081 lines, 94 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `30165643b66ce5bbbffa9b372078e60f931d20e1aa61d8c7e12696b2c01baab9`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

Atlas-general root12 decidable-fragment F12 credit authority (mapped 2026-12-29): conjunctive credit conditions, loud unknown/out-of-fragment, credits_spent always 0, headline pass 0/11 fail 11/11 refused beside every claim.

## Explicit gap / refutation boundary

No Lean mirror claimed for this segment; executable tests/audits only, enumeration completeness not proven beyond enumerated candidates (declared in its scope string); level empirical-only, not upgraded by mapping.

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
