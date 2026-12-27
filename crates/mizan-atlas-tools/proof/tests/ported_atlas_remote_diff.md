# Proof certificate card — `crates/mizan-atlas-tools/tests/ported_atlas_remote_diff.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/ported_atlas_remote_diff.rs` (469 lines, 20 functions, 9 inline tests at snapshot)
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `048626f415014c3442399e478d4e3865c5030b1b887d5a2f6f734953e0683464`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Ported atlas_remote_diff tests (9) from archived test_atlas_remote_diff.py, black-box CLI with fake connector.

## Explicit gap / refutation boundary

No Lean model; executable tests/differential evidence only, correspondence not extracted.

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
