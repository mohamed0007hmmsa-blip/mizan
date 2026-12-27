# Proof certificate card — `crates/gates-b/tests/never_again_no_jump.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/gates-b/tests/never_again_no_jump.rs` (318 lines, 14 functions, 8 inline tests at snapshot)
- **Crate:** `gates-b`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `9bd1eab5c13f5abb25f5e1380e301e62d1c5ea584a16a2204095acf3da62e0c0`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Planted-fault tests for never-again registry and no-jump checker (mutation classes, claim-line form, headline refusal).

## Explicit gap / refutation boundary

Tests only; no theorem claim.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p gates-b
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
