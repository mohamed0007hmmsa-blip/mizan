# Proof certificate card — `crates/gates-b/src/never_again.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/gates-b/src/never_again.rs` (826 lines, 24 functions, 3 inline tests at snapshot)
- **Crate:** `gates-b`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `658554bf5ca6d75667bd1cf7a29affbcc4091a860986803000d33565d17a671c`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Never-again registry gates: fail-closed validation, canonical denominators, inseparable claim lines, headline AND composition.

## Explicit gap / refutation boundary

Registry completeness for undiscovered classes not proven; planted-fault tests only.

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
