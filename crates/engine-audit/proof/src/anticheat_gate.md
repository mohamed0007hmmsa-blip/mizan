# Proof certificate card — `crates/engine-audit/src/anticheat_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/anticheat_gate.rs` (1556 lines, 36 functions, 15 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `b8edba0b91b1b5d41ac7dd745d5e68501266133bba63caab575e8b856c2e7af2`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Anticheat issuance gate + memorization bar checker; headline refused unless measured ceilings/theorems and bar pillars pass.

## Explicit gap / refutation boundary

No Lean mirror yet; executable tests + measured remeasurement only, headline diagnostic/refused per anticheat gate.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
