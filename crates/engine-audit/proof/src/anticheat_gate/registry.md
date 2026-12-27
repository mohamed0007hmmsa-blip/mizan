# Proof certificate card — `crates/engine-audit/src/anticheat_gate/registry.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/anticheat_gate/registry.rs` (623 lines, 0 functions, 0 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `867fbdbc3db4d693f538b31f813404be3941e9b3469af5b1c47cdecb0c1d3069`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Current anticheat registry evidence, unknown=unknown.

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
