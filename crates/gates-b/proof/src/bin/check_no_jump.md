# Proof certificate card — `crates/gates-b/src/bin/check_no_jump.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/gates-b/src/bin/check_no_jump.rs` (222 lines, 2 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `gates-b`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `90093fb804135f28183948429c13325ca530d230273a9fda02801b879a3490c4`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

CLI for no-jump claim checker: corpus extract (CI) and claim check with optional passing axiom-gate report as coverage.

## Explicit gap / refutation boundary

PASS is form-complete/traced, not semantic equality of claim and evidence.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p gates-b
  cargo run --locked -p gates-b --bin check_no_jump -- extract --lean-dir lean
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
