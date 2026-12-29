# Proof certificate card — `crates/engine-audit/src/anticheat_gate/registry.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/anticheat_gate/registry.rs` (626 lines, 0 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `dad010b4f0fd2e0831d42572b262a9b6ccb46712cd6d6526d3eff1141f28d7e5`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Current anti-cheat registry evidence (2026-12-25 counts/sources, unknown stays unknown: cost-ratio unmeasured 11/11, seen-set baselines absent, product_size false everywhere, mosaic honest/cert missing). CURRENT_REGISTRY is now a pub static (pointer identity for source binding across crates), entries/evidence unchanged.

## Explicit gap / refutation boundary

No Lean mirror; data segment only, checker logic lives in anticheat_gate.rs/headline.rs. Registry alone evaluates 0/11 PASS, 10/11 FAIL, 1/11 UNKNOWN; with the branch-validity leg every branch refuses (headline 0/11, refused).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
