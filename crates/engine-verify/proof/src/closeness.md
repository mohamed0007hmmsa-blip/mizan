# Proof certificate card — `crates/engine-verify/src/closeness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/closeness.rs` (609 lines, 40 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-verify`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `d038afcb688cfc1f75fe4e100e66f8061c9e22a39eb61cf2bf349f5e22b36041`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Closeness vector: verdict+raw+filled F1+precision/recall+9 named baselines+gains+trivial-saturation flag; empty candidate F1=0 on any filled ideal; no raw-only entry point.

## Explicit gap / refutation boundary

No Lean mirror yet; oracle baselines are declared, gain over strongest is not a fair-competitor win.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-verify
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
