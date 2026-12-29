# Proof certificate card — `crates/engine-complexity/src/lib.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/lib.rs` (84 lines, 0 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `9065b3936a87cf375d9e06b0735683fc370ba56f8c0fd5e2007e3e0173b92089`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Crate boundary/responsibility documentation for 46 public modules (adaptive/adversarial, agi_* difficulty-asymmetry family, bayes_select/infer_select/infer_kernel/hybrid_deviation diagnostic-only behind kill gates, complexity/held_out/inference/levels/diversity/planning, shortcut_gate, syndrome/dual/unified witness, pcas_lc, manual_tests never headline, etc.); no independent theorem. Card's '20 public modules' is stale.

## Explicit gap / refutation boundary

Modules below carry their own cards; facade types remain forgeable plain data. Note the source header itself is stale: it says '36 public modules' while 46 pub mod declarations exist.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
