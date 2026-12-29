# Proof certificate card — `crates/engine-complexity/src/shortcut_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/shortcut_gate.rs` (3211 lines, 98 functions, 18 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `7105fba17a31cef4c4f1327e08b890857fd9779c7498e7e3b332b5059ca2de6e`

## Canonical Lean file(s)

- [`lean/AuditConditional.lean`](../../../../lean/AuditConditional.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/GateDirect.lean`](../../../../lean/GateDirect.lean)

## Capability covered

Audit/admission conditional bounds; uniqueness re-proof at admission (2026-12-21 audit). Direct-decision note (2026-12-23): gate_task decision/assembly, best-baseline tie-to-last, no-rule quota=no-data and gate_batch aggregation are step-for-step modelled in lean/GateDirect.lean and differentially matched vs executed Rust (364 tasks, 2 accepted, 55 batches, team-B harness 4,386/4,386); stays partial-model because the 13 drawing generators/gateable and prove_unique search are outside the model, f64 compared as exact fractions, NaN batch-mean poisoning documented (0 cases in sample).

## Explicit gap / refutation boundary

Named baselines only; unknown shortcuts empirical.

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
