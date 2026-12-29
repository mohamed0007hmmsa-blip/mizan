# Proof certificate card — `crates/engine-complexity/src/infer_kernel.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/infer_kernel.rs` (2032 lines, 56 functions, 14 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `08a7bc19a5155516668b5026e0a192c9d746bdd975c67b70937cba4848650362`

## Canonical Lean file(s)

- [`lean/InferKernel.lean`](../../../../lean/InferKernel.lean)
- [`lean/RowMerge.lean`](../../../../lean/RowMerge.lean)

## Capability covered

Compositional program-hypothesis inference over generalized load atoms with MDL prior, jointly scored intervention twins, EPIG-style targeted value, and exact canonical-key row merging preserving argmax and tie-break, twin-scoped classes keeping two representatives so same-class pairs survive (Lean InferKernel + RowMerge; canonical key sufficient not necessary, near-identical rows and different cost/risk never merge).

## Explicit gap / refutation boundary

Diagnostic-only behind kill gate, not enabled: synthetic matched gain 504/1000 vs single-only 356/1000 exact located, misspecified held-out log-loss worse than single-only for grammar greedy (0.6095 vs 0.6014), law-ensemble robustness refuted 2026-12-21 (misspec log-loss 0.5548 vs single 0.5393); atom validity/calibration empirical, float canonical-key implication and Rust-Lean correspondence tested not proven, speedup ratios measured and pool-dependent.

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
