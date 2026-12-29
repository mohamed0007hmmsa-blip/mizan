# Proof certificate card — `crates/engine-cli/src/analysis.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/analysis.rs` (2338 lines, 77 functions, 31 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `b3d02c6ad288bc83e890b5ba1ac88453a1d290465cfb2b8bc9dea03279302cde`

## Canonical Lean file(s)

- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)
- [`lean/Fluctuation.lean`](../../../../lean/Fluctuation.lean)
- [`lean/CoverageIntervals.lean`](../../../../lean/CoverageIntervals.lean)
- [`lean/EProcess.lean`](../../../../lean/EProcess.lean)
- [`lean/ClusterRobust.lean`](../../../../lean/ClusterRobust.lean)
- [`lean/ClusterBranch.lean`](../../../../lean/ClusterBranch.lean)

## Capability covered

Wilson/Hoeffding/empirical-Bernstein intervals (coverage conditional on declared tail+independence premise)/anytime-valid e-process + e-BH reporting beside intervals (diagnostic-only, headline gate closed until per-stream premise discharged)/Pareto/bands/fluctuation models; per-branch cluster rho/DEFF/n_eff/SE beside uniform pooled correction (cluster_by_branch, diagnostic-only, headline gate closed, next8 team2).

## Explicit gap / refutation boundary

Descriptive analysis, not construct validity; interval coverage conditional on declared premise, dependence/adaptive refuted; e-values conditional on per-stream factor premise declared not discharged in replay, so no headline gating.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
