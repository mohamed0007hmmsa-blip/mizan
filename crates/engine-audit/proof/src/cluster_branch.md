# Proof certificate card — `crates/engine-audit/src/cluster_branch.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/cluster_branch.rs` (596 lines, 12 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `8052961e5fd667fa8138db7ad5d0ee43b9be8add65bea0c1689fd01368ab5f1b`

## Canonical Lean file(s)

- [`lean/ClusterBranch.lean`](../../../../lean/ClusterBranch.lean)
- [`lean/ClusterDirect.lean`](../../../../lean/ClusterDirect.lean)
- [`lean/ClusterBranchDirect.lean`](../../../../lean/ClusterBranchDirect.lean)

## Capability covered

Per-branch rho/DEFF/n_eff/SE beside uniform pooled correction; combined task-weighted rate with sandwich variance and Satterthwaite t interval; branch with <2 clusters yields combined=None (no rho=0 repair); differential vs uniform always emitted; ClusterBranch.lean 20 theorems/4 refutations (next8 team2, sealed sim S1-S6); ClusterBranchDirect.lean 21 theorems direct mirror every public item over exact Rat, differential 3034 cases/182844 assertions 0 failures (next9 team3).

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested not extracted; f64 modelled exact Rat, df-floor boundary 5/3034 exact-integer df_sat where Rust f64 floors one lower (named, checked); sqrt/t-quantile boundary; branch independence declared not discharged, diagnostic-only headline closed; no sculpting leaf discharged (binding 28/73).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit cluster_branch
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
