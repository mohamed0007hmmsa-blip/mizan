# Proof certificate card — `crates/engine-audit/src/cluster.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/cluster.rs` (566 lines, 19 functions, 12 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `5ac2f5ae384c76f4fdf368d497c465936a79f24ecda8d8838d4597c479f2bd4a`

## Canonical Lean file(s)

- [`lean/ClusterRobust.lean`](../../../../lean/ClusterRobust.lean)
- [`lean/ClusterDirect.lean`](../../../../lean/ClusterDirect.lean)

## Capability covered

Direct Lean mirror of every public item (ClusterDirect.lean, 29 theorems, 5 refute_*): ClusterPremise/as_str, ClusterCount, ClusterReport exact-Rat fields (SEs squared, interval as function of SE), t_crit_975 table df<=30 + Cornish-Fisher expansion, design_effect clamp, effective_n refusal, headline_eligible gate, cluster_report ANOVA ICC(1,1)/m0/DEFF/n_eff/sandwich; plus ClusterRobust.lean equicorrelation/DEFF algebra (32 theorems, 7 refutations); differential vs executed Rust 8118 cases / 168806 fields 0 diffs (next7 team4).

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; f64 modelled as exact Rat (rounding + non-finite guards differential-checked), sqrt boundary (SEs/width squared, interval given SE), t table/expansion mirrored as values not proven equal to true Student-t quantiles; validity conditional on cluster premises (right unit, independent clusters, no global shock) declared not discharged in replay, diagnostic-only, headline gate closed; no family's actual rho proven; no sculpting leaf discharged (binding stays 28/73).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit cluster
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_organization
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
