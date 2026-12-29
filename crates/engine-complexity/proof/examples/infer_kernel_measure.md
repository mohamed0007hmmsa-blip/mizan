# Proof certificate card — `crates/engine-complexity/examples/infer_kernel_measure.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/infer_kernel_measure.rs` (173 lines, 2 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `cf45a76fd5b76d959c02c6c8f90a12fbfcebc15d7d034592cac803aecddaf8df`

## Canonical Lean file(s)

- [`lean/EmpiricalMeasure.lean`](../../../../lean/EmpiricalMeasure.lean)
- [`lean/InferKernelMeasureDirect.lean`](../../../../lean/InferKernelMeasureDirect.lean)

## Capability covered

Direct Lean mirror of argument decision (defaults 200/16, caps 100000/10000, optional exact speed third arg, zero/over-cap/bad/extra rejected), misspecified order [false,true] ([] in speed mode), supplied-row output assembly, 54-signature speed-pool candidate construction and pool plan [10000,100000,1000000] with uncompressed baseline only <=100000 (InferKernelMeasureDirect.lean 41 theorems/10 refutations, next15 team4); differential vs executed binary 14 cases (12 arg rejections + valid normal/speed small runs) all matched exit/output shape; EmpiricalMeasure.lean governing laws retained.

## Explicit gap / refutation boundary

Model != executed Rust (differential-tested, not extracted; executed Rust = Lean 0/101): infer_kernel internals (simulate_composite, standard_atoms, grammar_hypotheses, mdl_prior, KernelPosterior::new, select_kernel) downstream/supplied, Rust usize parse syntax/overflow, f64 arithmetic/formatting and wall timings differential-checked not modelled, simulation/speedup outcomes empirical not headline; binding 28/73.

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
