# Proof certificate card — `crates/engine-complexity/examples/infer_sim.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/examples/infer_sim.rs` (71 lines, 2 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `5764175245895b64103c455ce91157b802d03e71aed346ca406d8c887f5ace08`

## Canonical Lean file(s)

- [`lean/EmpiricalMeasure.lean`](../../../../lean/EmpiricalMeasure.lean)
- [`lean/InferSimDirect.lean`](../../../../lean/InferSimDirect.lean)

## Capability covered

Direct Lean mirror of argument decision (defaults 200/16, caps 100000/10000, zero/bad/extra rejected), fixed 4-scenario order and supplied-row output assembly (InferSimDirect.lean 23 theorems/6 refutations, next11 team3); differential vs executed binary 11 arg cases (valid, zero, over-cap, bad, extra, negative, +5, overflow) all matched exit/output; EmpiricalMeasure.lean governing laws retained.

## Explicit gap / refutation boundary

Model != executed Rust (differential-tested, not extracted; executed Rust = Lean 0/101): simulate_strategies internals in infer_select.rs (partial-model) supplied as rows, Rust usize parse syntax/overflow and {:.2} f64 formatting differential-checked not modelled, simulation outcomes empirical not headline; binding 28/73.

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
