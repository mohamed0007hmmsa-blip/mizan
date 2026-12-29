# Proof certificate card — `crates/engine-complexity/src/agi_graded.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_graded.rs` (759 lines, 20 functions, 4 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `8195706d2e02e3a9d572648ceb767e293528a28ce9d3060a7425118b1b502eff`

## Canonical Lean file(s)

- [`lean/AgiGraded.lean`](../../../../lean/AgiGraded.lean)

## Capability covered

Graded root: success-vs-search-budget curve over composite tasks, beam search on greedy stage, cumulative nested budget and plain-beam modes, threshold capability estimate.

## Explicit gap / refutation boundary

Greedy-stage correctness only, final-answer not monotone; Lean refutes unconditional necessity/sufficiency/posterior and plain-beam monotonicity. Diagnostic, wiring incomplete per family pattern. Headline refused (memorization ruler pass 0/11, fail 11/11); .

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
