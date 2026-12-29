# Proof certificate card — `crates/engine-complexity/src/exact_cover_planning.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/exact_cover_planning.rs` (1581 lines, 44 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `9366366b79b308a38668abc9465e18cab2c59ce9d2fd50231c1b1b080baad615`

## Canonical Lean file(s)

- [`lean/ExactCoverPlanning.lean`](../../../../lean/ExactCoverPlanning.lean)

## Capability covered

EC-PLANT diagnostic: planted exact cover, K tiles of 4 cells in 8K pool, each cell in exactly 8 tiles, uniqueness by DLX count cap 2 with independent verifier recount, cheap/quietness measurement.

## Explicit gap / refutation boundary

Diagnostic only; distribution conditional on uniqueness rejection (declared), effective branching measured not claimed >=8. Lean restricted companion, exact counting done in Rust. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
