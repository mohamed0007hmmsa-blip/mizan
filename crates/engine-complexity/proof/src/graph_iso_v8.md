# Proof certificate card — `crates/engine-complexity/src/graph_iso_v8.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/graph_iso_v8.rs` (2695 lines, 63 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `9c3379af0f3632eca750af674a2326fde90a499833721ac62786385efdf37a7d`

## Canonical Lean file(s)

- [`lean/GraphIsoV8.lean`](../../../../lean/GraphIsoV8.lean)

## Capability covered

GRAPH-ISO diagnostic: 6-regular circulant base + degree-preserving switchings, planted relabelling, unique isomorphism required, composite cell binding permutation to HS-PARITY n=24.

## Explicit gap / refutation boundary

Diagnostic only; exact VF2/nauty/SAT solves these sizes, GI quasi-polynomial, no computational hardness claimed. Lean restricted model. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
