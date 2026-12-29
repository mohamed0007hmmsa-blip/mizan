# Proof certificate card — `crates/engine-text/src/axes.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/axes.rs` (4436 lines, 108 functions, 14 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `83129761203de0a3b7ab32d80c475672e76d245278d1a408b5bea58d846b9182`

## Canonical Lean file(s)

- [`lean/AxesCardinality.lean`](../../../../lean/AxesCardinality.lean)
- [`lean/SeedCoverage.lean`](../../../../lean/SeedCoverage.lean)

## Capability covered

Orthogonal axes multiply; coverage.

## Explicit gap / refutation boundary

Concrete axis feasibility/rendering tested.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
