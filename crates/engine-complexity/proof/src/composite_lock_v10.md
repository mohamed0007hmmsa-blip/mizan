# Proof certificate card — `crates/engine-complexity/src/composite_lock_v10.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/composite_lock_v10.rs` (4741 lines, 107 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `1e11e6a3074acf62666d794c3e3d0c3ac5bddbfd0b825020286897db29348c9d`

## Canonical Lean file(s)

- [`lean/CompositeLockV10.lean`](../../../../lean/CompositeLockV10.lean)

## Capability covered

Difficulty v10 diagnostic circular lock: four planted layers coupled by five dense public observations, graded vector scoring, in-module exact solver battery (CDCL/XOR-SAT/CP/ILP/SMT encodings) under operation caps.

## Explicit gap / refutation boundary

Diagnostic D1 dev seeds only, no locked/held-out seed/model/CLI wiring; in-module solvers not claimed equal to Kissat/CP-SAT/Z3, lock s4 satisfaction is yellow decision. Lean restricted model. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
