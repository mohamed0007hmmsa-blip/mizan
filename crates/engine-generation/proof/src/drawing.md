# Proof certificate card — `crates/engine-generation/src/drawing.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-generation/src/drawing.rs` (4742 lines, 87 functions, 16 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-generation`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `1b3b1c1046a3a5a0e3466d923948ad9c444594c93165fe87c0c38512f458c6ea`

## Canonical Lean file(s)

- [`lean/Propagation.lean`](../../../../lean/Propagation.lean)
- [`lean/DiverseGeneration.lean`](../../../../lean/DiverseGeneration.lean)
- [`lean/SeedDistinctness.lean`](../../../../lean/SeedDistinctness.lean)
- [`lean/UnboundedEngine.lean`](../../../../lean/UnboundedEngine.lean)

## Capability covered

Witness/propagation issuance and distinctness models; 2026-12-29 P3: propagation saturation AtomicU64 counter + getter, one increment per exhausted generate_propagation_task call, per-call scope documented, test observes increment.

## Explicit gap / refutation boundary

Legacy path, RNG order, distribution and difficulty empirical; saturation counter is diagnostic only, level unchanged partial-model at 2026-12-29 re-read.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-generation
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
