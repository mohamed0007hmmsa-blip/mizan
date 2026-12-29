# Proof certificate card — `crates/engine-complexity/src/levels.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/levels.rs` (382 lines, 14 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `e72eadeebbb2f4217df3b1758709759da27e0c162f7bed8eca40741ed5a1c60e`

## Canonical Lean file(s)

- [`lean/InferenceLevelsFortify.lean`](../../../../lean/InferenceLevelsFortify.lean)
- [`lean/AdaptiveDifficulty.lean`](../../../../lean/AdaptiveDifficulty.lean)
- [`lean/LevelsDirect.lean`](../../../../lean/LevelsDirect.lean)

## Capability covered

Direct step-for-step model in LevelsDirect.lean (band caps/specs, difficulty_band zero-dim fail-closed + saturating cells, level_from_bands corrupt band/verdict skipping, level_report zero-grid filter, LevelReport JSON, ladder_tasks_with clamp/seed derivation via PyRngDirect/error propagation/dims check); verdict f64 modelled by complete decision class.

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differentially tested, not extracted; generate_task/fresh_seed internals are the generator/entropy parameters (drawing.rs stays partial), randrange fuel exhaustion unreachable at modelled fuel.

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
