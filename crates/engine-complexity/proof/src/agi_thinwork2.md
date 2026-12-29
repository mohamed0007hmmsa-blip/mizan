# Proof certificate card — `crates/engine-complexity/src/agi_thinwork2.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_thinwork2.rs` (506 lines, 10 functions, 2 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `2e75b905e7f2d5d447605b8d7b880782d74788627357a4a9665344aef8e88ebe`

## Canonical Lean file(s)

- [`lean/AgiThinwork2.lean`](../../../../lean/AgiThinwork2.lean)

## Capability covered

Root 9 re-lock of thin-reader bar after dev 500/size: thresholds 30000/90000/300000, enlarged large denominator 600, Wilson/binomial margin accounting, reusing root8 instrument/portfolio.

## Explicit gap / refutation boundary

Narrowed claim (lower large threshold) does not revive root8 claim; Lean abstract, declared charging convention, no real-model measurement in module. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
