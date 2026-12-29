# Proof certificate card — `crates/engine-complexity/src/agi_coupled2.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_coupled2.rs` (3235 lines, 74 functions, 3 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `bedfe30e73dc9d6bf7006be452ca8ba966de3210c95a4a56c0f93a80e096e42d`

## Canonical Lean file(s)

- [`lean/AgiCoupled2.lean`](../../../../lean/AgiCoupled2.lean)

## Capability covered

Root 11 coupled v2: stronger hiding (2 revealed cells/example, more examples) and dependency-cone/random-restart exact solvers inside declared portfolio.

## Explicit gap / refutation boundary

Superseded/killed as locked (medium low-work tail, see v3 header); Lean abstract only, no Rust equivalence, no real-model claim. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
