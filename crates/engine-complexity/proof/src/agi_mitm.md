# Proof certificate card — `crates/engine-complexity/src/agi_mitm.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_mitm.rs` (2657 lines, 51 functions, 4 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `f1866090cc075317cf83f432725bce76fd752d2b249c9a22e3ea6fc2845a563c`

## Canonical Lean file(s)

- [`lean/AgiMitm.lean`](../../../../lean/AgiMitm.lean)

## Capability covered

Root 6 re-price: composite portfolio including MITM/streaming/skip-decode/dense+sparse+backward DP/beam/lookahead/schema, all charged full work incl. candidate init and header numbers.

## Explicit gap / refutation boundary

Superseded by parsework (parsing uncharged, hybrid outside ~15% cheaper); declared work model not CPU, Lean abstract. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
