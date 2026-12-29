# Proof certificate card — `crates/engine-complexity/src/agi_coupled5.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_coupled5.rs` (3480 lines, 78 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `82ff32189b1869f337a09afba03861abf8b6cd86925d2ba989506401c5fa69df`

## Canonical Lean file(s)

- [`lean/AgiCoupled5.lean`](../../../../lean/AgiCoupled5.lean)

## Capability covered

Root 14 coupled v5: large 1 revealed cell x 8 examples, seed-block variance check pre-lock, blind >=100/size, retaining leak gate/4 branches/4 checksums/shares/twin and exact-solver portfolio.

## Explicit gap / refutation boundary

Latest coupled root; Lean proves abstract/design properties only, not Rust equivalence or hardness vs undeclared solvers; capability/AGI inference definition-relative, real-model unmeasured in module. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
