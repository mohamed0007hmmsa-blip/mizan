# Proof certificate card — `crates/engine-complexity/src/agi_thinwork.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_thinwork.rs` (3498 lines, 63 functions, 3 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `8037e216c454148b192b15daa2f41680a13d77c0ddc183a4f089f05c5b6dd9fc`

## Canonical Lean file(s)

- [`lean/AgiThinwork.lean`](../../../../lean/AgiThinwork.lean)

## Capability covered

Root 8 minimal honest charging lower-bound model: 1/byte once + 1/number + 1/entry, no validation charged/performed, hybrid 2/3 and thin reader inside portfolio.

## Explicit gap / refutation boundary

Killed as locked: low-work large 23/400 at <=375000 vs bar 20/400 (root9 header); lower-bound model not literal/optimal work. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
