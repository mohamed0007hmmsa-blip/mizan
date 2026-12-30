# Proof certificate card — `crates/engine-complexity/src/mq_hfe_v13.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/mq_hfe_v13.rs` (3108 lines, 88 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `0126c6d941eac3e72461cac9019e92e842fea3dc4133e7615e69863b586329cd`

## Canonical Lean file(s)

- [`lean/MqHfeV13.lean`](../../../../lean/MqHfeV13.lean)

## Capability covered

Difficulty v13 diagnostic: general HFE centre (16 quadratic terms, degree 65) with affine transforms, folded diagonal, uniqueness by root-counting gcd.

## Explicit gap / refutation boundary

Diagnostic only, dev secret declared in code, locked seeds untouched by dev gate; Lean restricted model (n-var interpolation checked in Rust). No model/GI/crypto claim. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
