# Proof certificate card — `crates/engine-complexity/src/mq_hfe_v12.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/mq_hfe_v12.rs` (1721 lines, 50 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `24be7289ac925f5c157450021c9ba15653fe024dfa12bb22055f225d6fcfddb0`

## Canonical Lean file(s)

- [`lean/MqHfeV12.lean`](../../../../lean/MqHfeV12.lean)

## Capability covered

MQ monomial trapdoor diagnostic: GF(2^n) centre X^(2^a+1), secret linear S,T, public cross-only quadratic system, private certificate bundle, D0 structural check before any battery.

## Explicit gap / refutation boundary

Declared structural defect: cross-only Q != P, planted x0 generally does not satisfy public equations; implements lock literally, stops before battery if D0 fails. Diagnostic, no model/GI/difficulty claim. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
