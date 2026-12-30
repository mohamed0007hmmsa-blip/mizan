# Proof certificate card — `crates/engine-complexity/src/syndrome_decoding_v9.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/syndrome_decoding_v9.rs` (2388 lines, 61 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `be2324a0c1c58d49acda9c4285511a6a67f41fbc01f21de0b47f06e4bf976b4b`

## Canonical Lean file(s)

- [`lean/SyndromeDecodingV9.lean`](../../../../lean/SyndromeDecodingV9.lean)

## Capability covered

SYND diagnostic: dense Bernoulli parity-check H, planted weight-w error, syndrome recovery, uniqueness by exact MITM count + rank, cheap attackers capped 2^18 ops, composite HS-PARITY binding.

## Explicit gap / refutation boundary

Diagnostic only, no model/CLI/headline wiring; uncapped ISD/MITM solves sizes in practice, no hardness claimed. Lean restricted model. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
