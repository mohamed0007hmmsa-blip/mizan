# Proof certificate card — `crates/engine-audit/src/tost.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/tost.rs` (670 lines, 23 functions, 11 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `508f39290127a65f81c051a41ee8dc2768050bb7fcf2e82de2d5c1a919f01413`

## Canonical Lean file(s)

- [`lean/Tost.lean`](../../../../lean/Tost.lean)

## Capability covered

TOST equivalence diagnostic: three-way verdict, t quantiles alpha in {0.10,0.05,0.01}, delta+alpha required no defaults, headline gate closed undischarged premise, differential vs scipy 20000 verdict cases 0 mismatches (next7 team3).

## Explicit gap / refutation boundary

Model != executed Rust: differential-tested not extracted; sampling bound rests on t pivot + sealed sim; delta judgement no default; no call sites wired.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit tost
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
