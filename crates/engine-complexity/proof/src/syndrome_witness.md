# Proof certificate card — `crates/engine-complexity/src/syndrome_witness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/syndrome_witness.rs` (1888 lines, 72 functions, 18 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `f2f088fb161195fcb1d11c15bb72c3b5bc55948d6f4f60795991455781811406`

## Canonical Lean file(s)

- [`lean/SyndromeWitness.lean`](../../../../lean/SyndromeWitness.lean)

## Capability covered

Triangular uniqueness and syndrome decoding radius.

## Explicit gap / refutation boundary

Lean Int vs Rust prime field; presentation difficulty empirical.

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
