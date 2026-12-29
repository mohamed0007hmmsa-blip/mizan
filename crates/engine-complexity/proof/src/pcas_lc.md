# Proof certificate card — `crates/engine-complexity/src/pcas_lc.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/pcas_lc.rs` (1910 lines, 57 functions, 13 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `2439486fac13dcb5fe2ff34ca4498889ae969f47589836077a300a3e9ebc77e1`

## Canonical Lean file(s)

- [`lean/SyndromeWitness.lean`](../../../../lean/SyndromeWitness.lean)
- [`lean/Identification.lean`](../../../../lean/Identification.lean)

## Capability covered

Locked confirmation/selection-bias bounds.

## Explicit gap / refutation boundary

Pre-lock grinding/external randomness not solved.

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
