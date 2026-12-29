# Proof certificate card — `crates/engine-verify/tests/proptest_scoring.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/tests/proptest_scoring.rs` (1318 lines, 26 functions, 14 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-verify`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `f132f1ae9047f536e9992c088600cc65322705c78f75ccd9cead1e0d4c0146b6`

## Canonical Lean file(s)

- [`lean/ScoringFortify2.lean`](../../../../lean/ScoringFortify2.lean)

## Capability covered

Governing scoring laws model-proven in Lean (validate consistency contract, exact-ideal characterisation, penalty non-negativity/monotonicity, NON_IDEAL_CAP reservation, closeness verdict dominance, saturating cast; 6 refutations); property tests sample the executed Rust against them.

## Explicit gap / refutation boundary

Executed Rust not proven equal to the Lean model; f64 rounding/overflow and JSON parsing not modelled; property tests sample, they do not prove the whole program.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-verify
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
