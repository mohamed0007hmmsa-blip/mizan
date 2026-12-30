# Proof certificate card — `crates/engine-complexity/src/complexity.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/complexity.rs` (6168 lines, 134 functions, 17 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `faff5bc0966eeffcfc7621054c8b0f2607ee347590c995746d8acab39b81a893`

## Canonical Lean file(s)

- [`lean/ComplexityMechanisms.lean`](../../../../lean/ComplexityMechanisms.lean)
- [`lean/MosaicExplosion.lean`](../../../../lean/MosaicExplosion.lean)

## Capability covered

Complexity mechanism bounds/refutations; next11 team5: hand-mutated empty semantic ideal reproduced panic in bbox via compose/nested, now typed Err in validate_semantic_tokens + degenerate bbox, regression test.

## Explicit gap / refutation boundary

Concrete mechanisms and difficulty empirical.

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
