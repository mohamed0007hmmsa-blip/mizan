# Proof certificate card — `crates/engine-complexity/src/complexity.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/complexity.rs` (6169 lines, 134 functions, 17 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `f10e191046f41b092ed1d61e83120b864de27ae3ffa86dbe45957477575ef005`

## Canonical Lean file(s)

- [`lean/ComplexityMechanisms.lean`](../../../../lean/ComplexityMechanisms.lean)
- [`lean/MosaicExplosion.lean`](../../../../lean/MosaicExplosion.lean)

## Capability covered

Complexity mechanism bounds/refutations; next11 team5: hand-mutated empty semantic ideal reproduced panic in bbox via compose/nested, now typed Err in validate_semantic_tokens + degenerate bbox, regression test.

## Explicit gap / refutation boundary

Concrete mechanisms and difficulty empirical.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
