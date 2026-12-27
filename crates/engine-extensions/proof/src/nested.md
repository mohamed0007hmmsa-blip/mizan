# Proof certificate card — `crates/engine-extensions/src/nested.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/nested.rs` (914 lines, 22 functions, 8 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `27a3bc7321c3cd1a21a6ee254677f8484b3ef46b1327c7674e2facdea0b0bfe8`

## Canonical Lean file(s)

- [`lean/NestedAttack.lean`](../../../../lean/NestedAttack.lean)
- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Nested composition uniqueness/attack separation; certificate re-checks fairness raw prompt (2026-12-21).

## Explicit gap / refutation boundary

Concrete nested generator/rendering tested; attack criteria headline=false.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
