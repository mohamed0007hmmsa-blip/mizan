# Proof certificate card — `crates/engine-extensions/src/relational.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/relational.rs` (4014 lines, 81 functions, 26 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `7ee217ce1aec87d2bfab5384891295ef146753b7a4aa3da2d827b25342f9813c`

## Canonical Lean file(s)

- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Relational certificate, colour/shape interlock, attack separation; certificate re-checks fairness raw prompt (2026-12-21).

## Explicit gap / refutation boundary

Concrete generator distribution/difficulty empirical.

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
