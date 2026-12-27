# Proof certificate card — `crates/engine-text/src/dsl.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/dsl.rs` (2650 lines, 56 functions, 7 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `c92ed26989545bd23a4ab4deb56cd08dc8d7a347da0cb26029ae7f12d070b351`

## Canonical Lean file(s)

- [`lean/DescriptionDSL.lean`](../../../../lean/DescriptionDSL.lean)

## Capability covered

Description language semantics/optimality boundary.

## Explicit gap / refutation boundary

Parser/renderer Rust behavior tested.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
