# Proof certificate card — `crates/engine-text/src/description.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/description.rs` (1260 lines, 18 functions, 4 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `034a2915f122e33e6dfc3c51f67e358cc9b5aab0aa7f4aac86f24accdb6ea7c8`

## Canonical Lean file(s)

- [`lean/DescriptionEconomy.lean`](../../../../lean/DescriptionEconomy.lean)
- [`lean/DescriptionDSL.lean`](../../../../lean/DescriptionDSL.lean)

## Capability covered

Economy bounds within declared description space.

## Explicit gap / refutation boundary

No absolute shortest-description proof.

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
