# Proof certificate card — `crates/engine-extensions/src/lang_v4.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/lang_v4.rs` (2287 lines, 71 functions, 4 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `9e70c5819c9e7fc822665d87b9addfa8776def2602d7aea4aebcd4bb8d99605b`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Language v4 diagnostic branches, fresh lexicon, composed ops, narrowed claim.

## Explicit gap / refutation boundary

No Lean mirror yet; executable tests + measured remeasurement only, headline diagnostic/refused per anticheat gate.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
