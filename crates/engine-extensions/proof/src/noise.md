# Proof certificate card — `crates/engine-extensions/src/noise.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/noise.rs` (1037 lines, 32 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `6b5c4ac9d30ad58fdafc921d5704a23a3d9e6381ae6edf1fb3acdd33f22b7f28`

## Canonical Lean file(s)

- [`lean/NoiseChannel.lean`](../../../../lean/NoiseChannel.lean)

## Capability covered

Noise encoding positional decoding.

## Explicit gap / refutation boundary

Concrete alphabets/separators and empty-measurement cases tested.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
