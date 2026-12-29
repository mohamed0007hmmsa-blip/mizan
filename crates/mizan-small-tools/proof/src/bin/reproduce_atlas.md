# Proof certificate card — `crates/mizan-small-tools/src/bin/reproduce_atlas.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-small-tools/src/bin/reproduce_atlas.rs` (128 lines, 1 functions, 0 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-small-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `47725582f89a46c942f0a0031bb2daa457ba108233395e2871ee2ef85dde5909`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../../lean/AtlasSelfBind.lean)

## Capability covered

Small Python tools converted to Rust (next31); differential vs Python, one declared float last-digit case.

## Explicit gap / refutation boundary

No Lean model; equivalence evidence is differential testing only; Atlas self-binding in lean/AtlasSelfBind.lean is model-level fingerprint/contract/extracted-item/explanation binding only, not a Lean model of this segment's behavior and not Rust=Lean, no external anchor.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-small-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
