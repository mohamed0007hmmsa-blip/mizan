# Proof certificate card — `crates/engine-text/src/textgen.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/textgen.rs` (1284 lines, 36 functions, 6 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `501773034cb78e2e24ae18203a625f6af56aaf7331d3500c72d264e1010f3b33`

## Canonical Lean file(s)

- [`lean/EngineVerification.lean`](../../../../lean/EngineVerification.lean)
- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)

## Capability covered

Prompt encoding/injectivity premises.

## Explicit gap / refutation boundary

English meaning and exact rendering tested, not proven.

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
