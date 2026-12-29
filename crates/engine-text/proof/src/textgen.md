# Proof certificate card — `crates/engine-text/src/textgen.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/textgen.rs` (1288 lines, 36 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `9984048b9ee57c0f9747e1f57e59eca0c2607acc7337d03bcf8d7a9cd70300f7`

## Canonical Lean file(s)

- [`lean/EngineVerification.lean`](../../../../lean/EngineVerification.lean)
- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)

## Capability covered

Prompt encoding/injectivity premises.

## Explicit gap / refutation boundary

English meaning and exact rendering tested, not proven.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
