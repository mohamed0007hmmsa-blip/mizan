# Proof certificate card — `crates/engine-rules/src/rules.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-rules/src/rules.rs` (2974 lines, 68 functions, 10 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-rules`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `3187976c7d965f1577395d7fc0dcf20f77ca8cc15d7908de3ab2fce8e3241503`

## Canonical Lean file(s)

- [`lean/Propagation.lean`](../../../../lean/Propagation.lean)
- [`lean/EngineVerification.lean`](../../../../lean/EngineVerification.lean)
- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)

## Capability covered

Rule satisfaction and propagator soundness models.

## Explicit gap / refutation boundary

Full Rust rule implementation/string rendering not extracted.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-rules
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
