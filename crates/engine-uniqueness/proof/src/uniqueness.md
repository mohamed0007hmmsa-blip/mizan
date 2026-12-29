# Proof certificate card — `crates/engine-uniqueness/src/uniqueness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/uniqueness.rs` (3911 lines, 58 functions, 11 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `2f4861928f893ee1c5732e4a76743fb6b1ad0bb7d3a827cec2c90582a04d529b`

## Canonical Lean file(s)

- [`lean/Uniqueness.lean`](../../../../lean/Uniqueness.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)
- [`lean/GateDirect.lean`](../../../../lean/GateDirect.lean)

## Capability covered

Exactly-one checker and admission gate models. Direct-decision note (2026-12-23): certificate admission 12 ordered stages modelled in lean/GateDirect.lean, differentially matched (19 certificate mutations, 3 accepted/16 rejected at expected stage); stays partial-model because prove_unique/check_uniqueness search and spec_satisfies are outside the model.

## Explicit gap / refutation boundary

Certificate/Rust data forgery requires re-verification.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-uniqueness
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
