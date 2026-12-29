# Proof certificate card — `crates/engine-text/src/custom.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/custom.rs` (4623 lines, 97 functions, 15 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `5c69edb764a6932974335665c26e5516ec5f351b93e90e8837482f157f1e22e9`

## Canonical Lean file(s)

- [`lean/CustomQuestions.lean`](../../../../lean/CustomQuestions.lean)
- [`lean/ManualTests.lean`](../../../../lean/ManualTests.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Known-answer encoding preservation under injectivity; declared line-whitespace equivalence and prompt-wording fairness fixes (2026-12-21).

## Explicit gap / refutation boundary

Free-text semantics/user ideal uniqueness not proven.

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
