# Proof certificate card — `crates/engine-extensions/src/relational.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/relational.rs` (7321 lines, 126 functions, 37 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `418b92c292518f7bf0223641a6f342aa5fbddbb6afdeff5e176a911a60e11dd3`

## Canonical Lean file(s)

- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Dynamic relational-rules tasks with threshold redesign (2026-12-28, different root after drop-one-clue exact solve 322/400): default form states exactly one clue per symbol (anchor + wrap-around affine locator tree, every clue necessary, issuance refuses candidates where dropping one clue leaves <32 completions, so partial-ignore guessing <=1/32 in expectation); dense explicit-rule form keeps joint-core construction and is labelled diagnostic/not headline-eligible; modes board/plan/plan-board/oracle-plan/repair with per-mode verdict metadata (only board threshold inference headline-eligible-pending); verify_correspondence independent evaluator, multiplicity certificate, diagnose/hunt/break and memorization-measurement helpers. File grew 4014->5888 lines.

## Explicit gap / refutation boundary

Lean theorems remain an abstract guarantee for the old certificate language and do not prove this generator's threshold/joint-core forms (source header says so); concrete generator distribution/difficulty empirical, correspondence checker is not a proof of the Rust binary. Headline 0/11 refused.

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
