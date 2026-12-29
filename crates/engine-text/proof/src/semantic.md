# Proof certificate card — `crates/engine-text/src/semantic.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/semantic.rs` (3146 lines, 53 functions, 22 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `fee7ed82781f89f065050b695ad978d8e7ce1e740c0bf34b2ea3eb9955200034`

## Canonical Lean file(s)

- [`lean/SemanticDrawing.lean`](../../../../lean/SemanticDrawing.lean)
- [`lean/CustomQuestions.lean`](../../../../lean/CustomQuestions.lean)

## Capability covered

Glyph composition injectivity under premises.

## Explicit gap / refutation boundary

Font/glyph tables and rendering tested.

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
