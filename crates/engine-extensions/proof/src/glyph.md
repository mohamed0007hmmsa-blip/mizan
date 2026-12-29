# Proof certificate card — `crates/engine-extensions/src/glyph.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/glyph.rs` (1667 lines, 32 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `76546a3ea05d6001dbf6410264c2d8c693759f412441d949c67d7b8fa5662116`

## Canonical Lean file(s)

- [`lean/GlyphDirect.lean`](../../../../lean/GlyphDirect.lean)
- [`lean/SemanticDrawing.lean`](../../../../lean/SemanticDrawing.lean)

## Capability covered

Glyph-drawing in a mixed words+symbols+shapes composition verified as one whole (former symbols-only form gate-refused: memorizer solved 394/400 held-out); reuses semantic canonical glyph tables, ideal constructed with ink/dot/empty cells plus deterministic mixed-distract background stated exactly in prompt, unique verdict-1 grid; scoring separates exact / right-glyph-wrong-frame / wrong-glyph-right-frame / both-wrong with content and form scores. File grew 651->1667 lines.

## Explicit gap / refutation boundary

DEMOTED direct->partial (next33) and changed further since: GlyphDirect mirror no longer exact for the composition/distractor code. Semantic glyph tables are a Lean parameter instantiated from executed Rust; param/meta mirrored from extension.rs (not upgraded); exact Rat vs f64, Unicode escaping boundary, empty-bitmap/alphabet panic paths declared; correspondence tested, not extraction.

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
