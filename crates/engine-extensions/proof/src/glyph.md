# Proof certificate card — `crates/engine-extensions/src/glyph.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/glyph.rs` (651 lines, 17 functions, 6 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `3633a22d4a55b3048f68e2e6458a02ae01dc77a6f738b05d71896ef19cf2e8ca`

## Canonical Lean file(s)

- [`lean/GlyphDirect.lean`](../../../../lean/GlyphDirect.lean)
- [`lean/SemanticDrawing.lean`](../../../../lean/SemanticDrawing.lean)

## Capability covered

Direct step-for-step Lean mirror (GlyphDirect, 32 theorems, 15 refutations): options parsing in Rust order with exact errors, alphabet selection, seed-derived margin/distractor rotation, grid construction, both prompt texts, generate/verify-certificate rebuild-and-bind, exact verdict and ink/frame/content/form scoring with extra-ink cancellation and 0.99 padding cap; differential vs executed Rust shared 2567 rows, 0 diffs (score tolerance 1e-12).

## Explicit gap / refutation boundary

DEMOTED direct->partial next33: segment changed in integration (safety/anticheat/language), Lean mirror no longer exact for new code. Semantic glyph tables are a Lean parameter instantiated from executed Rust in the differential (semantic.rs not upgraded); param/meta mirrored from extension.rs (not upgraded); scores exact Rat vs Rust f64 within 1e-12; Rust debug escaping boundary for Unicode non-printables beyond control ranges; empty-bitmap/empty-alphabet panic paths declared; correspondence tested, not extraction.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
