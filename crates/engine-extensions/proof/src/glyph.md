# Proof certificate card — `crates/engine-extensions/src/glyph.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/glyph.rs` (641 lines, 17 functions, 6 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `31ec17ce467b8e2c45189e3b011a75dc3126e1a04dc2238dbf044cfe1e21abc8`

## Canonical Lean file(s)

- [`lean/GlyphDirect.lean`](../../../../lean/GlyphDirect.lean)
- [`lean/SemanticDrawing.lean`](../../../../lean/SemanticDrawing.lean)

## Capability covered

Direct step-for-step Lean mirror (GlyphDirect, 32 theorems, 15 refutations): options parsing in Rust order with exact errors, alphabet selection, seed-derived margin/distractor rotation, grid construction, both prompt texts, generate/verify-certificate rebuild-and-bind, exact verdict and ink/frame/content/form scoring with extra-ink cancellation and 0.99 padding cap; differential vs executed Rust shared 2567 rows, 0 diffs (score tolerance 1e-12).

## Explicit gap / refutation boundary

Semantic glyph tables are a Lean parameter instantiated from executed Rust in the differential (semantic.rs not upgraded); param/meta mirrored from extension.rs (not upgraded); scores exact Rat vs Rust f64 within 1e-12; Rust debug escaping boundary for Unicode non-printables beyond control ranges; empty-bitmap/empty-alphabet panic paths declared; correspondence tested, not extraction.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
