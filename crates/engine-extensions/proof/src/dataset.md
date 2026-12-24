# Proof certificate card — `crates/engine-extensions/src/dataset.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/dataset.rs` (848 lines, 17 functions, 5 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `f2753e30405936d11f6edb823a12e778e9cce51cb183c210a4c5b535945f944f`

## Canonical Lean file(s)

- [`lean/DatasetDirect.lean`](../../../../lean/DatasetDirect.lean)
- [`lean/DatasetStereotypyFortify.lean`](../../../../lean/DatasetStereotypyFortify.lean)
- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)

## Capability covered

Direct mirror of built-in trilingual dataset enumeration (1638 entries, distinct canonical pairs), rendering, forbidden-format-char gate and user-dataset validation order with exact error strings (lean/DatasetDirect.lean).

## Explicit gap / refutation boundary

Model != executed Rust; correspondence differential-tested (15,508 rows, 0 diffs, team3 next16), not extracted. JsonValue::parse (custom.rs) and file IO are declared parameters; executed Rust = Lean still 0/102..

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
