# Proof certificate card — `crates/engine-extensions/tests/correspondence.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/tests/correspondence.rs` (649 lines, 21 functions, 9 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `026fc667e18e6c5b1b930efedbfda153300d85e5772589352231725f5c8db73f`

## Canonical Lean file(s)

- [`lean/AdversarialGateFortify2.lean`](../../../../lean/AdversarialGateFortify2.lean)
- [`lean/WhitespaceTranslationValidation.lean`](../../../../lean/WhitespaceTranslationValidation.lean)

## Capability covered

Governing correspondence/break laws model-proven in Lean (break-report/allocation laws, no-data Option discipline, batch accounting partitions; 8 refutations across the file); correspondence tests sample the executed Rust; whitespace_tv differential fuzz: independent declarative spec vs executed product normalize, 40,140 cases x 3 declarations = 120,420 comparisons, exhaustive 25-codepoint whitespace set, refutation spot checks (WhitespaceTranslationValidation.lean).

## Explicit gap / refutation boundary

Executed Rust not proven equal to the Lean model; tests sample behavior, they do not prove the whole program; finite differential evidence only, executed Rust = Lean still 0/93 files.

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
