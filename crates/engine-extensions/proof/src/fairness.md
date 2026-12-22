# Proof certificate card — `crates/engine-extensions/src/fairness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/fairness.rs` (782 lines, 26 functions, 5 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `12eaa6ecd292954ab823ad1fb2789065b7572508298665bd8af0d677a9a01575`

## Canonical Lean file(s)

- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Single-source TaskSpec mechanically deriving prompt format block, declared line-whitespace equivalence and fairness certificate; generic gate attacks scorer variants for every registered family.

## Explicit gap / refutation boundary

Concrete string derivation/skeleton rendering and gate attacks tested; branch rules semantically determining the ideal and English unambiguity are named premises, not proven.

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
