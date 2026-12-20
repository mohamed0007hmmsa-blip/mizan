# Proof certificate card — `crates/engine-text/src/description.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/description.rs` (1167 lines, 17 functions, 4 inline tests at snapshot)
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `af01e69f7bcfc3b7f69697509dd5be1854b2ae33cfef7ee3faa3edc65978901f`

## Canonical Lean file(s)

- [`lean/DescriptionEconomy.lean`](../../../../lean/DescriptionEconomy.lean)
- [`lean/DescriptionDSL.lean`](../../../../lean/DescriptionDSL.lean)

## Capability covered

Economy bounds within declared description space.

## Explicit gap / refutation boundary

No absolute shortest-description proof.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
