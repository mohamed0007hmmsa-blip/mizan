# Proof certificate card — `crates/engine-extensions/src/nested.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/nested.rs` (804 lines, 22 functions, 7 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `c3896918ef6d7aacfabe6a9a69921ce5b37e3f40bb875cc58f26c8e98e5703d1`

## Canonical Lean file(s)

- [`lean/NestedAttack.lean`](../../../../lean/NestedAttack.lean)
- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)

## Capability covered

Nested composition uniqueness/attack separation.

## Explicit gap / refutation boundary

Concrete nested generator/rendering tested.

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
