# Proof certificate card — `crates/engine-extensions/src/relational.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/relational.rs` (3769 lines, 75 functions, 26 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `8c73f575aed2876faa417cf638ca03652b03f7c743e955222e0c6d067d39c20c`

## Canonical Lean file(s)

- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)

## Capability covered

Relational certificate, colour/shape interlock, attack separation.

## Explicit gap / refutation boundary

Concrete generator distribution/difficulty empirical.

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
