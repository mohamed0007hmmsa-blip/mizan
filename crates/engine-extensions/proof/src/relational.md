# Proof certificate card — `crates/engine-extensions/src/relational.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/relational.rs` (3771 lines, 75 functions, 26 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `ed0ffbb6cc82e317ee202379a41b32f1fa6f061b98c16e5cef9fcc75b93a42ea`

## Canonical Lean file(s)

- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Relational certificate, colour/shape interlock, attack separation; certificate re-checks fairness raw prompt (2026-12-21).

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
