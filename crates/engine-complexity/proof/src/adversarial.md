# Proof certificate card — `crates/engine-complexity/src/adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/adversarial.rs` (800 lines, 18 functions, 7 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `138e8f45637920c72c21605979d5d035956cf58ff85b4fa6cb02db462ffaa51d`

## Canonical Lean file(s)

- [`lean/AttackBounds.lean`](../../../../lean/AttackBounds.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)

## Capability covered

Attack lower bounds and separation.

## Explicit gap / refutation boundary

Search effectiveness/difficulty empirical.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
