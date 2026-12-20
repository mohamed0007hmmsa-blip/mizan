# Proof certificate card — `crates/engine-complexity/src/planning.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/planning.rs` (1329 lines, 45 functions, 12 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c1b74d7b32b64a58e67ba7b17cc2b80dec18ce585a1352abeca99ba39562405a`

## Canonical Lean file(s)

- [`lean/NestedAttack.lean`](../../../../lean/NestedAttack.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)

## Capability covered

Attack/diagnostic separation only.

## Explicit gap / refutation boundary

Planning families need dedicated Lean model.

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
