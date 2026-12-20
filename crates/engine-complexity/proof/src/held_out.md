# Proof certificate card — `crates/engine-complexity/src/held_out.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/held_out.rs` (1174 lines, 41 functions, 9 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `965fe206a8d7ffe568d0dfeb250cd96671b776eb8529538cad488919537078f7`

## Canonical Lean file(s)

- [`lean/Identification.lean`](../../../../lean/Identification.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)
- [`lean/MemorizationCollapse.lean`](../../../../lean/MemorizationCollapse.lean)

## Capability covered

Held-out identification boundary hH.

## Explicit gap / refutation boundary

Construct validity remains empirical premise.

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
