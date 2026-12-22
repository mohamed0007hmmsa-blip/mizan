# Proof certificate card — `crates/engine-extensions/src/chained.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/chained.rs` (856 lines, 25 functions, 6 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `be00653b3523c03a516ca248f6dc4fe0774412dd39dee2a23b8dc977d9ceb4f1`

## Canonical Lean file(s)

- [`lean/NestedAttack.lean`](../../../../lean/NestedAttack.lean)
- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)

## Capability covered

Chained nested v5 diagnostic: layer parameters derived from probe cells of previous layer, nonlinear coupling q*((x*y) mod n) and deranged row permutation; ideal by construction, depth 3-6, headline=false.

## Explicit gap / refutation boundary

Concrete generator/rendering and named-attacker resistance tested (22 baselines via extension_gate); stamina/per-cell load on real models unproven, no headline or GI claim.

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
