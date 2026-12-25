# Proof certificate card — `crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs` (370 lines, 9 functions, 2 inline tests at snapshot)
- **Crate:** `engine-generation`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `93cf13c616774996979fe7afded3bddc88c90e24dd60e029653914bd86b0e30c`

## Canonical Lean file(s)

- [`lean/SeedGrindingFortify2.lean`](../../../../lean/SeedGrindingFortify2.lean)

## Capability covered

Governing seed-grinding laws model-proven in Lean (confirmation-seed range/disjointness from discovery seeds, counter injectivity across u32 wrap, 200x20 accounting, best-of-n dose monotonicity, grinding gain bounded by spread; 5 refutations); adversarial tests sample the executed Rust.

## Explicit gap / refutation boundary

Executed Rust not proven equal to the Lean model; hash distinctness measured, not proven; tests sample behavior, they do not prove the whole program.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-generation
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
