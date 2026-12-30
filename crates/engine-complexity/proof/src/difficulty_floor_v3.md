# Proof certificate card — `crates/engine-complexity/src/difficulty_floor_v3.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/difficulty_floor_v3.rs` (1046 lines, 27 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `ac09bb0e37afaf97968b90b67640a9e58619c59f96d27d12ba0d5e82d5ad570b`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

HS/PERM size-floor measurement: smallest n in {16,20,24} withstanding named cheap attacks (WalkSAT/pair-flip/annealing/swap/insertion etc.) at 30n budget, locked monotone decision rule, reusing difficulty_asymmetry generation.

## Explicit gap / refutation boundary

No matching Lean file verified (lean/DifficultyFloorV3.lean absent; DifficultyLadder.lean is not claimed as its mirror). Diagnostic only, empirical bars on fresh denominator; success at 16 does not cover 11-15. Headline refused (memorization ruler pass 0/11, fail 11/11); .

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
