# Proof certificate card — `crates/engine-audit/src/tier_b_mirrors.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/tier_b_mirrors.rs` (571 lines, 34 functions, 4 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `5610f974eee04227e752f4872055a6d0541c0abe61b6853c312c099dbb21dafb`

## Canonical Lean file(s)

- [`lean/TierBMirrorsDirect.lean`](../../../../lean/TierBMirrorsDirect.lean)
- [`lean/GrandProof.lean`](../../../../lean/GrandProof.lean)
- [`lean/DifficultyLadder.lean`](../../../../lean/DifficultyLadder.lean)
- [`lean/BridgeTheory.lean`](../../../../lean/BridgeTheory.lean)
- [`lean/TransferChain.lean`](../../../../lean/TransferChain.lean)

## Capability covered

Direct step-for-step Lean mirror (TierBMirrorsDirect, 71 theorems, 11 refutations) of every public item: reduced-rational formulas proved equal to Rat operations, forcing bound, difficulty ladder/band/variance/reward, bridge delta/integration threshold, geom/propagation/equality/slack/path models, all four counted check grids proved all-true at exact counts 1570/2716/4932/2820; differential vs executed Rust shared 2567 rows, 0 diffs (score tolerance 1e-12).

## Explicit gap / refutation boundary

Model-class arithmetic only: measures no real model/bridge/ladder/solver, real-parameter sibling leaves stay unlinked, no sculpting leaf moves; Int/Rat vs i128 absent overflow; den=0 and division-by-zero panic paths are total in the model; correspondence tested, not extraction.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
