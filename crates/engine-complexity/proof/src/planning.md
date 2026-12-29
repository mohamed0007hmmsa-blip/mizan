# Proof certificate card — `crates/engine-complexity/src/planning.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/planning.rs` (2010 lines, 59 functions, 19 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `e205d026cff03ef30080c3bf8467fb3ca96bbd0231e1af83dc3fba5a0eb18dfe`

## Canonical Lean file(s)

- [`lean/PlanningFortify.lean`](../../../../lean/PlanningFortify.lean)
- [`lean/NestedAttack.lean`](../../../../lean/NestedAttack.lean)

## Capability covered

Planning score/BFS/blocksworld fortification model; fuzz-fixed stored-optimum/wall/Spearman/duplicate bugs; try_carve_maze/try_make_maze_task typed Err on degenerate/huge n (MAX_MAZE_N=512), fuzz 0 panics typed paths; next14 try_bw_bfs typed Err oversize (MAX_BW_BLOCKS=8, state budget 5160960), u64-encoded states, valid fingerprint byte-identical, typed fuzz 31 calls 0 panics.

## Explicit gap / refutation boundary

Model ≠ executed Rust; correspondence by fuzz/vectors/tests, not extraction. Residuals in fortify reports 2026-12-22. In-bound forged 8-block search bounded ~14s/250MB observed..

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
