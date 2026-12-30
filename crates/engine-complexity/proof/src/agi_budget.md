# Proof certificate card — `crates/engine-complexity/src/agi_budget.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_budget.rs` (1380 lines, 39 functions, 4 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `ed1760de1c3b28ca8bef5288e97da7d5b2f766ecf9586befbeacad4cd6d64f69`

## Canonical Lean file(s)

- [`lean/AgiBudget.lean`](../../../../lean/AgiBudget.lean)

## Capability covered

Root 4: charges total work units (edge relaxations, merges, memo lookups, selection) to declared solver classes and measures cumulative success-vs-budget curve with Wilson band. Capability estimate is smallest budget reaching a declared threshold.

## Explicit gap / refutation boundary

Lean proves abstract monotonicity of cumulative curve only, not Rust counters/solver equivalence. Greedy-stage success only, selection charge is declared approximation, no CLI/leaderboard caller (wiring incomplete). Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
