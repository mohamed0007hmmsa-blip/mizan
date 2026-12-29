# Proof certificate card — `crates/engine-text/src/dsl.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-text/src/dsl.rs` (3557 lines, 66 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-text`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `b97996ef70ee037038f3e8d4a2a55e0c745bd8aa088a06adcb34056cb21eb13d`

## Canonical Lean file(s)

- [`lean/DescriptionDSL.lean`](../../../../lean/DescriptionDSL.lean)

## Capability covered

Description DSL v2 (taught grammar, region algebra, transforms; every finite drawing describable via row-run fallback) plus READ ruler v2 gate: gate_read_description accepts exactly 12 taught heads/21 regions with canonical form/bounds and refuses v1 heads, sugar heads, TASK/SEED bookkeeping and untaught none region; regenerate_read taught-only while regenerate_dsl stays the internal evaluator; economy reference from encode_optimal declared strategy search (shortest over that space, verified regeneration), gated READ count diagnostic headline=false. File grew 2650->3557 lines.

## Explicit gap / refutation boundary

Lean (DescriptionDSL) proves semantics/optimality boundary relative to the declared strategy space only; parser/renderer/gate Rust behaviour tested, not mirrored; stronger future search can beat the reference (economy2 shows it, not capped away). No absolute shortest-description proof. Headline 0/11 refused.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-text
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
