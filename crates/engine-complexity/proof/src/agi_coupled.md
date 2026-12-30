# Proof certificate card — `crates/engine-complexity/src/agi_coupled.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_coupled.rs` (2615 lines, 60 functions, 3 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `e1ca6467033dd4843a6d44555f528f7abf35af3dd61569dfb21521da20af8201`

## Canonical Lean file(s)

- [`lean/AgiCoupled.lean`](../../../../lean/AgiCoupled.lean)

## Capability covered

Root 10 coupled puzzle: hidden non-commuting operator rule from mixed-representation examples + XOR shares + greedy-trap branches + late checksums + opposite twin, unique by full hypothesis enumeration, calibrated vs exact solvers charged work.

## Explicit gap / refutation boundary

Lean: coupling is design property, not hardness proof; undeclared smarter exact solver/leaked rule consistent with proofs. Diagnostic/module-level, no real-model measurement claimed. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
