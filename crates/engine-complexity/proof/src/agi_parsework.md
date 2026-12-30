# Proof certificate card — `crates/engine-complexity/src/agi_parsework.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_parsework.rs` (3643 lines, 63 functions, 3 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `af5b710e6dce3e52f4a2b3d6a0ac99b5b346b2f5844a11af6504b179da170a55`

## Canonical Lean file(s)

- [`lean/AgiParsework.lean`](../../../../lean/AgiParsework.lean)

## Capability covered

Root 7: counted prompt parser charges parsing, hybrid exact solver inside portfolio, deterministic accounting fixes (singular Cramer, HashMap nondeterminism, growth/rehash/sort charges).

## Explicit gap / refutation boundary

Superseded: thin reader refuted its price as necessary work (root8 header); declared convention, Lean abstract. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
