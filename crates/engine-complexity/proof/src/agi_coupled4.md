# Proof certificate card — `crates/engine-complexity/src/agi_coupled4.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_coupled4.rs` (3413 lines, 78 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `ea6e06892732af4036d363c6ca4a8ab04bbe7b3e174e29136bdbcd84f149a79e`

## Canonical Lean file(s)

- [`lean/AgiCoupled4.lean`](../../../../lean/AgiCoupled4.lean)

## Capability covered

Root 13 coupled v4: leak gate by construction (answer never displayed in any encoding, planted test), 4 branch points/16 combos, 4 late checksums, stronger small hiding.

## Explicit gap / refutation boundary

Killed as locked by blind large merge-ablation 8/30 >20% bar (v5 header); Lean abstract only, no real-model claim. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
