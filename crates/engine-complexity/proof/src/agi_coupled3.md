# Proof certificate card — `crates/engine-complexity/src/agi_coupled3.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_coupled3.rs` (3280 lines, 75 functions, 4 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `97a83b2936454a237e6f18cb353efc20da64ac0dff3471aacf114ecc07d24eb9`

## Canonical Lean file(s)

- [`lean/AgiCoupled3.lean`](../../../../lean/AgiCoupled3.lean)

## Capability covered

Root 12 coupled v3: medium hiding 6 examples x 1 revealed cell, menu 10 operators, 8 cone random orders, dev >=200/size before lock.

## Explicit gap / refutation boundary

Killed as locked by leak 1/60 and large late-ablation 10/40 (v4 header); Lean abstract only. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
