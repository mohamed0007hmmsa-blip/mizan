# Proof certificate card — `crates/engine-audit/src/gtheory.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/gtheory.rs` (747 lines, 15 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `4a585e544d7b7e2ede0fea328d0a702790ad9416558a7a466766f4b74ee4d5ba`

## Canonical Lean file(s)

- [`lean/GTheory.lean`](../../../../lean/GTheory.lean)

## Capability covered

G-theory variance components diagnostic (next16 team5): G_random/Phi_random/G_fixed beside alpha, D-study table, typed refusals, headline gate closed; differential 200 datasets max diff 1.03e-12.

## Explicit gap / refutation boundary

Model != executed Rust; balanced designs only, exchangeability premise undischarged, simulated components not yet real traces; executed Rust = Lean still 0/102..

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit manski
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_organization
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
