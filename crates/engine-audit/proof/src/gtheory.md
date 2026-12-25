# Proof certificate card — `crates/engine-audit/src/gtheory.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/gtheory.rs` (545 lines, 13 functions, 3 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `b1159fb2d793033dbe8fc516ca676c3b00e874290c12b5235da018debc4e92a5`

## Canonical Lean file(s)

- [`lean/GTheory.lean`](../../../../lean/GTheory.lean)

## Capability covered

G-theory variance components diagnostic (next16 team5): G_random/Phi_random/G_fixed beside alpha, D-study table, typed refusals, headline gate closed; differential 200 datasets max diff 1.03e-12.

## Explicit gap / refutation boundary

Model != executed Rust; balanced designs only, exchangeability premise undischarged, simulated components not yet real traces; executed Rust = Lean still 0/102..

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit manski
  python3 tools/check_proof_map.py
  python3 tools/check_organization.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
