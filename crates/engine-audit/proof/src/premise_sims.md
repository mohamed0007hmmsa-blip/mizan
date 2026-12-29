# Proof certificate card — `crates/engine-audit/src/premise_sims.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/premise_sims.rs` (1600 lines, 39 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `8e259fb6bc8df80003a939d0908589279133faefcd5308498d1efb322b053770`

## Canonical Lean file(s)

- [`lean/PremiseSimsMirror.lean`](../../../../lean/PremiseSimsMirror.lean)

## Capability covered

Executable premise simulations for sculpting leaves 4.1.3/5.1.5/7.1.4/9.1.3 (74 + 10,080 + 65 + 1,203 + 109 counted assertions), bound tested in the premise registry; governing equations mirrored in lean/PremiseSimsMirror.lean (2026-12-24 team3-next5, 18 theorems, differential vs executed private helpers + counts, 984 checks shared 0 diffs).

## Explicit gap / refutation boundary

Partial not direct: five scenario bodies not re-modelled assertion-by-assertion, exp representation not value-modelled; model-class arithmetic only, nothing here evidences a real model (real-parameter siblings stay unlinked, binding 28/73).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit premise_sims
  cargo run --locked -p gates-b --bin check_premise_registry -- --allow-unlinked
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
