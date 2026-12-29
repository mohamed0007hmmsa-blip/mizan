# Proof certificate card — `crates/engine-complexity/src/adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/adversarial.rs` (793 lines, 17 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `be45d3246de5a195de4b0439934e850a5e9350a90765fdde7ed6473482cc570b`

## Canonical Lean file(s)

- [`lean/AttackBounds.lean`](../../../../lean/AttackBounds.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/AdversarialDirect.lean`](../../../../lean/AdversarialDirect.lean)

## Capability covered

Direct model of suite own logic in lean/AdversarialDirect.lean (2026-12-24 team3-next5, 18 theorems): defaults, battery options, corruption order, mutant counting, six criterion pass formulas, budget partition, no-data rendering, empty-never-passes; differential vs executed Rust 984 checks shared 0 diffs.

## Explicit gap / refutation boundary

Sub-mechanisms (fuzz/audit/correspondence/mutation/spec/stereotypy) are inputs, detail wording not modelled; search effectiveness/difficulty empirical; model != executed Rust.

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
