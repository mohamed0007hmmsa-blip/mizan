# Proof certificate card — `crates/engine-extensions/src/nested.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/nested.rs` (2741 lines, 43 functions, 13 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `a91fedff46c66a761d838b21dbbdbe3d46fda47ee55cacbbf7525835d6e8a758`

## Canonical Lean file(s)

- [`lean/NestedAttack.lean`](../../../../lean/NestedAttack.lean)
- [`lean/RelationalRules.lean`](../../../../lean/RelationalRules.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)

## Capability covered

Nested request-in-request-in-plan tasks: each layer a dynamic relational-rules task with proven unique ideal generated witness-first (product of uniques), manually/automatically chosen depth, six attack-search criteria reported separately with headline=false; certificate re-checks fairness raw prompt. File grew 914->2144 lines since card.

## Explicit gap / refutation boundary

Lean (NestedAttack/RelationalRules/FairnessArchitecture) covers composition uniqueness/attack separation abstractly; concrete nested generator/rendering (now much larger, incl. relational threshold form) is tested, not mirrored. Attack success is bounded failure evidence, never proof of superiority/GI. Headline 0/11 refused.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
