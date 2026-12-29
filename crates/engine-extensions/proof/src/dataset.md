# Proof certificate card — `crates/engine-extensions/src/dataset.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/dataset.rs` (1678 lines, 20 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `29fa3be6bbbd259e669aba7fecea62e6a233487e917f69756bee695a1a7396e6`

## Canonical Lean file(s)

- [`lean/DatasetDirect.lean`](../../../../lean/DatasetDirect.lean)
- [`lean/DatasetStereotypyFortify.lean`](../../../../lean/DatasetStereotypyFortify.lean)
- [`lean/MixedLanguage.lean`](../../../../lean/MixedLanguage.lean)

## Capability covered

Direct mirror of built-in trilingual dataset enumeration (1638 entries, distinct canonical pairs), rendering, forbidden-format-char gate and user-dataset validation order with exact error strings (lean/DatasetDirect.lean).

## Explicit gap / refutation boundary

DEMOTED direct->partial next33: segment changed in integration (safety/anticheat/language), Lean mirror no longer exact for new code. Model != executed Rust; correspondence differential-tested (15,508 rows, 0 diffs, team3 next16), not extracted. JsonValue::parse (custom.rs) and file IO are declared parameters; executed Rust = Lean still 0/102..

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
