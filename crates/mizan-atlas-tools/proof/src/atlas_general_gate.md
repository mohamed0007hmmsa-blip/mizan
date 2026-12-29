# Proof certificate card — `crates/mizan-atlas-tools/src/atlas_general_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/atlas_general_gate.rs` (34085 lines, 433 functions, 31 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `15e1b10b5f59d00b80ce2de97c3c175c8fa51543df09c49df5e35e899dc24ff8`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

Atlas general gate library (15384 lines, pattern v11, 187 inline tests): std-only silent-green/denominator scanner; Rust via tokenizer+item/attribute/body parser, py/js/ts/go lexical only; denominator manifest with SHA-256 ids+hash-chain anchor, config/rule fingerprint, hermetic rustc/libtest oracle comparison (scan_tree/verify_tree/scan_rust_source/oracle_*); rung10 expansion 2026-12-28: denominator item 24 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json).

## Explicit gap / refutation boundary

No Lean model of scanner logic verified: lean/AtlasSelfBind.lean binds this segment's fingerprint/items/obligation count at model level only, proves nothing about scanner logic; macro expansion not done (declared blind spots: macro discard/transform, test generation without test tokens); non-Rust languages lexical only, other languages unscanned=fail; proof-card rename escape caught only by anchor/pin+tests_seen review (declared refutation); binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-atlas-tools
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
