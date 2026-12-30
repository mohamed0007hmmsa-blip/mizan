# Proof certificate card — `crates/mizan-atlas-tools/src/bin/atlas_general_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/src/bin/atlas_general_gate.rs` (1660 lines, 6 functions, 1 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `interface-only` — Boundary/documentation segment; child modules carry cards
- **Source SHA-256 at classification:** `c8dadbe55283d532f3e8c3a906e42b7c818a1fa562e5dc22c4f63c7c33c5c4be`

## Canonical Lean file(s)

- [`lean/AtlasSelfBind.lean`](../../../../../lean/AtlasSelfBind.lean)

## Capability covered

CLI wiring for atlas_general_gate library: --root/--anchor/--fingerprint/--macro-pin/--oracle/--oracle-index-seed flags (index-seed wiring added rung10: lib had the field, bin did not compile without it), exit 0 only if scan passed AND anchor/fingerprint match AND macro-pin multiset exact; rung10 expansion 2026-12-28: denominator item 25 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json).

## Explicit gap / refutation boundary

Thin CLI shell over library; no Lean model of CLI logic (AtlasSelfBind model-level binding only); correctness rests entirely on library+CLI tests; declared blind spots inherited (no macro expansion); binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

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
