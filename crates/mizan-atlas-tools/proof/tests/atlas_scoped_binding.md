# Proof certificate card — `crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs` (3166 lines, 50 functions, 12 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-atlas-tools`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `0128e6b62f5ef03fef723cd8208a6afdc36c699de98f36bc9179f2075a79935e`

## Canonical Lean file(s)

- [`lean/AtlasScopedBinding.lean`](../../../../lean/AtlasScopedBinding.lean)
- [`lean/AtlasSelfBind.lean`](../../../../lean/AtlasSelfBind.lean)

## Capability covered

12 LOCK4 finite-domain exhaustive differential tests over D' (ABB-01..12 minus out-of-i64 magnitude, depth>128, unpaired surrogates) plus i64 boundaries, duplicate-key and dual float-rendering oracles; Lean counterpart verified compiling 2026-12-28 (exit 0, 68 theorems, no sorryAx) proving domain cardinality/enumeration completeness/non-widening refutations only; rung10 expansion 2026-12-28: denominator item 33 of 36 in Atlas self-binding (model-level binding plus sampled behavioral obligations in atlas-obligations.json).

## Explicit gap / refutation boundary

Lean proves domain facts only, explicitly not shipped Rust behavior; nothing claimed outside D'; bound functions 11/33, 22/33 unbound; assumes Python 3.12.3 semantics on D' only; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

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
