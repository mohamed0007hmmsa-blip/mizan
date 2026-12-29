# Proof certificate card — `crates/engine-audit/src/manski.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/manski.rs` (528 lines, 19 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `093e4b5c33039a5728e6baffb6cd8666ef6b7f4632f662bef980f067cdb3e67e`

## Canonical Lean file(s)

- [`lean/Manski.lean`](../../../../lean/Manski.lean)
- [`lean/ManskiDirect.lean`](../../../../lean/ManskiDirect.lean)

## Capability covered

Direct Lean mirror of every public item (ManskiDirect.lean, 23 theorems, 5 refutations) plus abstract partial-identification algebra (Manski.lean, 22 theorems): Premise/Sign, Count validity, Report/DiffReport exact fields, headlineEligible gate, report bounds width=missing share, tippingPoint ceil form, diffReport exact cross-multiplication sign; differential vs executed Rust 241,082 rows 0 diffs incl render line+JSON (rocket-fortify team5 REPORT).

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; f64 rates modelled as exact Rat (rounding differential-checked), render decimal formatting differential-checked byte-for-byte, usize/u128 overflow outside model; identification only, no sampling claim (Imbens-Manski widening not done, headline gate closed), diagnostic-only, no sculpting leaf discharged.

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
