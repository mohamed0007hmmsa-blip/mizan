# Proof certificate card — `crates/engine-audit/src/identifiability.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/identifiability.rs` (404 lines, 21 functions, 8 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `c1de166873a1dc3ff37ee2466c4391567f74700d1986ef40d8e39968885d248f`

## Canonical Lean file(s)

- [`lean/Identifiability.lean`](../../../../lean/Identifiability.lean)
- [`lean/IdentifiabilityDirect.lean`](../../../../lean/IdentifiabilityDirect.lean)

## Capability covered

Direct Lean mirror of every public item (IdentifiabilityDirect.lean, 14 theorems) plus abstract theory (Identifiability.lean, 47 theorems): det3/contrast_weights/recover_exact/observe, l_impossible precedence and proportional_k scan, l_noise_amplification, Le Cam/hybrid/Fano bounds incl. u128 saturation; adjugate contrast identity proved for all matrices; differential vs executed Rust 587/587 rows shared with helpers (team4-direct REPORT).

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; Int model vs i64/i128 Rust agrees absent i128 overflow (entries near i64::MAX) and the i64::MIN/-1 division pair; abstract linear-loading model only, no real branch loading matrix/anchor/noise bound measured, no sculpting leaf discharged, det=0 not impossibility.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit identifiability
  cargo run --locked -p gates-b --bin check_premise_registry -- --allow-unlinked
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_organization
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
