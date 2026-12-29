# Proof certificate card — `crates/engine-complexity/src/diagnostic.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/diagnostic.rs` (522 lines, 15 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `dc7b3a078c9dc3fabb088a8ace435cd7e4e2f25cba78a3628cd9b99a343afe30`

## Canonical Lean file(s)

- [`lean/AdaptiveDifficulty.lean`](../../../../lean/AdaptiveDifficulty.lean)
- [`lean/ErrorPatternAttack.lean`](../../../../lean/ErrorPatternAttack.lean)
- [`lean/DiagnosticDirect.lean`](../../../../lean/DiagnosticDirect.lean)

## Capability covered

Direct step-for-step model in DiagnosticDirect.lean (Axis parse/name, classify thresholds, weakness_profile grouping/corrupt filtering/contradictory-bracket/targeting/stable weakest-first sort, parse_observations validation order+exact errors, profile_json diagnostic-only flags); Track/level_params from AdaptiveDirect, json_str from HelpersDirect.

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differentially tested, not extracted; error-rate means exact rationals vs Rust f64 mean (declared rounding boundary at 4-decimal ties), classify/sort rate comparisons exact-rational vs f64 quotient (divergence needs ~1e15 trials).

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
