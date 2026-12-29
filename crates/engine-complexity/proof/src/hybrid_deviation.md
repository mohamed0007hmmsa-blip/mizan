# Proof certificate card — `crates/engine-complexity/src/hybrid_deviation.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/hybrid_deviation.rs` (1184 lines, 33 functions, 11 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `b31591720a3d8118f8bd514c1e64aa32daf7623ab509214681365466f174eef4`

## Canonical Lean file(s)

- [`lean/HybridDeviationDirect.lean`](../../../../lean/HybridDeviationDirect.lean)

## Capability covered

Diagnostic-only hybrid deviation evaluator (41 features, deterministic FISTA, MAP-EM B3-fixed); headline admission rejected unconditionally, explicit diagnostic opt-in permit required.

## Explicit gap / refutation boundary

Direct Lean mirror HybridDeviationDirect.lean (28 theorems, 8 refutations, exact Rat layer + Float f64-order layer); correspondence differential vs executed Rust 13283 token checks 0 diffs max scaled diff 0 at 1e12 (team4-next6); declared: backtracking fuel cap 300 doublings vs Rust unbounded, exp/log/sqrt Float primitives not theorem-modelled; never headline/solver/GI measurement, diagnostic only.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity hybrid_deviation
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
