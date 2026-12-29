# Proof certificate card — `crates/engine-complexity/src/adaptive.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/adaptive.rs` (581 lines, 23 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `ac8d3cb1035783c8582938dd49625672fcad1e93dfdbcbfcd0ed9047a3470a1d`

## Canonical Lean file(s)

- [`lean/AdaptiveDifficulty.lean`](../../../../lean/AdaptiveDifficulty.lean)
- [`lean/AdaptiveDirect.lean`](../../../../lean/AdaptiveDirect.lean)

## Capability covered

Direct step-for-step model in AdaptiveDirect.lean (Track parse/name/ALL, level_params formulas+clamp, LevelParams/AdaptiveState/ladder JSON, consistent/uncertainty/stop-reason precedence/next-level midpoint, record inward-only saturating counters, replay past-stop errors, corrupt hand-built states); json_str instantiated by HelpersDirect.

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differentially tested (see team3-direct REPORT), not extracted; Rust {:?} debug formatting exact for ASCII, non-ASCII printability boundary declared in AdaptiveDirect header.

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
