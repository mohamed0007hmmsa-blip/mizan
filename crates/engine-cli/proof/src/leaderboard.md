# Proof certificate card — `crates/engine-cli/src/leaderboard.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/leaderboard.rs` (2220 lines, 48 functions, 13 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `903fc859c26af5c72cd3cf367326247852bd7207309ce69929c7e6c18e106ec7`

## Canonical Lean file(s)

- [`lean/Leaderboard.lean`](../../../../lean/Leaderboard.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)
- [`lean/LeaderboardDirect.lean`](../../../../lean/LeaderboardDirect.lean)

## Capability covered

Branched leaderboard (tracks first, overall only alongside; no-data as dash/null, never zero): track_of partition, TrackStats means, entry admission in Rust check order (locked attrition, error+verdict/corrupt-row, provenance, range, duplicate-collapse, READ economy rules incl. duplicate-JSON-key rejection), comparability warnings, markdown/JSON rendering, official READ/batch validation, and HeadlineStatus (private fields since 2026-12-28, sole constructor headline_status(); additive failing_branches/refusals fields) rendering the diagnostic banner while the gate refuses (0/11).

## Explicit gap / refutation boundary

DEMOTED direct->partial (next33) and further changed since (2139->2220 lines; HeadlineStatus privatisation/additive fields): Lean mirror (Leaderboard/MeasurementAnalysis/LeaderboardDirect) no longer exact for new code. Model != executed Rust: differential-tested, not extracted; rows modelled post-JSON-parse, error kinds not message text, exact Rat vs f64, JSON means within 1e-9, non-dyadic ties declared, native_decide anchors. No sculpting leaf discharged; headline refused 0/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli leaderboard
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_organization
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
