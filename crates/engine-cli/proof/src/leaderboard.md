# Proof certificate card — `crates/engine-cli/src/leaderboard.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/leaderboard.rs` (2139 lines, 43 functions, 13 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `f35c1b3ca3f2e2b72531b1e37ddea2b39cb54f21606990f064faf285836de1e7`

## Canonical Lean file(s)

- [`lean/Leaderboard.lean`](../../../../lean/Leaderboard.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)
- [`lean/LeaderboardDirect.lean`](../../../../lean/LeaderboardDirect.lean)

## Capability covered

Direct Lean mirror of every public item (LeaderboardDirect.lean, 14 theorems, 6 refutations) plus abstract partition (Leaderboard.lean): track_of precedence chain, TrackStats add/finite means, entry admission in Rust check order (locked attrition, error+verdict, corrupt-row, provenance, range, duplicate-collapse, error/scored-id gates), comparability, markdown/JSON rendering tracks-first with no-data as dash/null; differential vs executed Rust 813/813 rows shared with dif_twin (team4-direct REPORT), 0 diffs, markdown byte-exact.

## Explicit gap / refutation boundary

DEMOTED direct->partial next33: segment changed in integration (safety/anticheat/language), Lean mirror no longer exact for new code. Model != executed Rust: correspondence differential-tested, not extracted; rows modelled post-JSON-parse (parser in custom.rs stays partial-model), error kinds modelled not message text, exact Rat vs f64, JSON mean bytes compared parsed within 1e-9, non-dyadic decimal rendering ties declared, native_decide anchors; input provenance beyond the module's own gates must be re-verified; no sculpting leaf discharged.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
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
