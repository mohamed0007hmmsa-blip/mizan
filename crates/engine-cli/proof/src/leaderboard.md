# Proof certificate card — `crates/engine-cli/src/leaderboard.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/leaderboard.rs` (1005 lines, 26 functions, 9 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `cd9cad8c0ea5e8e97768d7efc3d79b2bea1e85abab3eafe928cab433120b0025`

## Canonical Lean file(s)

- [`lean/Leaderboard.lean`](../../../../lean/Leaderboard.lean)
- [`lean/MeasurementAnalysis.lean`](../../../../lean/MeasurementAnalysis.lean)
- [`lean/LeaderboardDirect.lean`](../../../../lean/LeaderboardDirect.lean)

## Capability covered

Direct Lean mirror of every public item (LeaderboardDirect.lean, 14 theorems, 6 refutations) plus abstract partition (Leaderboard.lean): track_of precedence chain, TrackStats add/finite means, entry admission in Rust check order (locked attrition, error+verdict, corrupt-row, provenance, range, duplicate-collapse, error/scored-id gates), comparability, markdown/JSON rendering tracks-first with no-data as dash/null; differential vs executed Rust 813/813 rows shared with dif_twin (team4-direct REPORT), 0 diffs, markdown byte-exact.

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; rows modelled post-JSON-parse (parser in custom.rs stays partial-model), error kinds modelled not message text, exact Rat vs f64, JSON mean bytes compared parsed within 1e-9, non-dyadic decimal rendering ties declared, native_decide anchors; input provenance beyond the module's own gates must be re-verified; no sculpting leaf discharged.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli leaderboard
  python3 tools/check_proof_map.py
  python3 tools/check_organization.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
