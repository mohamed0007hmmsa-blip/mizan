# Proof certificate card — `crates/engine-audit/src/headline.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/headline.rs` (416 lines, 17 functions, 5 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `ee214ec1a9aac45e19a529140bfefef2e08f9313ca246b426070b8ab4d09d496`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Headline enforcement: HeadlinePermit only on anticheat/memorization PASS; FAIL/UNKNOWN/unknown branch refuse with reasons; wired into leaderboard rendering 2026-12-26.

## Explicit gap / refutation boundary

No Lean mirror yet; registry currently 0/11 PASS so every report is diagnostic/non-headline by construction.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
  cargo test -p engine-cli
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
