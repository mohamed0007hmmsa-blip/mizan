# Proof certificate card — `crates/engine-audit/src/headline.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/headline.rs` (813 lines, 26 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `b007948b7c99f14a04b60b6e2151cc65236e220ea701ec865caa01f5860ec622`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Headline enforcement, refusal by default: HeadlinePermit (private fields) minted only on anti-cheat/memorization PASS for an entry pointer-identical to the audited CURRENT_REGISTRY (caller-fabricated/copied records mint nothing), plus (2026-12-28) the branch-validity leg (measured construct-validity record in the shipped validity registry) and, for require_headline_with_degeneracy, a passing degeneracy sample. FAIL/UNKNOWN/missing/duplicate/unknown branch/unmeasured degeneracy all refuse with reasons; public evaluate_*/current_headline_allowed re-exported at crate root. Wired into leaderboard rendering; 2026-12-29 D1: evaluate_branch/evaluate_registry also source-bound, fabricated entries evaluate refused with named source-binding reason (planted test).

## Explicit gap / refutation boundary

No Lean mirror; executable tests only. Registry 0/11 PASS and validity registry Unmeasured 11/11, so every report is diagnostic/non-headline by construction (headline 0/11, refused). File grew 416->738 lines since the card; new legs are unmodelled; level unchanged empirical-only at 2026-12-29 re-read.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
