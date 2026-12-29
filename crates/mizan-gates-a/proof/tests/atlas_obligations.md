# Proof certificate card — `crates/mizan-gates-a/tests/atlas_obligations.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/tests/atlas_obligations.rs` (410 lines, 17 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `46b6a5f04652420b21c22816b3264c7174f7f50b2a67be1bc13360721571d1b9`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

7 rung-1 behavioral obligation tests for Atlas segments 34-36 plus registry mapping check, registered in atlas-obligations.json; reproduce_atlas source compiled via shims.

## Explicit gap / refutation boundary

Sampled executable checks, not completeness; no matching Lean (AtlasSelfBind count/presence binding only); binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
