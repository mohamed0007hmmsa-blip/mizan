# Proof certificate card — `crates/engine-complexity/src/agi_composite.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_composite.rs` (1757 lines, 43 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `6ae467e69428e47c588fa5766c3d5e1def38ab892f2e2a8a022cd48101be9477`

## Canonical Lean file(s)

- [`lean/AgiComposite.lean`](../../../../lean/AgiComposite.lean)

## Capability covered

Chains seven techniques in permuted order into one weakest-link composite task, each stage value keying later stages; issues/parses/solves with HMAC certificate re-verified by re-solving prompt.

## Explicit gap / refutation boundary

Killed root retained as labelled artefact, not separation evidence; necessity definition-relative in Lean, no CLI/leaderboard caller. Headline refused (memorization ruler pass 0/11, fail 11/11); .

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
