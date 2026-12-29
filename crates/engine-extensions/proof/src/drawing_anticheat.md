# Proof certificate card — `crates/engine-extensions/src/drawing_anticheat.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/drawing_anticheat.rs` (477 lines, 14 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `7efc8a665f4a7e769af975c12f8b38d67ce6868a3f8221feb1fb4d521d3c3439`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Drawing anti-cheat certificate bounds: witness-verified multiplicity floors (per-clue/per-component, partial-ignore guess <=1/13 resp. <=1/32), explicit over-budget refusal (exhaustion never certifies), composed_overlay cheap-baseline composition, cost_ratio_verdict, and anticheat_verdict (headline-eligible only if certificate validates AND measured cheat rate <= CHEAT_BAR_PERCENT AND no declared residual; relational generator-knowledge residual declared, stays diagnostic).

## Explicit gap / refutation boundary

No Lean mirror; executable tests + measured remeasurement only. This is real verdict logic, not an interface segment. Headline diagnostic/refused per anti-cheat gate (0/11).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
