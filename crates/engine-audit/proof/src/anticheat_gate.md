# Proof certificate card — `crates/engine-audit/src/anticheat_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/anticheat_gate.rs` (1579 lines, 36 functions, 15 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `2ed4c78bcbc15472032ec518c14bd4282c867eed9e009ce0caec531982346c73`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Anti-cheat issuance gate + memorization-resistance bar checker (measured ceilings/theorems, honest 100%, uniqueness/fairness certs, declared residuals; three memorization pillars). Raw anti-cheat-only evaluation is now pub(crate) (*_anticheat_only); the only public evaluation door is headline.rs, which additionally requires the branch-validity leg. Headline refused: 0/11 PASS.

## Explicit gap / refutation boundary

No Lean mirror; executable tests + measured remeasurement only. This is real checker logic, not an interface/boundary segment, so interface-only understates it. Headline diagnostic/refused (0/11 PASS).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
