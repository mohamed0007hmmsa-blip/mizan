# Proof certificate card — `crates/engine-complexity/src/rule_induct_v7.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/rule_induct_v7.rs` (1797 lines, 52 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `7a7c862d9c61dcab1171161ebaa149379f7db0931ebe7a674e7ff4320b64eec8`

## Canonical Lean file(s)

- [`lean/RuleInductV7.lean`](../../../../lean/RuleInductV7.lean)

## Capability covered

RULE-INDUCT diagnostic: planted short mod-8 recurrence program (odd coefficients, declared class 19,968 programs) prefix->continuation, composite cell with HS-PARITY n=24, prompt fairness/leak checks.

## Explicit gap / refutation boundary

Diagnostic only; honest solver enumerates whole class cheaply, load is restricted-solver/model hypothesis search not hardness, no model measured. Lean restricted model. Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
