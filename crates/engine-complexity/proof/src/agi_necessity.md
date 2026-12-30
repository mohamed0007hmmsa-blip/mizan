# Proof certificate card — `crates/engine-complexity/src/agi_necessity.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/agi_necessity.rs` (2838 lines, 84 functions, 17 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `c281b6f17adf64799568ce495d9dd0882f269fb379f292758d3d981de697f65f`

## Canonical Lean file(s)

- [`lean/AgiNecessity.lean`](../../../../lean/AgiNecessity.lean)

## Capability covered

Seven keyed task families (secret sharing, opposite twins, coupling, branching, greedy trap, compressed rule, representation transfer) with prompt-parsing solvers/certificates, HMAC under caller 128-bit key, uniqueness counts.

## Explicit gap / refutation boundary

Necessity definition-relative only; Lean refutes unconditional necessity/sufficiency/posterior, no theorem binds Rust families/scores to capabilities (Pass->capability premise open). Headline refused (memorization ruler pass 0/11, fail 11/11); .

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
