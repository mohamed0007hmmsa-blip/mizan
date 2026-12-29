# Proof certificate card — `crates/engine-cli/src/main.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/main.rs` (7527 lines, 180 functions, 26 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-cli`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `a29bb4605333a2846383c99ed13fc8eb4da34e9071a4cb78d999870e2c31e1a3`

## Canonical Lean file(s)

- [`lean/EmpiricalCliUi.lean`](../../../../lean/EmpiricalCliUi.lean)

## Capability covered

Full CLI (2821->7527 lines since card): newcomer help/version with live headline-gate status (diagnostic while refused), gen/semantic/custom/compositional/score under a no-exceptions certificate gate (uncertified task never emitted/scored), battery (stratified, strict-distinct, executor/scorer/legacy views with seed/ideal withheld from executor view), extension, leaderboard, analyze and diagnostic subcommands (coupled/adaptive/diagnose/escalate/attack/compare/manual/trace/space/attack-rounds). CLI governing laws (caps, answer bounds, strict-JSON discipline, capped-read bound) in lean/EmpiricalCliUi.lean with correspondence tests.

## Explicit gap / refutation boundary

Lean model covers only the small pure governing-law layer; the bulk of the now-7527-line CLI (IO, command wiring, downstream generators/scorers, provider behaviour) is tested, not proven, so the modelled fraction has shrunk materially since the card. 1e999 re-serialises as null by pinned design, rejected at profile layer. Headline status shown is diagnostic (0/11, refused).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
