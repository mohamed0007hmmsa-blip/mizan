# Proof certificate card — `crates/engine-complexity/tests/shortcut_gate_adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/tests/shortcut_gate_adversarial.rs` (394 lines, 9 functions, 7 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `739248bba9e137baf35c66a98c8bea1c5397c9e932d29f5225e4db06f46159cc`

## Canonical Lean file(s)

- [`lean/AdversarialGateFortify2.lean`](../../../../lean/AdversarialGateFortify2.lean)
- [`lean/ShortcutGateAdversarialDirect.lean`](../../../../lean/ShortcutGateAdversarialDirect.lean)

## Capability covered

Governing shortcut-gate laws model-proven in Lean (gate admission/rejection, opt-out cannot disable gate, batch accounting partitions, attack-status trichotomy; 8 refutations across the file); adversarial tests sample the executed Rust Direct mirror ShortcutGateAdversarialDirect.lean integrated next33, differential-verified (team2-binding report)..

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; stub-oracle scope declared in source report. Executed Rust not proven equal to the Lean model; tests sample behavior, they do not prove the whole program.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
