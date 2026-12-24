# Proof certificate card — `crates/engine-complexity/tests/shortcut_gate_adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/tests/shortcut_gate_adversarial.rs` (394 lines, 9 functions, 7 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `739248bba9e137baf35c66a98c8bea1c5397c9e932d29f5225e4db06f46159cc`

## Canonical Lean file(s)

- [`lean/AdversarialGateFortify2.lean`](../../../../lean/AdversarialGateFortify2.lean)

## Capability covered

Governing shortcut-gate laws model-proven in Lean (gate admission/rejection, opt-out cannot disable gate, batch accounting partitions, attack-status trichotomy; 8 refutations across the file); adversarial tests sample the executed Rust.

## Explicit gap / refutation boundary

Executed Rust not proven equal to the Lean model; tests sample behavior, they do not prove the whole program.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
