# Proof certificate card — `crates/engine-verify/src/scoring.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/src/scoring.rs` (1962 lines, 55 functions, 19 inline tests at snapshot)
- **Crate:** `engine-verify`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `05ad76a64a1f97efe914a396c565999870c31786a848261836d47a8640ac4880`

## Canonical Lean file(s)

- [`lean/EvaluationSoundness.lean`](../../../../lean/EvaluationSoundness.lean)
- [`lean/ConfigurableScoring.lean`](../../../../lean/ConfigurableScoring.lean)
- [`lean/RustCorrespondence.lean`](../../../../lean/RustCorrespondence.lean)

## Capability covered

Fixed verdict and configurable relative scoring; try_rule/form_violation_count checked Option twins (rocket-fortify team2, panic wrappers unchanged).

## Explicit gap / refutation boundary

f64 arithmetic and profile parsing tested.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-verify
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
