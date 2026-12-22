# Proof certificate card — `crates/engine-complexity/src/shortcut_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/shortcut_gate.rs` (3230 lines, 101 functions, 18 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `7d5602292f86ca1122455ba0e9d597dfbdec31004fc5a75d6302b79548dcc4ca`

## Canonical Lean file(s)

- [`lean/AuditConditional.lean`](../../../../lean/AuditConditional.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)

## Capability covered

Audit/admission conditional bounds; uniqueness re-proof at admission (2026-12-21 audit).

## Explicit gap / refutation boundary

Named baselines only; unknown shortcuts empirical.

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
