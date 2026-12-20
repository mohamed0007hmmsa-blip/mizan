# Proof certificate card — `crates/engine-complexity/tests/shortcut_gate_adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/tests/shortcut_gate_adversarial.rs` (372 lines, 8 functions, 6 inline tests at snapshot)
- **Crate:** `engine-complexity`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `7123d11b18e7ceda6a6e2f49a60c891eb5169576cd6c9fd0123952fcfb117b83`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Executable regression/property evidence.

## Explicit gap / refutation boundary

Tests sample behavior; they do not prove whole program.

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
