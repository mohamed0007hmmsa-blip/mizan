# Proof certificate card — `crates/engine-verify/tests/proptest_scoring.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-verify/tests/proptest_scoring.rs` (1319 lines, 26 functions, 14 inline tests at snapshot)
- **Crate:** `engine-verify`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c304d4969d367a939d43b0e05ba540ba0bee535043c80bc088e772550c8613c3`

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
  cargo test -p engine-verify
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
