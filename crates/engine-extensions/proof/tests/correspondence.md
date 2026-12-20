# Proof certificate card — `crates/engine-extensions/tests/correspondence.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/tests/correspondence.rs` (320 lines, 10 functions, 6 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c3635f429d1e34acffac62398d5a2d80f3395b9367439db6d43053c91ceb4352`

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
  cargo test -p engine-extensions
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
