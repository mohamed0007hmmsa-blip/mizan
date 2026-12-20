# Proof certificate card — `crates/engine-uniqueness/src/independent.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/independent.rs` (1472 lines, 38 functions, 7 inline tests at snapshot)
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `28b7ffb72412e1f0f589ad9bb527e3daeff0f54b0278e7b9eb2dad6698d2406c`

## Canonical Lean file(s)

- [`lean/Uniqueness.lean`](../../../../lean/Uniqueness.lean)
- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)

## Capability covered

Independent checker concept.

## Explicit gap / refutation boundary

Differential/fuzz evidence; not itself headline proof.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-uniqueness
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
