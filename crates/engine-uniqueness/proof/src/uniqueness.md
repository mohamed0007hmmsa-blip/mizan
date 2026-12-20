# Proof certificate card — `crates/engine-uniqueness/src/uniqueness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-uniqueness/src/uniqueness.rs` (3545 lines, 55 functions, 7 inline tests at snapshot)
- **Crate:** `engine-uniqueness`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `eed0a05d50dcb91ecd680da3c0668dfa247e366b8dd357f07d32e032bc88bedd`

## Canonical Lean file(s)

- [`lean/Uniqueness.lean`](../../../../lean/Uniqueness.lean)
- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/CodeCertificate.lean`](../../../../lean/CodeCertificate.lean)

## Capability covered

Exactly-one checker and admission gate models.

## Explicit gap / refutation boundary

Certificate/Rust data forgery requires re-verification.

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
