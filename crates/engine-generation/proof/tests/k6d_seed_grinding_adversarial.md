# Proof certificate card — `crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-generation/tests/k6d_seed_grinding_adversarial.rs` (374 lines, 9 functions, 2 inline tests at snapshot)
- **Crate:** `engine-generation`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `a4bc6f110eded419a0aebab33d1f8a86d7a10c382adfceb3f23ea2dd8b6527d9`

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
  cargo test -p engine-generation
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
