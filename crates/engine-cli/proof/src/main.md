# Proof certificate card — `crates/engine-cli/src/main.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/main.rs` (1724 lines, 46 functions, 8 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `ba919ca4932b0c030ccbd37249d77989822c19b33e412417ffd274df5adaca9f`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

No Lean capability claimed.

## Explicit gap / refutation boundary

CLI wiring tested; not theorem-proven.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-cli
  sh lean/build.sh
  python3 tools/check_proof_map.py
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
