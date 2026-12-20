# Proof certificate card — `crates/engine-cli/src/ui.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/ui.rs` (2070 lines, 50 functions, 20 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `1891c42cf89529dce17dbe839aec04f03f7f29198e183b50952ad607170f9820`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

No Lean capability claimed.

## Explicit gap / refutation boundary

UI/security/provider behavior requires executable tests/audit.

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
