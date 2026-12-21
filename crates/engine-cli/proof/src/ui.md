# Proof certificate card — `crates/engine-cli/src/ui.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-cli/src/ui.rs` (2742 lines, 71 functions, 28 inline tests at snapshot)
- **Crate:** `engine-cli`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `1188d2456ad2390d6b70df240217277229a26bd86dce29b9767fd045d7d673a4`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

No Lean capability claimed; per-process UI token, run cancel and page HTML escaping are tested behavior only (2026-12-21).

## Explicit gap / refutation boundary

UI/security/provider behavior requires executable tests/audit; token is a bearer secret in the printed URL, LAN use is plain HTTP, same-user malware is out of scope, escaping pins are source-shape tests not a browser-executed XSS proof, and a provider may still bill a cancelled in-flight request it already received.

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
