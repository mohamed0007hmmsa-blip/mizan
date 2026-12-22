# Proof certificate card — `crates/engine-extensions/src/extension_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/extension_gate.rs` (1224 lines, 28 functions, 7 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `7f176ef8e4ec96818db665796c873ae43690e85138c1bd41b5ff0abd4dcb21e9`

## Canonical Lean file(s)

- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)
- [`lean/AuditConditional.lean`](../../../../lean/AuditConditional.lean)

## Capability covered

Mandatory anti-shortcut admission gate for nine gated branches (five grid + four language v2): prompt-only named baselines, fail-closed on unparseable prompt, no opt-out; old language branches explicitly not-gated.

## Explicit gap / refutation boundary

Bounds named baselines only (glyph 6, relational 6, nested 4, mosaic 5, chained-v5 22, noise-v2 10, mixed-v2 14, crosslingual-v2 10, distort-v2 9); stronger search, difficulty and validity not bounded.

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
