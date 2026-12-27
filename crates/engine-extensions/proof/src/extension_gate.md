# Proof certificate card — `crates/engine-extensions/src/extension_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/extension_gate.rs` (1306 lines, 28 functions, 7 inline tests at snapshot)
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `8e4f5b3fd87b82e5c0ea54c4942b201d86d5116aea91b8cbe91ccad42db87bc4`

## Canonical Lean file(s)

- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)
- [`lean/AuditConditional.lean`](../../../../lean/AuditConditional.lean)
- [`lean/GateDirect.lean`](../../../../lean/GateDirect.lean)

## Capability covered

Mandatory anti-shortcut admission gate for nine gated branches (five grid + four language v2): prompt-only named baselines, fail-closed on unparseable prompt, no opt-out; old language branches explicitly not-gated. Direct-decision note (2026-12-23): registry/decision (9 branches, 86 baseline names, fail-closed unparseable 9/9, not-gated 5/5) modelled in lean/GateDirect.lean and differentially matched; stays partial-model because answer generators are outside the model.

## Explicit gap / refutation boundary

Bounds named baselines only (glyph 6, relational 6, nested 4, mosaic 5, chained-v5 22, noise-v2 10, mixed-v2 14, crosslingual-v2 10, distort-v2 9); stronger search, difficulty and validity not bounded.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
