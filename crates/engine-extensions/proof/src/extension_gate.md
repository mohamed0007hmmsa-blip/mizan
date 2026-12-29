# Proof certificate card — `crates/engine-extensions/src/extension_gate.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/extension_gate.rs` (3616 lines, 53 functions, 18 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `partial-model` — Lean proves governing conditions/bounds; concrete Rust behavior partly tested
- **Source SHA-256 at classification:** `cd408754b0759c2067aa55a9f5b4a8f33d15f97e0acc188af5a7dd79565bf01c`

## Canonical Lean file(s)

- [`lean/UniqueAdmission.lean`](../../../../lean/UniqueAdmission.lean)
- [`lean/NecessaryGate.lean`](../../../../lean/NecessaryGate.lean)
- [`lean/AuditConditional.lean`](../../../../lean/AuditConditional.lean)
- [`lean/GateDirect.lean`](../../../../lean/GateDirect.lean)

## Capability covered

Mandatory anti-shortcut admission gate, now far wider than the card's nine branches (1306->3616 lines): five grid branches, four language-v2, four language-v4/v5 branches (partial-ignore/MAP/copy/constant ablations; component-blind template ceiling declared residual, headline=false), and (2026-12-28) the four OLD language branches gated with set-valued memorized-template baselines (distort v1 memorized-template-dataset; noise v1 template-decode-solve returning every pattern candidate; mixed/crosslingual v1 memorized-template-dataset over every matching entry/language plan) — issuance refused if ANY candidate is scorer-equivalent to the ideal, fail-closed on unparseable prompt, no opt-out. Gating does not admit old branches to headline (headline=false, excluded).

## Explicit gap / refutation boundary

Lean (UniqueAdmission/NecessaryGate/AuditConditional/GateDirect) models the earlier registry/decision only; the v4 and old-v1 set-valued baselines and most baseline names are unmodelled. Bounds named baselines only; stronger search, difficulty and validity not bounded. Headline 0/11 refused.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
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
