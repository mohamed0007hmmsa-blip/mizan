# Proof certificate card — `crates/engine-extensions/src/lang_v4.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/lang_v4.rs` (4026 lines, 114 functions, 6 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `f1116d36c5ffc4f829cf3e14898c896f65dadaf9d7209f5e7e16c28a1964dff0`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Language-branch v5 redesign (2026-12-28) replacing v4 semantics under legacy registered names (noise-channel-v4, mixed-language-v4, crosslingual-invariance-v4, noise-distort-letter-v4): meaning-dependent composition — fresh operator definitions as small natural-language programs (base rule + exception/negation/quantifier scope + quantified adjustment + optional negated contrast/distractor, shuffled clauses), shuffled-sentence discourse with ordinal/relational application order, negated decoys; certificate re-checks from prompt only that semantic features are active. Named gate baselines: component-blind phrase table, keyword-slot positional, base-only, mention-order, negation-blind, v4 partial-ignore/MAP/copy/constant. All four diagnostic, headline=false. File grew 2287->3913 lines; card's 'v4 fresh lexicon/composed ops' describes the killed design (component-blind parser scored 400/400).

## Explicit gap / refutation boundary

No Lean mirror; executable tests + measured remeasurement only — real generator/scorer logic, not an interface segment. No real-model evidence yet; a parser that composes clause semantics is the honest class measured, not a defeated cheat. Legacy -v4 names pending coordinator rename. Headline 0/11 refused.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-extensions
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
