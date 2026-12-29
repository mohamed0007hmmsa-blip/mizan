# Proof certificate card — `crates/engine-audit/src/eprocess.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/eprocess.rs` (695 lines, 32 functions, 9 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `9d2f8ba40ed35815085ead3647628dd90615e07c349be00900cf88265f5ff864`

## Canonical Lean file(s)

- [`lean/EProcess.lean`](../../../../lean/EProcess.lean)
- [`lean/EProcessDirect.lean`](../../../../lean/EProcessDirect.lean)

## Capability covered

Direct Lean mirror of every public item (EProcessDirect.lean, 23 theorems, 4 refute_*): constants, Premise/as_str, headline_eligible gate, Bernoulli/bounded constructors with refusal guards, update_bernoulli/update_bounded wrong-kind and out-of-range refusal, anytime_p, rejected, report bundle, bernoulli_factor_mean (mean at p0 exactly 1 general), bernoulli closed form, mixture_evalue weight check, e_bh rank/tie procedure; plus EProcess.lean validity theory (Markov, mixture, Ville, e-BH pointwise, refutations); differential vs executed Rust 9032 cases / 26983 fields 0 diffs (next8 team3).

## Explicit gap / refutation boundary

Model != executed Rust: correspondence differential-tested, not extracted; f64 modelled as exact Rat (rounding + non-finite guards differential-checked), log/exp boundary (exact E/maxE modelled, log fields checked as ln of exact values), validity conditional on per-stream factor premise E[factor|past]<=1 declared not discharged in replay, diagnostic-only, headline gate closed; e-BH FDR expectation combination not in core Lean (exact-checked sealed Python); max E is not an e-value; no sculpting leaf discharged (binding stays 28/73).

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit eprocess
  cargo run --locked -p mizan-gates-a --bin check_proof_map
  cargo run --locked -p mizan-gates-a --bin check_organization
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
