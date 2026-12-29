# Proof certificate card — `crates/engine-extensions/src/fairness.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-extensions/src/fairness.rs` (778 lines, 26 functions, 5 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-extensions`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `b87ebb2cb4a3deaa56e6e7c7558ffa9f164f0c6a9a2e1f91c112f18cb2dff2b9`

## Canonical Lean file(s)

- [`lean/FairnessDirect.lean`](../../../../lean/FairnessDirect.lean)
- [`lean/FairnessArchitecture.lean`](../../../../lean/FairnessArchitecture.lean)
- [`lean/FairnessFix.lean`](../../../../lean/FairnessFix.lean)

## Capability covered

Direct step-for-step Lean model (lean/FairnessDirect.lean, 29 theorems, 11 refutations) of the pure logic: is_header_line, derive_format_spec (all 5 fields), strip_answer_form (3 languages, tri loop, earliest-terminator cut, legacy fallback), whitespace variants/declared equivalence, rule mutations, score_with_equivalence decision, fairness_gate check/violation assembly (every branch/order), FNV-1a fingerprint over bytes, exact Rust lines/trim/split_whitespace (25 Pattern_White_Space codepoints)/consecutive-dedup semantics; skeleton never prints a content line and gate certifies only at zero violations with exact ideal, both proven. Differentially matched vs executed Rust: 2,810 fairness rows x 12 fields + 540 fairness-gate rows, all matched (team-B harness 4,386/4,386 total, 2026-12-23). Single-source TaskSpec deriving prompt format block, declared equivalence and fairness certificate.

## Explicit gap / refutation boundary

Declared unmodelled parts: the three natural-language answer-form block texts literally (block is an opaque parameter; render = block ++ rules and prompt completeness as exact equality are modelled), UTF-8 encoding of parts before fingerprinting, scorer outcomes abstracted to milliunits in the decision model. Branch rules semantically determining the ideal and English unambiguity are named premises, not proven; gate does not prove semantic determinacy (refuted in FairnessDirect); terminator inside block cuts early (documented mechanism limit). Model != executed Rust: correspondence differentially tested on a systematic sample of an infinite string space, not extracted; executed Rust = Lean still 0/90 (lean/CorrespondenceGap.lean proves finite differential testing cannot close it).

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
