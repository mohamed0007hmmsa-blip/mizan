# Proof certificate card — `crates/engine-audit/src/eb_pooling.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/eb_pooling.rs` (800 lines, 27 functions, 14 inline tests at snapshot)
- **Crate:** `engine-audit`
- **Correspondence level:** `direct-model` — Lean model closely mirrors algorithm; Rust correspondence tested, not extracted
- **Source SHA-256 at classification:** `7d3b71859513e3335dfeb8ae4b1f0acd36e1cef5ff2cf6a4e512d919c309eada`

## Canonical Lean file(s)

- [`lean/EbPooling.lean`](../../../../lean/EbPooling.lean)
- [`lean/EbPoolingDirect.lean`](../../../../lean/EbPoolingDirect.lean)

## Capability covered

EB partial pooling diagnostic: Beta prior marginal MLE, shrunk rate (a+s)/(a+b+k), weight k/(k+a+b), Bernoulli-only refused, headline gate closed in code; EbPooling.lean 18 theorems/5 refutations; EbPoolingDirect.lean 47 theorems/5 refutations direct Rat mirror of every public item (exact pmf, clamp/penalty, Nelder-Mead step/selection/polish over supplied objective, report assembly); differential 2066 cases/10551 fields/0 failures (next10 team3).

## Explicit gap / refutation boundary

Model != executed Rust (differential-tested, not extracted; executed Rust = Lean 0/101): ln/exp/ln-gamma, NM objective evaluations, non-finite inputs, >2^53/overflow counts and {:.4} formatting are named boundaries; exchangeability assumed, family/surface structure ignored, plug-in no interval; gain empirical (next8 Brier 0.1952 vs raw 0.2610) not per-cell guarantee; diagnostic-only headline closed; binding 28/73.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit eb_pooling
  sh lean/build.sh
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
