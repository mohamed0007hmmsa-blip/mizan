# Proof certificate card — `crates/engine-complexity/src/difficulty_asymmetry.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-complexity/src/difficulty_asymmetry.rs` (3013 lines, 82 functions, 17 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-complexity`
- **Correspondence level:** `bounded-formal` — Bounded harness/model evidence; rerun required
- **Source SHA-256 at classification:** `4e35905cb9d93c861863afde4a6fe4a6a0953e9cf6bea2069db82e5e8f615906`

## Canonical Lean file(s)

- [`lean/DifficultyAsymmetry.lean`](../../../../lean/DifficultyAsymmetry.lean)

## Capability covered

Three planted families HS-PARITY (invertible GF(2) system), PERM-REL (shuffled successor chain), PLAN-IRREV (planted layered path with greedy decoys), secret-seeded issuance, cheap-attacker battery and certificates.

## Explicit gap / refutation boundary

Diagnostic only; all have polynomial honest solvers, computational hardness != model difficulty, nothing proves a model fails. Plain generate() dictionary-reversible, must not issue. Lean companion abstract/restricted, not Rust equivalence. Headline refused (memorization ruler pass 0/11, fail 11/11); .

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-complexity
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
