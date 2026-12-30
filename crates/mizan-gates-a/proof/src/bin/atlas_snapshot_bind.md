# Proof certificate card — `crates/mizan-gates-a/src/bin/atlas_snapshot_bind.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/mizan-gates-a/src/bin/atlas_snapshot_bind.rs` (4191 lines, 89 functions, 14 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `mizan-gates-a`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `c01cc4b2c444c68b4adccd5d7554c4dbebf59b5bc6ef9968371cf63627e7bda2`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Atlas snapshot binding tool (rungs atlasdepth14/15, 2026-12-29): content-addressed immutable snapshot of the locked 42-file bound set (36 denominator segments plus 6 bound artifacts), verify and integrate-check against a named fingerprint with tamper/drift classes refused by name, deterministic obligation-candidate generation from snapshot bytes only with call-graph-guided test selection (distance 1 or 2 through a unique-leaf intermediate, duplicate leaves never guessed, up to one planted mutation per enumerated class per fn), and verify-flips mechanically deriving the counted flip set from candidate/flip records and per-leg output files, refusing forged-id, survivor-as-counted, equivalent-mutant, renamed-duplicate, unflipped, compile-error-as-fail, cap-exceeded, duplicate-record, hash-mismatch and baseline-excluded-counted records by name; std-only, fail-closed, external_anchor null pending Mohamed, headline pass 0/11 fail 11/11 refused.

## Explicit gap / refutation boundary

No Lean model; empirical tests only. A snapshot proves only that the exact bound bytes were copied and have not changed since; binding is not correctness and not Rust=Lean, snapshot-green is not live-green, a killed mutant shows one named test notices one planted fault in one fn and nothing more, call-graph reachability is a selection rule not proof the test exercises the faulted line, and coordinated rebind of snapshot plus every recorded fingerprint is undetectable while external_anchor is null pending Mohamed.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p mizan-gates-a --bin atlas_snapshot_bind --test atlas_snapshot_bind
  cargo run --locked -p mizan-gates-a --bin check_proof_map
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
