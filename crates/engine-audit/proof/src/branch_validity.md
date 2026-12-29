# Proof certificate card — `crates/engine-audit/src/branch_validity.rs`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `crates/engine-audit/src/branch_validity.rs` (17515 lines, 241 functions, 60 declared #[test] marker lines at snapshot (not a test count, not a bound))
- **Crate:** `engine-audit`
- **Correspondence level:** `empirical-only` — Executable tests/audits only; no theorem claim
- **Source SHA-256 at classification:** `a13b910c396234ecb4d5ccb9cd3626868455fd9f5d216785f710eec30ec176ad`

## Canonical Lean file(s)

- None. This segment makes no Lean theorem claim.

## Capability covered

Branch-validity leg of headline issuance (3042 lines, 32 inline tests): shipped-registry pointer-identity record must be Measured with declared component, named confounds each with own ablation evidence n>=200, chance source binding, Clopper-Pearson upper bound <=max(8%,chance+2pp), semantic-review attestation bound to validity_fingerprint, chance capped 4800bp, max 32 confounds/128-byte names (validity_leg/current_validity/recompute_chance_basis_points).

## Explicit gap / refutation boundary

lean/BranchValidity.lean exists as abstract model but FAILED verification 2026-12-28: lean 4.36.0 exit 1, maximum recursion depth at line 735, sorryAx present in output, so NOT listed as verified and level not raised; even if fixed it is abstract (CI upper bound carried abstractly, Rust caps bytes vs model chars, correspondence by mirrored definitions+Rust tests, not Rust=Lean); shipped registry Unmeasured 11/11; registration debt: not in lean/INDEX.md or proof-map; binding!=correctness (binding/fingerprint/obligation presence does not prove Rust correctness or Rust=Lean); external anchor pending (in-repo pin/anchor does not resist coordinated tree+pin rewrite; external publication/key decision pending); headline anti-cheat/memorization pass 0/11, headline refused 11/11.

This card does **not** prove that the compiled Rust binary equals any Lean
model. Correspondence evidence is what the capability/gap above name
(a Lean model only where named there) plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
  cargo test -p engine-audit
```

If the source hash changes, the `check_proof_map` gate fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards
```
