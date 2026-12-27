## Summary

<!-- What this change does and why. One concern per pull request. -->

## Scope

- Crates / files touched:
- Files outside the change's scope, and why they had to change:
  <!-- One file, one owner: do not edit another change's or proof
       round's files without saying so here. -->

## Gates

Paste the actual output (or confirm CI) for each gate. Do not summarize
from memory; numbers are re-read from real output.

- [ ] `cargo fmt --check`
- [ ] `cargo clippy --all-targets -- -D warnings`
- [ ] `cargo test`
- [ ] `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps`

## Equivalence

- [ ] Rust direct tests checks run (`cargo test --workspace --all-targets`), output
      attached, **or** this change cannot affect generation, scoring,
      parsing, or task semantics (explain why below).
- Intentional behavioral differences, if any, and the evidence the new
  behavior is correct:

## Refutations attempted

<!--
Mandatory. Counterexamples, edge cases, shortcut baselines, or Lean
refutations tried against this change's claims — including ones that
succeeded. A change with zero refutations attempted will be challenged.
For Lean: confirm `#print axioms` shows no `sorryAx` and no empirical
axiom is used by any proof.
-->

## Claims and limits

<!--
State exactly what is now proven, under which conditions; what is
refuted; what remains open or partial. No claim beyond the evidence.
Confirm: only proven-unique tasks enter headline numbers, TASK/SEED
never reach a tested model or scoring, and model vs. harness scores
stay separate.
-->

## Incidents / unverified parts

<!-- Failed checks, skipped tests, anything not verified. Disclose,
     do not hide. Write "none" only if true. -->
