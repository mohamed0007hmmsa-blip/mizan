# Contributing to Mizan

Thank you for your interest in Mizan (ميزان). Mizan is a fixed-ruler,
proof-first engine for measuring language models' general capabilities
textually. Contributions are welcome, but the project's standard is
unusual and strict: **no claim beyond the evidence.** A change that makes
the engine faster but a measurement claim weaker will not be merged; a
change that refutes one of our own claims, with proof, is especially
welcome.

## Before you start

- Read `README.md` and `ARCHITECTURE.md` to understand the crate layout
  and the measurement rules. The repository root is the Cargo workspace
  root (seventeen crates under `crates/`); the Python reference
  (`./engine/`) was deleted, and Lean proofs (`./lean/`), research
  notes (`./research/`) and runs (`./runs/`) sit at the same root. All commands below run from there.
- For anything larger than a small fix, open an issue first so the design
  can be agreed before code is written.
- By contributing, you agree that your contribution will be licensed under
  the Apache License, Version 2.0 (see `LICENSE`).

## The gates

Every pull request must pass all of the following locally. GitHub
Actions runs the Rust, Rust-direct, Lean, and traceability-gate
jobs (proof-map, premise, organization, claims as Rust binaries);
the Code Atlas checks below are an additional local gate:

```sh
cargo build --all-targets
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
cargo run --locked -p mizan-gates-a --bin check_proof_map
cargo run --locked -p mizan-gates-a --bin check_organization
cargo run --locked -p gates-b --bin audit_claims -- --source .  # blocking claim audit; facts in docs/FACTS.json
cargo test --locked -p mizan-atlas-tools -p mizan-publish-tools -p mizan-seal-incident
cargo run --locked -p mizan-seal-incident --bin incident_protocol -- --check-registry
```

- **Publishing improvements:** every finished proven/tested improvement
  is uploaded through `cargo run --locked -p mizan-publish-tools --bin publish_corrections -- --evidence
  <packet>` (see `docs/AUTO_UPLOAD.md`): evidence packet with a
  proven/tested/measured/refuted basis and labelled assumptions, frozen
  manifest, full Lean/direct-Rust-test gate, whole-tree remote
  comparison, bounded push of changed files only from the frozen stage,
  exact readback, and CI checked on the pushed commit. Assumptions and
  hypotheses are never the basis of an upload and never claimed as
  proven. Never push unverified or partial work, and never leave a
  finished proven/tested improvement only in the local copy.

- **Incident memory:** before starting, generate the required
  checklist with `cargo run --locked -p mizan-seal-incident --bin incident_protocol -- --checklist
  --file-pattern '<pattern>' --claim-type <type>` and satisfy every
  relevant control in `docs/INCIDENT_REGISTRY.json` (see
  `docs/INCIDENT_PROTOCOL.md`). A new incident is registered in the
  same change that fixes it, with at least one machine-checkable
  control. "Reviewed" without denominator, independent verifier and
  control evidence is not a result.
- **Proof map:** every Rust segment has an adjacent certificate card
  under `crates/<crate>/proof/` (see `proof-map/README.md`). Changing a
  source file changes its hash and fails this gate until the segment is
  re-read, reclassified honestly in `proof-map/proof-map.json`, and its
  card regenerated with `cargo run --locked -p mizan-gates-a --bin check_proof_map -- --write-cards`.
  No segment may be claimed executable-proven.

- **Organization:** one canonical home per proof/helper (see
  `docs/CODE_ORGANIZATION.md`). Generic Lean lemmas live once in
  `lean/Foundation.lean`; family files import them instead of re-proving.
  The Rust `check_organization` gate is a ratchet: exact duplicate Lean
  statements and full re-proof groups may fall, never rise.
- **Code Atlas:** the codebase is large; before changing a precise
  region, check its impact with `cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root .
  --impact <file-or-symbol>` (see `docs/CODE_ATLAS.md`). Semantic
  edges are compiler-accurate only with `--run-scip`; approximate
  edges must never be quoted as exact. Compression candidates from
  the atlas are accepted only through the direct-Rust-test/Lean
  gate, never by mechanical deletion.
- **Format:** `cargo fmt` clean; do not hand-format against rustfmt.
- **Clippy:** zero warnings. Fix the code rather than adding `#[allow]`;
  if an allow is genuinely correct, justify it in a comment.
- **Tests:** the full suite passes, and new behavior comes with new tests.
  A bug fix comes with a regression test that fails without the fix.
- **Docs:** public items are documented; `cargo doc` builds with no
  warnings. Documentation must state exact conditions and limits, not
  approximations.

## Equivalence

The Rust engine must remain equivalent to the reference behavior it
replaces. If your change touches generation, scoring, parsing, or any
task semantics:

- Run the direct Rust tests (`cargo test --workspace
  --all-targets`; the Python reference and its `equivalence*.py`
  harnesses were deleted) and report the actual output in
  your pull request. CI (`.github/workflows/ci.yml`) has four
  jobs — Rust gates, the direct Rust test batteries, the Lean
  corpus (`sh lean/build.sh`), and the traceability gates (Rust
  gate binaries) — but a green badge is not a
  substitute for reporting the actual output of the checks
  your change touches. There is no dependency-audit job in CI
  (`cargo audit` is a local check). Release `v0.1.2` carries
  Linux and Windows builds with checksums; macOS is deferred.
- Any intentional behavioral difference must be named explicitly, with
  the reason and the evidence that the new behavior is correct. Silent
  divergence is treated as a bug.
- Python is internal only (`lean/*.sh` helpers, examples, and
  research/measurement drivers); it must never become a runtime
  requirement of the engine or its gates.

## One file, one owner

- Keep changes scoped: one concern per pull request, and do not edit
  files owned by another in-progress change or another proof round.
- If your change must touch a file outside its scope, say so in the pull
  request description and explain why.
- Never overwrite another contributor's work. If a conflict arises,
  resolve it by discussion, not by replacing their content.

## Refutations are mandatory

Mizan's claims are labelled proven, refuted,
partial-with-conditions, or open-needs-experiment; there is no
unlabelled "probably true" category.

- Any new measurement or proof claim must be accompanied by an explicit
  attempt to refute it: counterexamples, edge cases, shortcut baselines,
  or a Lean refutation where applicable. A round of work with zero
  refutations attempted is suspicious and will be challenged in review.
- For Lean work: no theorem counts as proven while `#print axioms` shows
  `sorryAx`, and no empirical axiom may be used by a proof. State every
  condition explicitly; label partial results as partial.
- Only tasks with a proven ideal solution **and** proven uniqueness may
  enter measurement. Uncertified measurement tasks are refused or
  reseeded; there is no non-unique measurement branch. Manual user
  tests are separate, always `headline: false`, and must be labelled
  as such. Internal rejection tests are not measurement tasks.

## No claim beyond evidence

- Report numbers re-read from actual files and test output, never copied
  from a summary — including your own.
- State limits plainly: what is proven, under which exact conditions;
  what is refuted; what is open and needs experiment.
- Do not describe a proof as a built system, a conditional result as
  unconditional, or a diagnostic as a headline measurement.
- If a check fails, a test is skipped, or a result could not be verified,
  disclose it in the pull request. Incidents are reported, not hidden.

## Measurement rules that contributions must not break

- The ruler is fixed: fresh tasks every run, generated from seeds, from a
  combinatorially huge spec space. No change may make tasks memorizable
  or the ruler drift between runs.
- TASK ids and SEEDs are engine-private bookkeeping. They must never be
  shown to a tested model and never required by scoring.
- Tested models get no internet, no tools, and no thinking limits. Model
  score and harness score stay separate, with harness gain reported as
  its own number.
- Scoring is mechanism-neutral: only the final answer and rule
  compliance are scored, never the generation process.
- Cells are symbols and patterns, not written words, in the native
  format.

## Pull requests

- Fill in the pull request template completely, including the gate output
  and the refutations attempted.
- Keep the diff reviewable. Large mechanical changes (formatting,
  renames) go in their own pull request, separate from behavior changes.
- Respond to review by addressing the evidence, not by restating the
  claim. If a reviewer refutes part of the change, that is the system
  working as intended.

## Code of conduct

Participation is governed by `CODE_OF_CONDUCT.md`. Security issues are
reported privately as described in `SECURITY.md` — never in a public
issue.
