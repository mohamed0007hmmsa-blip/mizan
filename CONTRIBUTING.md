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
  root (ten crates under `crates/`); the Python reference (`./engine/`),
  Lean proofs (`./lean/`), research notes (`./research/`) and runs
  (`./runs/`) sit at the same root. All commands below run from there.
- For anything larger than a small fix, open an issue first so the design
  can be agreed before code is written.
- By contributing, you agree that your contribution will be licensed under
  the Apache License, Version 2.0 (see `LICENSE`).

## The gates

Every pull request must pass all of the following locally. GitHub
Actions currently runs the Rust, equivalence, and Lean jobs; the
proof-map, organization, and Code Atlas checks below are additional
local gates until they are added to CI:

```sh
cargo build --all-targets
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
python3 tools/check_proof_map.py
python3 tools/check_organization.py
python3 tools/audit_claims.py  # blocking claim audit; facts in docs/FACTS.json
# Python tooling needs 3.11+ (tomllib); CI pins 3.12
python3 tools/test_code_atlas.py
python3 tools/test_publish_corrections.py
python3 tools/test_incident_protocol.py
python3 tools/incident_protocol.py --check-registry
```

- **Publishing improvements:** every finished proven/tested improvement
  is uploaded through `python3 tools/publish_corrections.py --evidence
  <packet>` (see `docs/AUTO_UPLOAD.md`): evidence packet with a
  proven/tested/measured/refuted basis and labelled assumptions, frozen
  manifest, full Lean/test/equivalence gate, whole-tree remote
  comparison, bounded push of changed files only from the frozen stage,
  exact readback, and CI checked on the pushed commit. Assumptions and
  hypotheses are never the basis of an upload and never claimed as
  proven. Never push unverified or partial work, and never leave a
  finished proven/tested improvement only in the local copy.

- **Incident memory:** before starting, generate the required
  checklist with `python3 tools/incident_protocol.py --checklist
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
  card regenerated with `python3 tools/check_proof_map.py --write-cards`.
  No segment may be claimed executable-proven.

- **Organization:** one canonical home per proof/helper (see
  `docs/CODE_ORGANIZATION.md`). Generic Lean lemmas live once in
  `lean/Foundation.lean`; family files import them instead of re-proving.
  `tools/check_organization.py` is a ratchet: exact duplicate Lean
  statements and full re-proof groups may fall, never rise.
- **Code Atlas:** the codebase is large; before changing a precise
  region, check its impact with `python3 tools/code_atlas.py
  --impact <file-or-symbol>` (see `docs/CODE_ATLAS.md`). Semantic
  edges are compiler-accurate only with `--run-scip`; approximate
  edges must never be quoted as exact. Compression candidates from
  the atlas are accepted only through the test/equivalence/Lean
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

- Run the Python–Rust equivalence checks (`equivalence*.py`, against
  the Python reference in `./engine/`) and report the actual output in
  your pull request. CI (`.github/workflows/ci.yml`) has three
  jobs — Rust gates, the equivalence batteries, and the Lean
  corpus (`sh lean/build.sh`) — but a green badge is not a
  substitute for reporting the actual output of the checks
  your change touches. There is no dependency-audit job in CI
  (`cargo audit` is a local check) and no release workflow on
  GitHub yet, so no prebuilt archive is claimed as published.
- Any intentional behavioral difference must be named explicitly, with
  the reason and the evidence that the new behavior is correct. Silent
  divergence is treated as a bug.
- Python is internal only (equivalence checks and measurement drivers);
  it must never become a runtime requirement of the engine.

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
