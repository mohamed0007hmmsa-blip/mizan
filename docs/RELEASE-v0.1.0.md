# Mizan (ميزان) v0.1.0 — Release Notes

Homepage: <https://github.com/mohamed0007hmmsa-blip/mizan>

Status: **prepared, not yet tagged.** These notes describe the
v0.1.0 release as prepared in this repository (workspace version
`0.1.0`). The version tag, the release archives, and their
checksums are filled in at tagging time — see
[Checksums](#checksums-placeholder--fill-in-at-tagging-time)
below. Nothing in this file claims a tag or a GitHub Release
exists until one is visible on the homepage above.

Mizan is a fixed-ruler, proof-first engine that measures language
models' **general capabilities** textually through symbol-drawing
tasks. The ruler does not change between runs: tasks are generated
fresh from seeds, the ideal solution is constructed together with
the task, and a task enters headline measurement only when its
solution is *proven* unique. Tested models get no internet, no
tools, and no thinking limits; model score and harness score are
measured separately.

## What's in v0.1.0

- **Rust workspace of 10 crates** under `crates/`, each with a
  single responsibility: `engine-core`, `engine-rules`,
  `engine-generation`, `engine-text`, `engine-uniqueness`,
  `engine-verify`, `engine-complexity`, `engine-audit`,
  `engine-extensions`, `engine-cli`. (The workspace first shipped
  internally as nine crates; `engine-extensions` was added as the
  tenth before this release.) The repository root is the Cargo
  workspace root — there is no `rust/` subdirectory to enter.
  Runtime is std-only (normal dependencies only between the
  workspace's own crates); the sole external crate is proptest
  (MIT OR Apache-2.0), a dev-dependency of `engine-verify` that is
  never linked into the engine. Python (`engine/`, `equivalence*.py`)
  is internal only — the equivalence reference and measurement
  drivers, never a runtime requirement.
- **Fixed ruler with proven-unique tasks.** Constructive
  generation: a task and its ideal reference solution are generated
  together, and uniqueness is proven by deterministic forced
  propagation that scales to any size (with an exhaustive counter
  as the legacy path). Only confirmed tasks — ideal proven correct
  *and* uniqueness proven — enter headline numbers; unproven tasks
  are secondary diagnostics only. TASK ids and SEEDs are
  engine-private bookkeeping, never shown to the tested model and
  never required by scoring.
- **Task families:** symmetry, tiling, pyramid, irregular, and the
  combined symmetry_tiling / symmetry_irregular families, with
  multi-colour/multi-symbol content, in word and pure-symbol
  formats.
- **Semantic, custom, and compositional tasks.** Semantic drawing
  embeds knowledge/reasoning inside the drawing (know the answer,
  then plan its spatial rendering), separating knowing-but-
  misdrawing from drawing a wrong answer correctly. Custom input
  accepts a user-supplied question of any type together with its
  known correct answer, alongside seeded random questions the
  engine generates itself. Compositional tasks interweave letters,
  words, and full texts with symbols in one grid, verified as a
  whole composition, across languages and symbol types, with
  adjacency/meeting conditions.
- **Extensions** (`engine-extensions`): the extension contract and
  registry, noisy-channel tasks, mixed-language tasks,
  glyph-drawing, and noise-distorted letters — all still under the
  proven-unique-solution guarantee.
- **Scoring.** The headline binary verdict (1.0 if and only if the
  drawing is the unique solution and all rules are satisfied, else
  0.0) is reported together with content score, form score, error
  rates, and a closeness ordering, so a near-perfect answer
  measures differently from a far one. Drawing correctness and
  general-rule application are scored and reported separately.
  Adjustable relative-scoring profiles sit on top of the fixed
  verdict and cannot move it.
- **Batteries and leaderboard.** Stratified measurement batteries
  (comparable runs, difficulty adapting to find each model's
  ceiling; level is a first-class result) and a per-track
  leaderboard, so strength in one capability branch is not hidden
  by weakness in another.
- **Shortcut audit.** Nine no-global-planning shortcut baselines
  are measured per task and the score is reported with its audit,
  including shortcut-removed variants that expose memorization.
  The audit gain is a lower bound over those nine baselines, never
  over all shortcuts.
- **Lean proofs** (`lean/`, kept separate from the Rust engine):
  one linked structure (`Foundation.lean` shared helpers,
  `Master.lean` composing 47 of the 51 other modules; 4 standalone files compiled by the same script), covering the measurement
  claims in their exact conditional scope, including explicit
  refutations of the unconditional forms. Claim-by-claim matrix:
  `research/verification-matrix.md`; quality certificate:
  `research/quality-certificate.md`; audited proof totals:
  `lean/INDEX.md`.
- **Documentation and code maps** (`docs/`): architecture and
  dependency diagrams and an interactive 3D code map generated
  from the ten-crate workspace, each generated file documenting
  the tool that produced it. Entry points are listed in the
  README's Documentation section.
- **License:** Apache License, Version 2.0 only (see `LICENSE`).

## Quickstart

From a fresh clone, at the repository root (minimum Rust 1.87,
edition 2021):

```sh
cargo build
./target/debug/symbol-engine gen --seed 42 --family pyramid --size 7x7
```

See the README Quickstart for the full generate-then-score
walkthrough with exact expected output.

## Verification

Local quality gates (run from the repository root):

```sh
cargo build --all-targets
cargo test
cargo fmt --check
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
```

Proof check, one command from the repository root:

```sh
sh lean/build.sh
```

This compiles the whole Lean corpus as one linked structure
(Foundation first, Master last) and fails if any file fails to
compile or any `#print axioms` output mentions `sorryAx`.
Lean toolchain pin: `leanprover/lean4:v4.36.0`. That pin is to be
carried by the `lean-toolchain` file (placeholder until that file
lands in the repository); if the file is absent in your checkout,
select/install exactly that toolchain manually before running the
proof check. The proofs use no Mathlib and no `native_decide`.

**CI honesty:** a CI workflow running the local gates above is
prepared (`.github/workflows/ci.yml`), but its upload to GitHub
is currently blocked by the GitHub App's lack of workflow
permission. Until the workflow is visible and a run is green on
GitHub, **no GitHub Actions result is claimed** for this release;
the gates above are the locally run evidence, recorded in
`research/quality-certificate.md`. The Lean proof check and the
Python–Rust equivalence batteries are likewise not run by the
prepared Rust CI.

## Checksums (placeholder — fill in at tagging time)

No checksums are published yet, because no release archive exists
yet. **Do not ship this section with placeholder values.** At
tagging time, generate the real SHA-256 sums from the exact
artifacts being published and replace the `TBD` cells:

| Artifact | SHA-256 |
|---|---|
| `mizan-0.1.0.tar.gz` (source archive of tag `v0.1.0`) | TBD |
| `symbol-engine` binary (only if a binary is attached) | TBD |

How to produce them (from a clean checkout of the final tag):

```sh
# Source archive from the tag itself, so the checksum covers
# exactly what the tag points at:
git archive --format=tar.gz --prefix=mizan-0.1.0/ \
  -o mizan-0.1.0.tar.gz v0.1.0

# If (and only if) a prebuilt binary is attached to the release:
cargo build --release
cp target/release/symbol-engine ./symbol-engine

# Generate and then verify the sums file:
sha256sum mizan-0.1.0.tar.gz symbol-engine > SHA256SUMS
sha256sum -c SHA256SUMS
```

Notes:

- If the release relies on GitHub's automatically generated
  source archives instead of the `git archive` tarball above,
  download the archive from the published release first and
  checksum the downloaded file — never pre-fill a hash for an
  archive that has not been generated yet.
- Publish `SHA256SUMS` alongside the artifacts and paste the same
  values into the table above, replacing every `TBD`.
- A checksum proves the artifact matches what was published; it
  is not a signature and does not by itself prove authorship.

## What is claimed

- A **fixed ruler**: the same measurement rules across runs, with
  fresh seeded tasks from a combinatorially huge spec space, so
  memorizing specific tasks does not transfer.
- **Proven-unique headline tasks**: every task admitted to
  headline measurement carries a solution proven unique by
  construction (deterministic forced propagation, scaling to any
  size), generated together with its ideal reference answer.
- **Deterministic scoring**: the binary verdict is 1.0 if and only
  if the reply is the unique solution with all rules satisfied;
  content/form scores, error rates, and closeness are reported
  alongside it, never instead of it.
- **Conditional theory**: the Lean corpus proves the measurement
  claims in their exact conditional scope — including the
  necessary-gate direction (success without general capability
  gets provably harder/costlier as engine complexity and coverage
  grow) and explicit refutations of the unconditional forms.
- **Python–Rust equivalence** as tested evidence: the
  `equivalence*.py` batteries recorded in
  `research/quality-certificate.md` (ALL MATCH at certification
  time). This is tested, not proven.

## What is NOT claimed

- **Premise hH is unproven.** That held-out performance *is*
  general capability itself — rather than a mixture with narrow
  skill or schema-level memorization — is an explicitly named,
  unproven premise. The Lean corpus proves that no finite
  in-engine evidence package eliminates it; evidence for it can
  only accumulate over time. Mizan measures **general
  capabilities**, a necessary gate for general intelligence — it
  does not prove that a high score *is* general intelligence, and
  strong general capabilities are necessary, not sufficient, for
  it.
- **No superiority over other benchmarks is claimed.** Proving
  Mizan measures general intelligence *better* than other
  platforms would require many models measured, a preregistered
  comparison predicting real general performance better than the
  alternatives, stability across rounds, and independent
  reproduction. That empirical programme is not done yet.
- **No unbounded proof of the Rust binary.** The Lean theorems
  prove the mathematical model mirroring the algorithm structure,
  for all finite sizes, under named premises; correspondence to
  the Rust code is by construction plus equivalence/fuzz/property
  testing and bounded Kani model checking of the scoring core.
- **Uniqueness certification is sound, not complete.** Some tasks
  stall during certification; they are excluded from headline
  measurement rather than issued unproven.
- **Model results are one round, not a final ranking.** The
  2026-12-18 battery in the README is a single measured round with
  relay-identity and partial-coverage caveats; absolute scores
  fluctuate between rounds even when rankings hold.
- **No external replication or adoption is claimed yet**, and no
  GitHub Actions run is claimed until the prepared CI workflow is
  uploaded and visibly green (see Verification above).
- Repeated exams with low fluctuation prove "not luck", not pure
  intelligence; varied fresh tasks refute instance memorization,
  not schema-level memorization. Those limits are part of the
  design, stated here rather than certified away.
