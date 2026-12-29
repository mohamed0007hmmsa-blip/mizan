# Mizan (ميزان) — two engines in one project

> **Diagnostic today — headline refused.** Anti-cheat gate pass
> **0/11** branches (fail 11/11, unknown 0/11 in the product
> registry), so no headline score is issued; every number is
> diagnostic. Sculpting 28/73, conditions 0/12 fully guaranteed.

| Engine | What it does | Start |
|---|---|---|
| **Mizan** | Fixed-ruler measurement of language models | [Try Mizan](#try-mizan) · [See one task](#see-one-task) |
| **Atlas** | Code + Lean proof + complete explanation binding | [Code Atlas](docs/CODE_ATLAS.md) · [Triple binding](docs/atlas-triple-binding.md) |

**Start here:** [Architecture](ARCHITECTURE.md) ·
[Lean index](lean/INDEX.md) ·
[Verification matrix](research/verification-matrix.md) ·
[Roadmap](ROADMAP.md) · [Contributing](CONTRIBUTING.md)

Separate releases are planned as `mizan-v*` and `atlas-v*` tags
with their own notes, checksums, changelog, and compatibility
matrix; separation is not claimed until those artifacts exist.
Results must record the Mizan and Atlas versions used.

This repository contains **two engines**, built from the same
generalized idea (typed relations, deviation from a proven ideal,
and impact of a change):

1. **Mizan, the measurement engine.** It measures language models
   with a fixed ruler: it generates a fresh text task from a seed,
   constructs the ideal answer together with the task, and scores
   the model's reply deterministically. No language model judges
   another model. The model receives the task text only — never
   the ideal, the seed, or the task id.
2. **Atlas (أطلس), the code engine.** It applies the same ideas to
   software itself: a typed relation graph over code, its Lean
   proofs, and generated explanations, so a reader (human or model)
   can see what connects to what, what a change would touch, and
   where reality departs from the declared architecture. Its
   triple binding ties each registered code segment to its bound
   Lean proof (where one is bound; unbound segments are declared)
   and a deterministic explanation complete over extracted facts: change any one
   and the binding breaks until all three agree again
   (`docs/atlas-triple-binding.md`, `docs/CODE_ATLAS.md`).

## Words used here, in plain terms

- **Ideal:** the one accepted answer (or one declared
  acceptance/equivalence class), constructed and certified with
  the task. A task enters headline measurement only when a
  certificate proves that ideal is unique.
- **Verdict:** `1` only for a complete correct reply; otherwise
  `0`. Content (what the reply says) and form (layout/format
  defects) are reported separately beside the verdict.
- **Headline measurement:** the fixed, comparable measurement —
  the score that would be published as *the* result.
- **Diagnostic:** an exploratory or adaptive test used to find a
  ceiling, an error pattern, or a cheat. Diagnostics never enter
  headline scores.
- **Fixed ruler:** the verdict, ideal, and task rules do not change
  to flatter a model. Clarified prompt wording, a changed task
  distribution, or a scoring-profile change is a different ruler
  version and must be labelled; old and new scores are not silently
  merged.
- **Sculpting (نحت الشروط):** breaking the big claim "this score
  measures general capabilities" into small conditions, then
  proving or refuting each one until what is left is explicit.
- **General capabilities, not certified general intelligence:**
  strong performance is evidence for general capabilities and a
  necessary gate, not a sufficient certificate. Premise `hH` —
  held-out performance is general capability itself rather than
  narrow skill or schema memorisation — remains explicit and
  unproven.

## Honest status today: headline refused

**No headline score is issued today.** The anti-cheat /
memorization gate (`docs/ANTICHEAT_GATE.md`,
`crates/engine-audit/src/anticheat_gate.rs`) currently records
**pass 0/11 branches, fail 11/11, unknown 0/11** — so headline
issuance is **refused for 11/11 branches**. The CLI leaderboard
report calls `engine_audit::headline::require_current_headline`
for every branch before printing and, on refusal, prints the
per-branch reasons and labels the whole report diagnostic /
non-headline. Every number produced today is therefore a
diagnostic measurement, not a headline measurement, until each
branch passes the gate with product-scope evidence.

The proof claim is likewise partial, stated exactly:
**sculpting 28/73** conditions discharged (a share of conditions,
not a probability that general intelligence is measured), and
**0/12** top-level conditions fully guaranteed. Lean proves
stated mathematical models under named premises and includes
refutations; it does not by itself prove the Rust executable
correct on every input, and it does not prove a score equals
general intelligence. No independent reproduction or external
adoption is claimed yet. The project is licensed under
Apache-2.0 only (see License at the end).

Current Mizan tracks include symbol drawing, semantic and
compositional drawing, noisy and mixed-language decoding, letter
distortion, dynamic relational rules, nested and mosaic tasks,
custom questions with a known answer, cross-lingual variants,
and READ descriptions. Manual user tests and adaptive attack
rounds are separate diagnostic tools; they do not enter the
headline score.

The measurement protocol is raw-model measurement: no internet, no
tools, and no thinking limit for the tested model. Disclosure: the
local UI route currently caps each provider call at 120 seconds and
sends temperature 0, and one built-in provider preset (Perplexity)
is search-grounded; results through those settings are labelled
model-as-reached and do not by themselves satisfy the no-limit,
no-tools protocol. A provider or
relay may still add hidden instructions or limits, so results are
labelled as model-as-reached through that route. Model score and
harness gain are reported separately.

## See one task

Mizan writes a fresh task, constructs its ideal answer at the same time,
and certifies the ideal is the only accepted answer before the task is
used (`unique: true` in the engine output for this task). The model
sees only the task text — never the ideal, the seed, or the id. The
example below is verbatim engine output
(`symbol-engine gen --seed 7 --family symmetry --size 5x5`), not
hand-written; the seed is shown here only so you can regenerate it.

Task the model receives:

```text
Draw on a 5 by 5 grid of blocks, x from 0 to 4 left to right, y from 0 to 4 top to bottom. The base shape family is rectangle solid; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require. Use only these symbols: -, *, #, +. Use only these colours: red, blue, green, yellow. General rules: Exactly 19 blocks hold color yellow. Exactly 19 blocks hold symbol -. The filled blocks are divided equally among color yellow, 19 each. The filled blocks are divided equally among symbol -, 19 each. The rectangle from x=4, y=0 to x=4, y=2 is empty. The block at x=0, y=4 must be yellow -. The block at x=1, y=0 must be yellow -. The block at x=1, y=4 must be yellow -. The drawing is symmetric across the vertical axis. There is exactly one drawing that satisfies all the rules. ANSWER FORM (exact): answer with ONLY the drawing: 5 lines in top-to-bottom order, each line 5 cells separated by commas with no spaces; each cell is colour=symbol, or . for an empty cell. No explanation, no other text, no code fence. Requested exact form: no blank lines, no leading or trailing spaces, no trailing newline. (Declared scoring equivalence: blank lines or leading/trailing whitespace alone never change correctness — form defect only.) Skeleton: one line of 5 comma-separated cells, repeated 5 times.
```

Ideal answer, constructed and certified with the task:

```text
.,yellow=-,yellow=-,yellow=-,.
.,yellow=-,yellow=-,yellow=-,.
.,yellow=-,yellow=-,yellow=-,.
yellow=-,yellow=-,yellow=-,yellow=-,yellow=-
yellow=-,yellow=-,yellow=-,yellow=-,yellow=-
```

![Rendering of the example task ideal grid](docs/example-task.svg)

The image is a rendering of that ideal grid, generated from the same
engine output; it is not a UI screenshot. Scoring is deterministic:
verdict 1 only for a complete correct reply, otherwise 0, with content
error and form defects reported separately. No language model judges
another model. While the anti-cheat gate passes 0 of 11 branches (fail 11/11, unknown 0/11),
every number Mizan prints today is diagnostic, not a headline score.

## Try Mizan

**Prebuilt builds exist:** the GitHub Releases page carries
`v0.1.2` with Linux and Windows builds and checksums attached
(macOS is deferred to a later release). Do not trust a build
from another source. This tree is prepared as `v0.1.3`
(workspace version 0.1.3) but `v0.1.3` is **not yet published**
as of 2026-12-29; `v0.1.2` remains the latest published release
until the upload/release gate completes.

Mizan also runs from a clone, which needs Git and Rust
1.88 or newer. Python is not needed to run the engine or its
gates: the former Python tools under `tools/` were converted to
Rust binaries in the workspace crates (`mizan-gates-a`,
`gates-b`, `mizan-atlas-tools`, `mizan-publish-tools`,
`mizan-seal-incident`, `mizan-small-tools`), differential-tested
against the Python originals. This repository tree contains
no `.py` files: Python appears only in the score-input
wrapping example below and inside the `lean/*.sh` helper
scripts; research/measurement driver scripts live outside
this tree and are not part of the published repository.
Provider calls from
the UI use the system `curl` program for HTTPS; the engine
runtime itself links only the Rust standard library (the UI
shells out to system `curl` for provider calls and to the OS
browser opener; those are external programs, not linked code).

- **Linux/macOS:** `./install.sh`
- **Windows PowerShell:** `.\install.ps1`

The install script runs Cargo (reusing build artifacts when
nothing changed) and tries to open the easy UI at
`http://127.0.0.1:7878`. In the UI, connect a remote
OpenAI-compatible provider with your own key, a local model, or the
no-key demo; choose difficulty and task count; then watch the live
score and the final strength and weakness report.

Provider detection is a convenience, not a guarantee. If you enter a
provider URL, Mizan uses it to infer the API base URL. If you enter
only a key, it may infer the provider from the key prefix. You can
always enter the base URL manually. Model lists can be filtered to
free, paid, or all models; “all” includes models whose price is
unknown. Classification uses pricing fields when present, a
`:free` model id, and localhost as free; known paid-provider
defaults may be labelled paid, while other unpriced models stay
unknown rather than being guessed free. The server keeps your key
in process memory only and does not write it to disk or logs;
disconnecting or stopping erases the server's stored copy, not
copies in your browser or at the provider.

The `v0.1.2` Linux/Windows builds need no programming or Rust;
macOS users build from a clone until that build is published.

## Current status and limits

- **Implemented:** the Rust engine, CLI, local UI, stratified
  batteries, deterministic scoring, error-pattern diagnostics, and
  the Code Atlas described below.
- **Proofs:** Lean proves stated mathematical models under named
  premises and includes refutations. Lean does not by itself prove
  that the Rust executable is correct in every input, and it does
  not prove that a score equals general intelligence.
- **General capabilities, not certified general intelligence:**
  strong performance is evidence for general capabilities and a
  necessary gate, not a sufficient certificate. Premise `hH` —
  held-out performance is general capability itself rather than
  narrow skill or schema memorisation — remains explicit and
  unproven.
- **External evidence:** no independent reproduction or external
  adoption is claimed yet. Difficulty calibration, ranking
  stability, and transfer still need accumulated external evidence.
- **CI:** GitHub Actions runs Rust, Rust direct tests, Lean, and
  traceability-gate jobs (the Rust gate binaries). A green run
  proves repeatability on that commit, not measurement validity. Check the Actions page for the exact commit
  you are reading.
- **Code size is not the claim:** the codebase is large and complex,
  so the project ships a Code Atlas that applies the same generalized
  relation, deviation, and impact ideas to its own code. Accuracy of
  measurement and analysis comes first; speed is evaluated after it.

## The second engine: Atlas, and the tooling around it

Atlas is the second engine in this project (see the top of this
README): the measurement engine's own generalized algorithm
applied to code, proof, and explanation. Around it sits the
tooling that keeps a codebase this size honest:

- **Code Atlas** (`cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root .`,
  `docs/CODE_ATLAS.md`):
  a typed multilayer relation graph over the code — structure,
  declared dependencies, semantic definition/reference edges
  (compiler-accurate via rust-analyzer SCIP when supplied,
  labelled approximate otherwise), proof-card links as a
  first-class dimension, duplication/compression candidates, and
  derived change impact per dimension — with deviation from the
  declared architecture, stable numeric line/token identity, and
  compression accepted only through tests + Lean
  spec preservation. Its abstract laws and refutations are proven
  beside the tool in `tools/code-atlas/CodeAtlasProofs.lean`
  (195 theorems; not counted in the measurement proof corpus).
  It is generalized by a simple `code-atlas.toml` config to any
  Rust + Lean 4 project and was measured inertly on external
  verification/critical-cryptography repositories (reports under
  `research/code-atlas-*-20261220/`). Honest limits: it is the
  widest integrated view here, not the most accurate specialist
  at every function — semantic precision is inherited from
  rust-analyzer, pattern similarity is a coarse signal, and it
  proves nothing about general intelligence.
- **Atlas triple binding** (`docs/atlas-triple-binding.md`):
  each registered code segment is bound to its Lean proof where
  one is bound (72/164 prototype segments had none, declared) and
  a deterministic English explanation generated from extracted
  facts, with completeness over extracted facts (not all semantic
  detail) as a hard gate; any
  change to code, proof, explanation, or assumptions breaks the
  binding and is refused until they agree again. Measured on the
  isolated prototype registry: 164/164 segments, 11,562/11,562
  extracted facts covered, deletion/code/proof/explanation/
  assumption/swap mutations rejected (164/164, proof mutations
  92/92 where a Lean file is bound; 72/164 segments have no bound
  Lean file and are declared openly). Honest limits: completeness
  is relative to automatically extracted facts, hash integrity
  alone does not prove an explanation true, token counts are a
  declared estimate, and this is a novel composition of existing
  parts — not a claim of world-first.
- **Proof map and organization gates:** every Rust file carries
  an adjacent certificate card linking its segment to Lean files,
  covered capability, and stated gap (`crates/*/proof/`,
  `proof-map/`); gates fail on a missing/stale card, broken link,
  changed source fingerprint, or rising exact-duplicate proof
  statements. Line/group proof architecture is being built out
  honestly: organizational coverage is complete, line-by-line
  proof coverage is not yet, and the docs say so with counts.
- **Automatic proven-improvement upload**
  (`cargo run --locked -p mizan-publish-tools --bin publish_corrections --`,
  `docs/AUTO_UPLOAD.md`): a
  finished improvement is uploaded only with an evidence packet
  (proven/tested/measured/refuted basis, labelled assumptions),
  a frozen full gate including the Lean build and direct Rust tests, file-by-file remote comparison and readback, and CI
  success on the exact pushed commit. Assumptions are never
  uploaded as results.

## Start here

- [ARCHITECTURE.md](ARCHITECTURE.md) — crates, data flow, extension
  contract, proof map, and Code Atlas.
- [lean/INDEX.md](lean/INDEX.md) — what each Lean file proves,
  refutes, or leaves conditional.
- [research/verification-matrix.md](research/verification-matrix.md)
  — evidence layers and exact boundaries.
- [research/quality-certificate.md](research/quality-certificate.md)
  — dated verification record and known limits.
- [ROADMAP.md](ROADMAP.md) — future goals, star milestones, and the
  invariants stars will never buy.
- [CONTRIBUTING.md](CONTRIBUTING.md), [SECURITY.md](SECURITY.md),
  and [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) — contribution and
  project conduct.

More detail: [Code Atlas](docs/CODE_ATLAS.md),
[code and proof organization](docs/CODE_ORGANIZATION.md),
[general engine architecture](docs/general-engine-architecture.md),
[development loop](docs/development-loop.md), and
[release notes for the older v0.1.0](docs/RELEASE-v0.1.0.md).
The release notes are historical for that older release; current
`main` contains later work, and `v0.1.2` carries the Linux and
Windows builds named above.

## Quickstart

The repository root is the Cargo workspace root — there is no
`rust/` subdirectory to enter. The Python reference engine
(`./engine/`) was deleted; Lean proofs (`./lean/`), research
notes (`./research/`) and measurement runs (`./runs/`) sit at
the same root, alongside `crates/`. From a fresh clone, at the repository root:

```sh
cargo build
./target/debug/symbol-engine gen --seed 42 --family pyramid --size 7x7 > /tmp/mizan-task.json
cat /tmp/mizan-task.json
python3 -c "import json; t=json.load(open('/tmp/mizan-task.json')); print(json.dumps({'task': t, 'answer': '\n'.join(t['ideal_rows'])}))" > /tmp/mizan-score-input.json
./target/debug/symbol-engine score < /tmp/mizan-score-input.json
```

The `gen` command prints one JSON object (the task, its proven
ideal rows, its rules, and the exact prompt a model would see).
**Operator record, not model input:** send the tested model only
`prompt` or `prompt_symbol`. Never forward the whole JSON,
`ideal_rows`, `description`, seed, or task id; those are
scorer-private bookkeeping.
Exact output of the command above:

<details>
<summary>Exact <code>gen</code> output (seed 42, pyramid, 7x7)</summary>

```json
{"seed": 42, "family": "pyramid", "width": 7, "height": 7, "unique": true, "ideal_rows": [".,.,.,.,.,.,.", ".,.,red=#,.,.,.,.", ".,red=#,red=#,red=#,.,.,.", ".,.,.,.,.,.,.", ".,.,.,.,.,.,.", ".,.,.,.,.,.,.", ".,.,.,.,.,.,."], "rules": [{"kind": "construction", "params": {"apex_x": "2", "apex_y": "1", "rows": "2", "shape": "pyramid"}}, {"kind": "count", "params": {"n": "4", "op": "==", "target": "color", "value": "red"}}, {"kind": "count", "params": {"n": "4", "op": "==", "target": "symbol", "value": "#"}}, {"kind": "equal_division", "params": {"each": "4", "target": "color", "values": "red"}}, {"kind": "equal_division", "params": {"each": "4", "target": "symbol", "values": "#"}}, {"kind": "position", "params": {"color": "red", "symbol": "#", "x": "1", "y": "2"}}, {"kind": "position", "params": {"color": "red", "symbol": "#", "x": "2", "y": "1"}}, {"kind": "position", "params": {"color": "red", "symbol": "#", "x": "3", "y": "2"}}], "prompt": "Draw on a 7 by 7 grid of blocks, x from 0 to 6 left to right, y from 0 to 6 top to bottom. The base shape family is pyramid; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require. Use only these symbols: -, *, #, +. Use only these colours: red, blue, green, yellow. General rules: Every cell of the pyramid with apex at x=2, y=1 and 2 rows (row widths 1, 3, 5 and so on downward) is filled; this rule alone does not forbid filled cells elsewhere. Exactly 4 blocks hold color red. Exactly 4 blocks hold symbol #. The filled blocks are divided equally among color red, 4 each. The filled blocks are divided equally among symbol #, 4 each. The block at x=1, y=2 must be red #. The block at x=2, y=1 must be red #. The block at x=3, y=2 must be red #. There is exactly one drawing that satisfies all the rules. ANSWER FORM (exact): answer with ONLY the drawing: 7 lines in top-to-bottom order, each line 7 cells separated by commas with no spaces; each cell is colour=symbol, or . for an empty cell. No explanation, no other text, no code fence. Requested exact form: no blank lines, no leading or trailing spaces, no trailing newline. (Declared scoring equivalence: blank lines or leading/trailing whitespace alone never change correctness — form defect only.) Skeleton: one line of 7 comma-separated cells, repeated 7 times.", "prompt_symbol": "You are solving a drawing task. No internet, no tools, no search. Think as long as you need, then answer with ONLY the drawing: 7 lines, each line exactly 14 characters. Each cell is two characters: a colour letter followed by a symbol, for example R- or B+. Colour letters: R=red, B=blue, G=green, Y=yellow. An empty cell is .. (two dots). No commas, no spaces, no explanation, just the drawing. Requested exact form: no blank lines, no leading or trailing spaces, no trailing newline. (Declared scoring equivalence: blank lines or leading/trailing whitespace alone never change correctness — form defect only.)\n\nDraw on a 7 by 7 grid of blocks, x from 0 to 6 left to right, y from 0 to 6 top to bottom. The base shape family is pyramid; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require. Use only these symbols: -, *, #, +. Use only these colours: R, B, G, Y. General rules: Every cell of the pyramid with apex at x=2, y=1 and 2 rows (row widths 1, 3, 5 and so on downward) is filled; this rule alone does not forbid filled cells elsewhere. Exactly 4 blocks hold color R. Exactly 4 blocks hold symbol #. The filled blocks are divided equally among color R, 4 each. The filled blocks are divided equally among symbol #, 4 each. The block at x=1, y=2 must be R #. The block at x=2, y=1 must be R #. The block at x=3, y=2 must be R #. There is exactly one drawing that satisfies all the rules.", "description": "TASK PROP0000002a-pyramid-7x7\nSEED 42\nSIZE 7 7\nSHAPE pyramid\nMODE constrained\nSYMBOLS -,*,#,+\nCOLORS red,blue,green,yellow\nROW 1: 2 red #\nROW 2: 1-3 red #\nRULE construction shape=pyramid apex_x=2 apex_y=1 rows=2\nRULE count target=color value=red n=4 op===\nRULE count target=symbol value=# n=4 op===\nRULE equal_division target=color values=red each=4\nRULE equal_division target=symbol values=# each=4\nRULE position x=1 y=2 color=red symbol=#\nRULE position x=2 y=1 color=red symbol=#\nRULE position x=3 y=2 color=red symbol=#\nUNIQUE yes\nEND\n", "shortcut_gate": "full:13-cheap-baselines-admitted"}
```

</details>

The `python3` line only wraps the ideal rows as the answer, so
the `score` command then scores a perfect reply. Its exact
output:

```json
{"verdict": 1, "content_score": 1, "form_score": 1, "content_error_rate": 0, "form_error_rate": 0, "profile": "default", "exact_ideal": true, "penalty": 0, "relative_score": 1}
```

A real measurement replaces the ideal rows with the model's
reply; the verdict is 1 only for a fully correct reply.

The Rust gates (Lean, proof-map, organization, and
Code Atlas checks are additional gates listed in CONTRIBUTING):

```sh
cargo build --all-targets
cargo test
cargo fmt --check
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
```

**CI status:** GitHub Actions runs four jobs — Rust,
Rust direct tests, Lean, and the traceability gates (proof-map,
premise registry, organization, claims audit, all as Rust gate
binaries) — on pushes to `main`, pull requests, and manual
dispatch. There is no dependency-audit job in CI; `cargo audit`
is a local check (see `docs/SECURITY-SCAN.md`). Release `v0.1.2`
carries Linux and Windows builds with checksums; macOS is
deferred. Code Atlas checks remain an additional local gate.

Proof check, one command from the repository root:

```sh
sh lean/build.sh
```

This compiles the whole Lean corpus in `./lean/` as one linked
structure (Foundation first, Master last) and fails if any file
fails to compile or any `#print axioms` output mentions
`sorryAx`. Lean toolchain pin: `leanprover/lean4:v4.36.0`, carried by the
`lean-toolchain` files at the repository root and in `lean/`;
`lean/build.sh` fails loudly if your `lean --version` differs.
The proofs use no Mathlib. `native_decide` is used in exactly
4 files, 47 tactics total (`MixedDirect` 14, `DatasetDirect` 12,
`CrosslingualDirect` 12, `LeaderboardDirect` 9), ratcheted exact
by `lean/check_no_native_decide.sh` against
`lean/native_decide_allowlist.txt`; each use carries a disclosed
per-theorem `native_decide` axiom.

Minimum Rust version to build and run the engine: 1.88
(edition 2021), as declared in the workspace `Cargo.toml`.
The full property-test suite can require a newer Rust because
the test-only proptest dependency currently requires 1.88.
`python3` is used only for the score-input wrapping above and
inside the `lean/*.sh` helper scripts (this tree has no `.py`
files; research tooling lives outside it); the engine and
its gates (Code Atlas, proof-map, organization, premise,
claims) are Rust and have no Python runtime dependency.

## Status: what is implemented, what is evidence, what is not yet external

| Area | Status | Evidence and limits |
|---|---|---|
| Rust engine: eighteen crates (ten engine crates plus the Rust tool/gate crates), CLI (`gen`, `semantic`, `custom`, `compositional`, `battery`, `extension`, `score`, `leaderboard`, `analyze`, `adaptive`, `diagnose`, `escalate`, `attack`, `compare`, `manual`, `trace`, `space`, `attack-rounds`, `ui`) | Implemented | Quickstart above runs verbatim from the repository root; gates are `cargo build/test/fmt/clippy/doc`. |
| Per-task uniqueness for headline tasks | Implemented | Each headline family presents its declared certificate (forced propagation, exhaustive counting, injective encoding, relational skeleton, semantic construction, mosaic reconstruction, READ semantic acceptance, or a declared equivalence class); unproven tasks stay out of headline measurement. |
| Rust direct tests | Implemented | Workspace unit/property/fuzz/adversarial tests run by CI directly on Rust; Python reference removed 2026-12-22, historical equivalence in research certificate. |
| Lean theory proofs | Evidence present in repo | `./lean/` as one linked structure (`Foundation.lean` shared helpers, `Master.lean` importing 63 modules (Foundation plus 62 others; the remaining 100 of the 163 Lean files are not imported by Master and are compiled by `lean/build.sh` in topological order; corpus totals 163 files, 6,041 theorems, 116,407 lines, 5,216 `#print axioms` lines, recountable with `lean/count.sh`) and composing them into `MizanMaster.mizan_master`; one-command check from the root: `sh lean/build.sh`; toolchain pin `leanprover/lean4:v4.36.0` in `lean-toolchain`), claim-by-claim matrix in `./research/verification-matrix.md`. They prove the abstract model under named premises, not the Rust binary; premise hH remains explicitly unproven. CI includes a Lean job. |
| CI + release downloads | CI live; v0.1.2 Linux+Windows builds attached | GitHub Actions runs Rust, Rust-direct, Lean, and traceability-gate jobs; no dependency-audit job is in CI. Release `v0.1.2` carries Linux and Windows builds with checksums; macOS is deferred to a later release. |
| Model results | One full 30-task comparison round (2026-12-18, corrected 2026-12-19) plus later diagnostic/partial rounds | Table below, with relay-identity and partial-coverage caveats; absolute scores fluctuate between rounds, so this is not a final ranking. |
| External replication / adoption | None claimed yet | No external users or independent replication are reported; `ROADMAP.md` milestones are goals, not results. |
| Generated code maps (`docs/`) | Older maps dated 2026-12-18, stale; Code Atlas views dated 2026-12-20 | The Dec-18 maps (then `python3 tools/gen_code_map.py`, now `MIZAN_GEN_CODE_MAP_ROOT=. cargo run --locked -p mizan-atlas-tools --bin gen_code_map`, `cargo arc`, `cargo atlas`) predate relational/mosaic/nested/crosslingual, syndrome/manual/thinking-trace, and UI/analysis. The newer Code Atlas views are separate; see `docs/CODE_ATLAS.md` for their measured scope and limits. |

## Architecture

Eighteen crates with an acyclic dependency graph (ten engine
crates plus the Rust tool/gate crates). They are not all
small: several modules are large split candidates, tracked by the
organization gate — see [ARCHITECTURE.md](ARCHITECTURE.md) for
the graph, module map, data flow and the generated 3D code map
(`docs/code-map-3d.html`, regenerate with the
`gen_code_map` binary named in the status table above). Some modules mirror the deleted Python reference
modules (table below, historical correspondence);
many Rust modules have no Python counterpart. On the equivalence
batteries below, the same seed gives the same task and byte-identical
prompt, symbol prompt, and description. That requires reproducing
CPython behaviour exactly where the Python engine depends on it:
`pyrng` is a bit-exact `random.Random` (MT19937 with CPython
seeding), and `drawing::PySet` emulates the CPython 3.12 set table
(candidate lists are built from sets, then `rng.choice`/`shuffle`
run over them).

| Rust | Python (deleted reference, historical) | Contents |
|---|---|---|
| `crates/engine-core/src/pyrng.rs` | `random.Random` | bit-exact MT19937 |
| `crates/engine-core/src/blocks.rs` | `engine/blocks.py` | `Block`, `Drawing` — one cell = colour + symbol |
| `crates/engine-core/src/program.rs` | `engine/program.py` | `Rule`, `Task` — the shared task model |
| `crates/engine-rules/src/rules.rs` | `engine/rules.py` | the one rule system: checkers, canonical text, feasibility |
| `crates/engine-verify/src/verify.rs` | `engine/verify.py` | scoring: binary verdict, content score, form score |
| `crates/engine-verify/src/scoring.rs` | — | adjustable relative scoring profiles over the fixed verdict |
| `crates/engine-uniqueness/src/propagate.rs` | `engine/propagate.py` | deterministic forced propagation; `prove_unique` |
| `crates/engine-generation/src/drawing.rs` | `engine/drawing.py` | task generators (propagation path + legacy exhaustive path) |
| `crates/engine-uniqueness/src/uniqueness.rs` | `engine/uniqueness.py` | exhaustive solution counting + discriminator loop |
| `crates/engine-text/src/textgen.rs` | `engine/textgen.py` | describe / prompt / prompt_symbol / read_prompt / parse |
| `crates/engine-text/src/semantic.rs` | `engine/semantic.py` | semantic drawing: arithmetic, glyphs (incl. Arabic), words |
| `crates/engine-text/src/custom.rs` | `engine/custom.py` | any external question with a known answer → drawing task |
| `crates/engine-text/src/compositional.rs` | `engine/compositional.py` | several parts in one grid with spatial relations |
| `crates/engine-text/src/axes.rs` | `engine/axes.py` | orthogonal parameter axes: language/script, alphabet, scale, layout, relations |
| `crates/engine-complexity/src/complexity.rs` | `engine/complexity.py` | creative-complexity mechanisms with measured parameters |
| `crates/engine-audit/src/audit.rs` | `engine/shortcut_audit.py` | nine no-global-planning shortcut baselines, gain |
| `crates/engine-complexity/src/held_out.rs` | `engine/held_out.py` | held-out measurement; premise X as a measured number |
| `crates/engine-complexity/src/inference.rs` | `engine/inference.py` | reverse-inference tasks (infer the rule / resemblance) |
| `crates/engine-complexity/src/levels.rs` | `engine/levels.py` | difficulty ladder + per-model level |
| `crates/engine-complexity/src/planning.rs` | `engine/planning.py` | non-spatial planning: text maze, blocksworld-lite |
| `crates/engine-uniqueness/src/independent.rs` | — | independent semantics + brute force + adversarial fuzz |
| `crates/engine-text/src/prompt_ast.rs` | — | prompt-to-rules correspondence parser |
| `crates/engine-text/src/description.rs`, `dsl.rs` | — | READ description language v2 |
| `crates/engine-audit/src/stereotypy.rs` | — | distribution/stereotypy metrics |
| `crates/engine-complexity/src/{adaptive,diagnostic,error_patterns}.rs` | — | ceiling finding, weakness diagnostic, error-pattern attack/compare |
| `crates/engine-complexity/src/{syndrome_witness,dual_witness,unified_witness,pcas_lc}.rs` | — | deviation witness + locked confirmation (**unvalidated as weakness confirmation**: K6a untested, K6b split verdict, K6d killed in its literal form (pre-lock grinding not prevented; context-bound lock is a partial fix, no in-repo caller migrated), only K6c certificate fuzzing survived; syndrome `Puzzle` is scorer-private, only `PresentedPuzzle` (`n`/`q`/`r`) is presentable; see K1–K7 status below) |
| `crates/engine-complexity/src/{manual_tests,thinking_trace,diversity,adversarial,shortcut_gate}.rs` | — | manual tests, thinking traces, diversity, adversarial suite, shortcut gate |
| `crates/engine-extensions/src/*.rs` | — | seventeen registered extensions (eight original families plus nine diagnostic prototypes, `headline=false`) + general witness-first kernel (`general.rs`) |
| `crates/engine-cli/src/{battery,leaderboard,analysis,ui}.rs` | — | batteries, leaderboard, offline analysis, easy UI |
| `crates/engine-cli/src/main.rs` | — | CLI (below) |
| `crates/engine-cli/examples/legacy_dump.rs` | — | equivalence dump for the legacy generator |
| `crates/engine-cli/examples/axes_dump.rs` | — | equivalence dump for axes/complexity/held-out/inference/levels/planning |

Conventions mirroring Python (see the facade docs in
`crates/engine-cli/src/lib.rs`):
where Python raises `ValueError`, the plain Rust constructor panics
with the same message and a `try_*` variant returns
`Result<_, String>`. `to_dict()` becomes `to_json()` — hand-rolled
JSON, same keys in the same order. Remaining `unwrap`/`expect`
sites are audited as invariants only (engine-generated parameters,
non-empty-by-construction collections, validated lookups);
user-supplied text goes through total parsers that report
issues/`Err` instead of panicking.

## CLI

Most measurement subcommands print one JSON object on stdout;
`ui` serves the web UI, `leaderboard --format md` prints
Markdown, and no-argument invocation opens the UI. Errors go to
stderr with a nonzero exit code. Examples below write
`symbol-engine` for `./target/debug/symbol-engine` (the binary
`cargo build` produces at the repository root).

```sh
# Generate a propagation-proven drawing task.
symbol-engine gen --seed 42 --family irregular --size 13x13
symbol-engine gen --seed 42 --family symmetry --size 25x25 --content multi
symbol-engine gen --seed 42 --family irregular --size 13x13 --deviations 4
# {"seed":42,"family":"irregular","width":13,"height":13,"unique":true,
#  "ideal_rows":[...],"rules":[{"kind":...,"params":{...}}],
#  "prompt":...,"prompt_symbol":...,"description":...}
# No proven task within attempts: {"seed":N,"family":F,"generated":false}
# Families: symmetry, tiling, pyramid, irregular,
#           symmetry_tiling, symmetry_irregular.

# Semantic drawing: compute/know the answer, then draw it.
symbol-engine semantic --kind arithmetic --a 47 --b 58 --op +
symbol-engine semantic --kind glyph --ch ي
symbol-engine semantic --kind word --word AB
# {"kind":...,"width":...,"height":...,"unique":...,"answer_text":...,
#  "ideal_rows":[plain-grid rows],"prompt":...,"bbox":[x0,y0,x1,y1],"filled":N}

# Score an answer against a generated task.
echo '{"task": <gen output>, "answer": "<rows>"}' | symbol-engine score
echo '{"task": <gen output>, "answer": "<rows>"}' \
  | symbol-engine score --profile my-profile.json
# {"verdict":...,"content_score":...,"form_score":...,
#  "content_error_rate":...,"form_error_rate":...,
#  "profile":"default","exact_ideal":...,"penalty":...,
#  "relative_score":...}
# The task is rebuilt from its canonical description; the answer
# format is word format when it contains '=' or ',', else symbol
# format. Verdict is binary; content and form scores are reported
# separately alongside it, never instead of it.

# Custom question: any question with a known correct answer.
echo '{"question":"What is six times seven?","answer":"42",
       "answer_type":"number"}' | symbol-engine custom
# {"kind":...,"task_id":...,"seed":...,"width":...,"height":...,
#  "unique":...,"answer_text":...,"answer_type":...,"candidates":[...],
#  "bbox":[...],"part_bboxes":[...],"filled":...,"ideal_rows":[...],
#  "prompt":...,"prompt_style":...,"leak_allowed":...,"description":...}
# Multi-part answers use "parts":[{"answer":...,"answer_type":...,
# "relation":"below",...}, ...]. A wrapper {"spec":{...},
# "answers":[...]} adds per-answer "verdicts". Invalid specs exit
# nonzero with the spec errors on stderr.

# Compositional task: several parts mixed in one grid.
symbol-engine compositional --seed 7
echo '["<answer rows>"]' | symbol-engine compositional --seed 7 --answers-stdin
# {"kind":"compositional","task_id":...,"seed":7,"width":...,
#  "height":...,"unique":...,"filled":...,"ideal_rows":[...],
#  "prompt":...,"description":...,"parts":[...]}
# With --answers-stdin, "verdicts" adds the joint verdict plus
# per-part diagnostics for each answer.
```

## Task/difficulty profiles: customizable batteries

You declare the desired task kinds and difficulty; the engine
rotates through **every** combination of the declared parameter
grid (families x sizes x contents x symbol alphabets) with fresh
seeds, in stratified execution order (round-robin across
families, so any partial run is a fair sample). Combinations the
engine cannot honour (irregular+multi, combined-family+single)
are excluded and listed in `excluded_combinations`; coverage of
the rest is proven for the abstract rotation in
`./lean/SeedCoverage.lean` (Rust implementation tested).
Distinctness is guaranteed by construction, not merely
measured: **strict-distinct mode is the default** — a candidate
is rejected and the seed advances deterministically
(`seed+1, seed+2, ...`), counted in
`seeds_consumed`/`seeds_skipped`, if **any one of these
separately** duplicates an accepted entry: the prompt alone,
the non-empty symbol prompt alone, the ideal alone, or the
actual seed (the combined prompt+ideal key and, under
`grid_index`, the combination index are checked too). So the
same prompt with a different ideal, and the same ideal with a
different prompt, are both refused — not only exact
prompt+ideal duplicates. The final strict emission gate is a
real error, not a debug assertion. Output states the contract
in words (`distinctness_guarantee`) with separate
`distinct_prompts`/`prompt_collisions`,
`distinct_prompt_symbols`/`prompt_symbol_collisions` and
`distinct_ideals`/`collisions` counts. Exact byte equality
only. Within one emitted battery the guarantee above always
applies. Near-duplicates are not rejected. Two separately generated
batteries can still share tasks unless the opt-in profile key
`seen_set_file` is used: it stores task fingerprints, rejects a
candidate matching a prior prompt, symbol prompt, ideal, or combined
task, counts the rejections, and fails loudly if the file is corrupt.
Without that key, the output explicitly states that cross-battery
deduplication is absent. This contract is the core battery's;
extension batteries (`engine-extensions`) still enforce only
pairwise-distinct prompt+ideal pairs. The honest boundary is
exhaustion: a finite task space cannot supply more distinct
tasks than it contains (pigeonhole, also proven), so after
`max_attempts_per_slot` rejected candidates generation fails
loudly instead of emitting a collision. `--allow-collisions`
(or profile `"strict_distinct": false`) opts out explicitly,
and the output then says `distinctness_guarantee: "none: ..."`
with duplicates counted, not hidden. Distinctness is not a
diversity or non-stereotypy claim: K4(i) surface-format
classification and K4(iii-a) exact duplication both fired
their kill signals, and K4(ii) survived the tested specialist clauses only;
that is not a diversity proof (see K1–K7 status below). Semantic
placement is now seed-dependent (seed 0 stays centred), which
made exact semantic duplication ~58x rarer in expectation
(0/28680 exact pairs on both re-measured 240-task samples,
expected ~0.00651 pairs per 240 vs ~0.377 before) — rarer,
not impossible, and the K4(iii-a) kill stands; semantic
scores before/after that change are not the same ruler. With `--seed-encoding grid_index` the
parameter combination is derived from the seed itself
(`grid[seed % grid_size]`); when `count <= grid_size` distinct
seeds then give distinct parameter combinations by construction.

```sh
symbol-engine battery --preset hard --count 40 --seed-start 7000
symbol-engine battery --profile my-profile.json
symbol-engine battery --preset easy --count 8 --seed-encoding grid_index
# {"schema_version":2,"preset":"hard","count":40,"grid_size":...,
#  "excluded_combinations":[...],"strict_distinct":true,
#  "distinctness_guarantee":"strict: prompts, non-empty prompt_symbols, ideals and actual seeds are pairwise distinct; cross-battery deduplication: ... (absent unless seen_set_file is used)",
#  "cross_battery_seen_file":null,"cross_battery_prior":0,
#  "cross_battery_rejected":0,"cross_battery_appended":0,
#  "seed_encoding":"slot","seeds_consumed":...,"seeds_skipped":...,
#  "distinct_tasks":40,"distinct_prompts":40,"prompt_collisions":0,
#  "distinct_prompt_symbols":...,"prompt_symbol_collisions":0,
#  "distinct_ideals":40,"collisions":0,
#  "entries":[{"order":0,"slot":...,"seed":...,
#  "requested_seed":...,"combo_index":...,"family":...,
#  "size":...,"content":...,"symbol":...,"generated":true,
#  "unique":true,"task_hash":...,"certificate":...,
#  "checker":...,"answer_domain":...,"equivalence":...,
#  "prompt":...,"ideal_rows":[...]}, ...]}
```

Presets `easy|medium|hard|extreme` are monotone in the
engine's own difficulty score (size, coupling, content, and
permutation). A profile JSON may override `preset`,
`families`, `sizes`, `contents` (`single|multi`), `symbols`,
`permutation`, `seed_start`, `count`, `custom_specs` (rotated
when family `custom` is included, alongside `semantic` and
`compositional`), `strict_distinct` (default `true`),
`seed_encoding` (`slot|grid_index`), `seen_set_file`, and
`max_attempts_per_slot`. Unknown keys/families are rejected loudly.
Concept mapping (PCG quality/diversity/controllability, IRT
difficulty placement, contamination): see
`./research/pcg-irt-concepts-20261218.md`.

## Scoring profiles: fixed core, adjustable relative layer

Evaluation has two layers, and only one is adjustable:

- **Fixed core.** Every headline task has one explicit proven
  solution or one declared equivalence class, and the verdict
  measures right/wrong against it deterministically: 1.0 only
  for a fully correct reply, else 0.0 (JSON emits `1`/`0`). No
  configuration can change the verdict, make a reply outside
  the proven ideal/class pass, or make a member of it fail. The
  full relative grade (1.0) is likewise reserved for that class.
- **Adjustable relative layer.** How much each violation costs
  in the relative score of an imperfect reply. If you dispute
  the relative measurement, the dispute is about these points —
  so the points are yours to set, in a scoring profile:

```json
{
  "name": "strict-form",
  "cell_weight": 1.0,
  "rule_weight": 0.5,
  "rule_kind_weights": {"symmetry": 2.0},
  "form_weight": 0.25,
  "form_kind_weights": {"trailing_period": 0.0},
  "semantic_weight": 3.0,
  "count_form": true,
  "ordering": "rule_first",
  "normalize": true
}
```

Weights apply per content cell mismatch, per rule violation
(optionally per rule kind), per form issue (optionally per form
kind: `line_count`, `cell_count`, `trailing_period`,
`malformed_cell`, `colour`, `symbol`, `other`), and to a
semantically wrong answer. `count_form: false` removes form
from the relative layer entirely; `ordering` is `cell_first`
(default) or `rule_first`; `normalize` divides counts by their
totals (rates) instead of using raw counts. Missing keys take
default values; `{}` is the default profile, which reproduces
the historical behaviour exactly (relative score = content
score, cell-first ordering). Pass a profile with
`score --profile profile.json` or as a `"profile"` object in the
score stdin JSON.

Profiles are validated, never silently repaired: negative or
non-finite weights, unknown keys/kinds, and wrong types are
rejected with an error. Under any valid profile, more
violations never raise the relative score (monotonicity), and
two imperfect replies may legitimately swap relative order
under different profiles — that is the dispute space, and it
never touches the verdict. Proven for the abstract model in
`./lean/ConfigurableScoring.lean`; fuzz-tested in the code.

## Noisy-channel tasks and the extension contract

Future complexity features plug into the engine through an
extension contract (`crates/engine-extensions`) without
touching seed generation, battery fairness or the
unique-solution guarantee: an extension provides
`generate(seed, params) -> task + ideal`, `score`, a stated
uniqueness obligation, and a per-task certificate checker. The
registry validates determinism, ideal passes, mutations fail,
probe-seed distinctness, and the proven-unique claim; admission
of every emitted or scored task additionally re-checks its
certificate, prompt leakage, regeneration from seed+params,
acceptance-class bounds, and size bound. The default checker is
mutation-probe based and proves uniqueness only under the
explicit premises in `./lean/CodeCertificate.lean`; families
with stronger recipe/propagation certificates override it.
Extension strict-distinct means pairwise-distinct prompt+ideal
pairs, which is weaker than the core battery contract above.

First extension, `noise-channel`: the question is sent
obfuscated — symbols interleaved between its letters in a
specified pattern (`fixed|alternating|runs|mirrored|permutation`,
density 1..=4, languages en/ar/de, generated arithmetic/reverse
questions or a custom `question`+`answer`). The model must
decode it, answer, and re-encode the answer in exactly the same
pattern. Encoding is proven injective
(`decode(encode(x)) = x`), so the encoded ideal is the unique
verdict-1 answer; scoring reports `exact`,
`right_answer_wrong_encoding`, `wrong_answer_right_encoding` or
`both_wrong` with content/form scores alongside the verdict.

```sh
symbol-engine extension list
symbol-engine extension validate --name noise-channel
symbol-engine extension gen --name noise-channel --seed 42 \
    --param style=mirrored --param density=2 --param language=ar
symbol-engine extension battery --name noise-channel \
    --count 20 --seed-start 7000 --param style=alternating
echo '{"answer": "<obfuscated answer>"}' | \
  symbol-engine extension score --name noise-channel --seed 42
```

Second extension, `mixed-language`: question words are drawn
from Arabic/English/German with at least two languages among
the word slots when the question has at least two word slots
(words may repeat a language, and a single-language mode
exists); every word
is decomposed into letters interleaved with separator glyph
patterns (`_+_`, `-=-`, `~^~`, …), and the answer must be
produced encoded in the specified pattern — general linguistic
intelligence plus instruction following plus encoding. The
engine ships a built-in dataset of **1638 distinct seed
questions** across arithmetic, translation, reversal,
letter tasks, sequences, comparison and more, and also accepts
your own data file (`--param source=user|mixed --param
data_file=path`): a JSON array of
`{"question": "...", "answer": "..."}` objects, or
`{"items": [...]}`. Third extension, `glyph-drawing`: draw a
letter such as ي textually with symbols only, or inside a
distracting mixed composition verified as a whole. Fourth
extension, `noise-distort-letter`: exactly one letter is
distorted in every word of the sentence — a donor letter taken
from the first word (inverse: last word; chain: previous word)
inserted into or substituted into each following word. The
prompt states the mechanism completely with a worked example;
only the donor letter and positions are unstated, recoverable
from sentence context, so the test is fair and the measured
skill is identifying the intruder letter semantically, not
counting separators. Verdict 1 accepts the declared
equivalence class of valid one-letter distortions under the
stated per-part rule, not only the canonical ideal string.
Brute-forcing distortion sites costs a
product of word lengths (exponential in sentence length)
against a linear smart scan — proven in
`./lean/LetterDistortion.lean`.

```sh
symbol-engine extension dataset  # built-in mixed-language dataset summary
symbol-engine extension gen --name mixed-language --seed 42
symbol-engine extension gen --name noise-distort-letter --seed 42 \
    --param mode=chain-insert
symbol-engine extension gen --name glyph-drawing --seed 7 \
    --param letter=ي
```

Fifth extension, `relational-rules`: the rules themselves are
generated per seed — dynamic relations between symbols
(direction, distance in cells, allowed and forbidden sides,
row/column and neighbour counts, betweenness, closeness)
interlocked with a colour law that forces each cell's colour
from its position and symbol index. Board size, symbol count
and rule count scale with `level`; the generator has no
level-20 cap (levels 40 and 120 were generated and certified
unique in the 2026-12-20 local check; only the breaking-level
score mapping clamps at the 0..=20 ladder). Scoring separates
content from form: a malformed board (wrong row count or
width, glued or reordered rows) keeps its partial content
score instead of being zeroed, with the form defect charged
to `form_score` only; the verdict still requires the exact
ideal. Question and solution are produced simultaneously
(witness-first); an anchor + exact-relative spanning skeleton
certifies uniqueness by deterministic propagation — no
brute-force search in generation (exact counting is audit-only
in tests) — so exactly one board
scores verdict 1 (`lean/RelationalRules.lean`). Modes separate
plan inference from execution: `board`, `plan`, `plan-board`,
`oracle-plan`, `repair`. The UI reserves a quarter of each run
for relational tasks; the leaderboard reports them as their
own track.

```sh
symbol-engine extension gen --name relational-rules --seed 42 \
    --param level=12 --param mode=plan-board
symbol-engine extension battery --name relational-rules \
    --count 20 --seed-start 7000 --param level=13
```

Three further original extensions, plus nine diagnostic
prototypes (`chained-nested-v5`, the four `*-v2` and the four
`*-v4` language families; all `headline=false`, no real-model
evidence yet) — seventeen registered in total, as
`extension list` reports. The three original ones are: `crosslingual-invariance` (the same
question and proven ideal in Arabic/English/German variants
sharing an engine-private `pair_id`), `nested-attack`
(request inside request inside plan: nested relational layers
chained to a chosen depth, one proven unique composition;
attack criteria are diagnostics, never headline), and
`mosaic` (eight constructive mechanism families — tiling,
symmetry-orbit, path/thread, region-partition, word-weave,
glyph-stamp, arithmetic lattice, nested-frame — interweaving
symbols, Latin/Arabic letters, words, shapes and colours in
one grid under dynamic interlocking rules). Each passes the
same registry validation before battery admission.

Relational diagnostics also expose `extension hunt` (one
certified task targeted at a named flaw: plan, execution,
colour, or form) and `extension break` (a certified
inference-breaking battery with outcomes and breaking-level
report). Both are diagnostics, never headline scores:

```sh
symbol-engine extension hunt --name relational-rules --seed 42 --flaw plan
symbol-engine extension break --name relational-rules --count 5 --seed-start 7000 --outcomes 11100
```

## Direct Rust testing (Python reference removed 2026-12-22)

The Python reference engine and its equivalence harnesses were removed
by decision: the Rust engine is tested directly (unit, property/fuzz
and adversarial tests in the workspace) and Lean proofs address the
Rust engine's model/correspondence directly. Historical equivalence
results remain in `research/quality-certificate.md` as history, not a
current gate. `pyrng`/`PySet` remain only for seed compatibility of
already-issued tasks.

```sh
cargo test --workspace --all-targets
sh lean/build.sh
```

## Proof status and honest limits

- **Per-task uniqueness is proven, not sampled.** Headline tasks are
  issued only when a family certificate proves a unique ideal or one
  declared acceptance class: deterministic forced propagation or
  exhaustive counting for core drawings, and the specialized
  certificate checkers (injective encoding, relational skeleton,
  semantic construction, mosaic reconstruction, READ semantic
  acceptance, declared equivalence class) for the other families.
  Tasks without a re-proved certificate stay out of headline
  measurement. For custom questions the certificate pins the
  constructed answer; that the question itself has one correct
  answer is a caller assertion, labelled as such. In unconstrained mode ("any
  symbol may be used", and the scorer accepts any symbol) the
  proof is over the **expanded domain** — palette + mentioned
  symbols + one fresh representative symbol, which decides the
  whole infinite symbol domain — never over the finite palette
  alone (`uniqueness::enforce_uniqueness_expanded`).
- **The stated theory is proven, refuted, or left conditional in Lean** (`./lean/`: 163 files,
  6,041 theorems, 116,407 lines, 5,216 `#print axioms` lines, one linked structure composed by
  `lean/Master.lean`, which imports 63 modules in total (Foundation plus 62 others; the remaining 100 of the 163 files are not imported by Master and are compiled by `lean/build.sh`),
  index in `lean/INDEX.md`, recountable with `lean/count.sh`), including
  mandatory refutations: e.g. success without general capability
  gets provably harder/costlier as engine complexity and coverage
  grow (the necessary-gate direction). What is measured is
  *general capabilities* — a necessary gate for general
  intelligence, not a proof of it.
- **Premise hH is explicit and unproven by design**: that held-out
  performance is general intelligence itself rather than a mixture
  with narrow skill or memorisation. `held_out` measures the
  specification gap; it does not discharge hH.
- **Shortcut gain is a lower bound**: the audit covers exactly the
  nine named no-global-planning baselines (the separate issuance
  shortcut gate runs thirteen prompt-only cheap baselines), never
  all shortcuts.
- **Semantic uniqueness** rests on caller assertion of the answer
  plus injective glyph composition on normalised answers; public
  conditions alone do not uniquely determine a glyph.
- Absolute scores fluctuate between rounds even when rankings hold;
  report content and form scores separately and treat single-round
  absolutes accordingly.

## Quality certificate (summary)

Mizan's evidence layers, full detail in
`./research/quality-certificate.md` and
`./research/verification-matrix.md`:

- **Unbounded Lean proof (model, all finite sizes)** —
  `RustCorrespondence.lean` (172 theorems, including the
  word/symbol answer parsers at token/cell level) and
  `UnboundedEngine.lean` (41 theorems): verdict iff exact ideal,
  full grade only ideal under any profile, monotonicity,
  generator correctness and propagation uniqueness for every
  grid size, by induction, 0 `sorryAx`, conditional on named
  premises (Derived, propagator soundness; see matrix). This
  proves the structural model, not the Rust binary.
- **Bounded code proof + property/fuzz (experimental proof)** —
  Kani harnesses on the scoring core (bounded, supplementary;
  edited 2026-12-20 and not re-run since — Kani is not installed
  in the current environment — so the earlier verified counts
  in the certificate/matrix are historical, not current-code
  proof),
  proptest suites (18,432 configured cases/run across five blocks, dev-dependency only),
  boundary attacks (0 false pass).
- **Gates** — `cargo fmt --check`, `clippy -D warnings`,
  `cargo test`, rustdoc `-D warnings`, direct Rust test batteries:
  all exit 0 at certification time.

## Unified deviation witness, manual tests and thinking traces

The deviation layer (`engine-complexity::{syndrome_witness,
dual_witness, unified_witness, pcas_lc}`) merges two proven
readings of the same planted witness. Syndrome checks fingerprint
where a sparse error sits and decode it exactly inside the proven
radius; dual cycle-regret decomposes a wrong permutation into its
error cycles and charges each cycle its exact regret above the
unique ideal. Because a permutation error always sums to zero,
the zeroth syndrome moment is free: `r` shifted checks decode
weight-`t` errors whenever `2t <= r+1`, one check fewer than the
general syndrome bound (3 shifted checks decode weight 2 where
3 general checks provably cannot), and each certificate covers
the other's puncture. The same deviation profile is used for
relative scoring, two-model pattern comparison, single-model
consistency, and targeted generation/escalation — diagnostic
uses only, demoted as stated below: syndrome decoding is not
dense-error diagnosis (K1a killed) and syndrome similarity is
fingerprint/index only, not a similarity measure (K7a killed;
held-out similarity validity K7b untested). Presentation is
split from scoring (2026-12-20): the
syndrome `Puzzle` is scorer-private — its `a`/`b`/`checks`
determine the witness, are private fields with no public
accessors, and are redacted in `Debug` — and the only
presentable surface is `PresentedPuzzle` (`n`/`q`/`r` plus
`decoding_radius()`; JSON `present` mode, and
`include_witness=false` now emits `presented`, not `puzzle`).
That is an interface split inside one process, **not a
cryptographic boundary**: whoever holds a `Puzzle`, a seed or
scorer-side JSON holds the witness, other JSON modes still
emit scorer-private data by design, and `PresentedPuzzle`
alone is not a task — a presentation layer still needs real
task content and its own shortcut audit. Proofs:
`lean/SyndromeWitness.lean` (80 theorems),
`lean/DualCycleWitness.lean` (51) and
`lean/UnifiedDeviationWitness.lean` (18), with refutations and
honest limits in `lean/INDEX.md`: the mathematics is classical
(assignment duality + Vandermonde moments); novelty is at most
the measurement-protocol composition, and deviation does not by
itself prove general capability (premise hH remains).

**Empirical demotion (K1/K7, 2026-12-20).** On the existing
dynamic-attack replies (19 pooled content-wrong replies;
biased escalating sample, small n, Muse replies in-agent),
most content errors lay beyond the syndrome decoding radius
at every check count tested (18/19 at r=3 down to 13/19 at
r=9), so the prespecified K1 kill signal fired: syndrome
decoding does **not** diagnose the dense systematic errors
these tasks produce — it mostly refuses safely (0
miscorrections in 20 strict-wrong replies). The surviving
claim is exact recovery of sparse errors inside the proven
radius plus a compact fingerprint/index; syndrome similarity
is demoted to fingerprint/index only, not error diagnosis or
a similarity measure (K7). The observable error-pattern
similarity below uses magnitude-aware Bray-Curtis for the
same reason. Detail:
`research/k1-k7-dynamic-attack-20261220.md`.

**K1–K7 status (syndrome-witness list, updated 2026-12-20).**
Of 21 clauses, 6 were killed outright (K1a, K2a, K4(i),
K4(iii-a), K6d literal, K7a), 5 survived that clause only
(K1c, K4(ii), K4(iii-b), K5a, K6c), 9 are untested
(K1b, K2b, K2c, K3a, K3b, K5b, K5c, K6a, K7b), and 1 has a
split verdict (K6b: untestable as literally stated, survived a
conditional-null simulation, and killed under adaptive targeting);
no K criterion is fully adjudicated as a whole (K4 is fully adjudicated at clause level), and thresholds were
illustrative defaults, not one preregistered protocol.
(Earlier wording said 6 killed / 4 survived / 11 untested;
K4(ii) then survived its tested specialist clauses and K6b received
the split verdict above. No killed claim was resurrected.) Consequences:
pin+syndrome checks must stay scorer-private or rank-limited
(K2a: exact algorithmic recovery 135/135; the
`PresentedPuzzle` split above removes `a`/`b`/`checks` from
the presentable surface but does not resurrect the claim;
model ablations K2b/K2c untested); no
distance-equals-difficulty claim (K3 0/2 tested; difficulty
labels are empirical calibration only); no general
diversity/non-stereotypy claim (K4(i) family AUC 0.999907;
K4(iii-a) kill stands — historically 60 exact-duplicate
pairs, all semantic, on an older binary; after seed-dependent
semantic placement, exact pairs were 0/28680 on both
re-measured 240-task samples, expected ~0.00651 per 240 vs
~0.377 before, ~58x rarer not impossible, near-duplicates
1187/28680 = 4.1388% fresh and 1156/28680 = 4.0307%
original; K4(ii) survived-that-test only); the puncture count equals q only
with checks removed/neutralised (K5a 99/99 excluded, 80/81
count 1 retained; K5b/K5c untested); locked confirmation is
a discovery heuristic plus certificate hygiene, not
validated weakness confirmation (K6c 0/470 mirror + 0/84 CLI
invalid certificates accepted; K6a untested and K6b split; K6d killed
literal — the versioned `LockContext` bound lock rejects
post-lock context substitution, 12/12 substitutions rejected
as `ContextMismatch`, but **pre-lock grinding is not
prevented**, declared context strings are not proven
truthful, the fingerprint is not a cryptographic commitment,
and no in-repo caller has migrated to the bound path, the
legacy path remaining legacy/unbound). These are
diagnostic/protocol limits; the headline ruler for general
capabilities (قدرات عامة) is unchanged, and premise hH
remains unproven. Detail:
`research/k1-k7-status-matrix-20261220.md` and
`research/k-status-matrix-post-fixes-20261220.md`.

Manual user tests (`manual_tests`) carry separate user criteria —
ideal/possible answers, rubric points and threshold bands — and
are always `headline: false` with unproven uniqueness. Thinking
traces (`thinking_trace`) track declared premise graphs, first
error, contamination, effort/tokens and temporal error patterns,
plus exact possibility-space checking/generation; no language
model judges another. Core drawing prompt issuance is gated by an independent
prompt-to-rules correspondence check: the printed prompt must
parse back to exactly the computed rules and re-render
byte-identically, or the task is refused. Other families have
family-specific prompt checks; this is executable correspondence,
not a Lean proof of English meaning.

## Measured results (current-engine retest, 2026-12-20)

Only the new 2026-12-20 retest values are shown here. One identical
30-task battery was prepared for both intended models (symmetry /
tiling / irregular / pyramid at 25/33/41, multi-colour/symbol,
combined couplings, semantic, compositional, custom-converted,
symbol-permuted), regenerated and scored by the current engine.
Execution was stratified across families, raw replies were saved
before scoring, and no internet or tools were offered to the models.
Prep verification: 30/30 tasks issued unique, every ideal scored
verdict 1, every ideal plus extra unknown ink scored verdict 0, and
no prompt contained a task id or seed. Full protocol and error
analysis: `research/current-retest-20261220.md`.

| Model (route as claimed) | Valid | Strict solved | Content-perfect | Mean content error | Mean form error |
|---|---:|---:|---:|---:|---:|
| GPT-6.1 Sol (relay, xhigh) | 30/30 | 4/30 | 6/30 | 12.38% | 30.66% |
| DeepSeek V4.1 Flash 1214 (free route) | 0/30 valid; 2 provider errors | no data | no data | no data | no data |

DeepSeek's first pilot call returned HTTP 429 (too many requests),
so provider work stopped with no retry or route switch; one later
single probe of the same first task returned HTTP 429 again. Zero valid
rows are a provider outcome, **not** a 0/30 model score, and this
round is not a comparable head-to-head result. Sol returned no empty
replies and no provider errors; independent re-scoring of its 30
saved raw replies reproduced every verdict and error rate exactly.
Its strict tasks were `sym25`, `cust_word`, `pyr41` and `til25m`;
two further content-perfect replies (`til33`, `til41`) lost strict
verdict on form alone. The dominant observable Sol pattern was
spatial form execution (spatial mean form error 39.53% against
spatial mean content error 11.83%), not empty replies.

Observable error-pattern similarity is **no data** in this round:
the common scored-task count is 0, so outcome agreement,
magnitude-aware Bray-Curtis pattern-rate similarity and
systematic-weakness Jaccard cannot be computed without mixing in an
older ruler. Resume the same DeepSeek run file when the provider
limit clears, then compute `compare` on the shared tasks and report
the percentage with all three components. That number, when
available, is observable reply-pattern similarity only — not
internal thinking or mechanism similarity.

Integrity seal: this round is bound by
`research/integrity-seal-current-retest-20261220-seq2.json`
(sequence 2, hash-chained to the preserved sequence-1 seal
`research/integrity-seal-current-retest-20261220.json`), a SHA-256 seal
over the battery file with per-task seed/spec/prompt digests, every
Lean specification file plus the pinned toolchain, both raw run files
with per-row and per-reply digests, the report, and this results
section, combined into domain-separated Merkle roots. Sequence 2 was
chained, not substituted silently, after the second DeepSeek
provider-error probe row was appended to the raw run file: same-run
resealing may not move the raw-record root, so the appended probe is a
new chained segment and the sequence-1 seal remains on record. The
publish gate verifies the seal against the frozen tree and rejects a
measured table whose sealed task, ruler, or raw-record digests differ
from the sealed originals. The seal is tamper-evident only: it shows sealed
bytes did not change after sealing. It does not show the records were
honest when first written, and because this seal was recorded after
the run with a local-clock timestamp, it does not prove the tasks
were absent from any model's training data. A future freshness claim
would need a salted commitment published before the model calls and
anchored outside this repository, revealed afterwards; hashing small
public seeds alone would be dictionary-searchable, not a commitment.

Assumption: routed identity is as each provider claims. Relay
results measure model plus relay (hidden instructions may be
injected by that route). Absolute scores fluctuate between rounds;
treat this as one round, not a final ranking, and premise hH remains
unproven.

### Leaderboard by track

The merged row above is never the whole report. Results split into
capability tracks — spatial 2D, noise/multilingual decoding,
symbolic glyph drawing, semantic/compositional, custom question,
READ description economy, relational rules, and cross-lingual
invariance where present — so a model's strength in one branch is
not hidden by weakness in another. Generate the current board from
the new runner result files:

```sh
symbol-engine leaderboard --require-provenance \
  "Sol=./runs/current-retest-sol-20261220.jsonl" \
  --note "Sol=OpenMinds relay, xhigh; model + relay" \
  "DeepSeek=./runs/current-retest-deepseek1214-20261220.jsonl" \
  --note "DeepSeek=TokenRouter HTTP 429; zero valid, provider error not zero score"
```

Per track it reports tasks, strict, content-perfect, mean content
error, and READ economy when present; overall appears only alongside
the tracks. An unmeasured track is shown as no-data, not zero. The
current dated report is `./research/current-retest-20261220.md`.

## Dynamic difficulty: adaptive ceiling finding

`symbol-engine adaptive --track spatial --outcomes 1110` replays
recorded strict outcomes (1 = pass, 0 = fail) through a 21-level
monotone ladder shared by all tracks (size, coupling, permutation,
multi-content, noise dose/density, languages, length, deviations
never decrease with level). The controller probes the bracket
midpoint (binary search), so each outcome at least halves the
remaining uncertainty; it stops when the ceiling is located
exactly, when the model is above/below the ladder, or when the
trial budget ends — always reporting residual uncertainty width
and stop reason. `--ladder` prints every level's parameters for
any track (`spatial|noise|glyph|semantic|custom|read|crosslingual`).
Adaptivity selects the next difficulty only; the verdict ruler is
unchanged (`lean/AdaptiveDifficulty.lean`).

### Weakness diagnostic (separate from headline)

`symbol-engine diagnose --observations spatial:permutation:12:0,spatial:permutation:14:0,spatial:size:10:1,spatial:size:12:1`
builds a per-domain (track x axis: size, coupling, permutation,
content, dose, density, language, deviations, form) weakness
profile: pass rate, confirmed pass/fail bounds, mean content/form
error, classification (weakness/strength/uncertain), and the next
targeted probe — ease a weakness to confirm its ceiling, harden a
strength to find its break, probe the midpoint when uncertain.
Diagnostic only: probes never enter headline numbers.

### Ceiling escalation past 100% + error-pattern attack

A finite 100% score does not measure a model's ceiling — it may
solve harder tasks. `symbol-engine escalate --start 10 --budget 6
--outcomes 111111` climbs difficulty open-endedly (exponential
gaps while passing: 10, 11, 13, 17, 25, 41; size/rule-count/
nesting/length/deviations grow without bound), then binary-searches
the pass/fail bracket after the first failure. Passing everything
reports `ceiling_above_tested` with `ceiling_is_lower_bound_only:
true` — a lower bound, never a located ceiling.

`symbol-engine attack --observations
t1:spatial:symmetry:permutation:12:100:0:permutation,...` collects
error patterns (track x family x axis x error kind: content, form,
empty, refusal, permutation, colour-law, position, chain-rule,
encoding; provider rows excluded, never zero) and designs targeted
probes of the same family/idea: confirm the pattern eased and
hardened on fresh seeds, probe *away* from the pattern on other
axes to see whether a different pattern appears, and escalate
strengths with no systematic error. A pattern is systematic only
with repeated evidence (>= 3 occurrences and >= 34% of its cell).

`symbol-engine compare --a OBS --b OBS` compares two models on the
same task ids pattern by pattern: shared weaknesses, exclusive
weaknesses, discordant tasks (one passes, the other fails), exact
counts — more precise than two aggregate scores, which can tie
while patterns differ completely. Different task sets are a loud
error unless `--allow-intersection` names the shared subset.
Attack/diagnostic results never enter headline numbers; targeted
discovery is biased selection and is labelled as such in every
report (`lean/ErrorPatternAttack.lean`, 29 theorems). The compare report
is not just a score: observable error-pattern similarity %
(`observable_error_pattern_similarity_pct` =
100 x (0.4 outcome agreement + 0.3 magnitude-aware pattern-rate
similarity + 0.3 systematic-weakness Jaccard), components always
shown). The pattern-rate component is Bray-Curtis similarity,
`2 * sum(min(x_i, y_i)) / sum(x_i + y_i)` over the union of
pattern keys, so same error kinds at very different rates do not
score as near-identical; the direction-only pattern-rate cosine
is reported only as a labelled diagnostic with zero weight. The
weights are a declared reporting choice, not a measured quantity.
It is a descriptive reporting number only: held-out
similarity validity (K7b, needing at least 3 models and
held-out families) is untested, so it must not be cited as
validated similarity; syndrome similarity remains
fingerprint/index only (K7a killed).
This compares observable replies only — strict outcomes and
classified error patterns — and is not a measure of internal
thinking, reasoning process, or mechanism; the legacy JSON field
`thinking_similarity_pct` is retained only as a deprecated alias
of the same observable value for stored runs. The report also
shows biggest pattern differences, per-pattern strength (rate
weighted by evidence), precise score bundle per model, and
modality-general laws — the same axis x error-kind signature
systematic in >= 2 modalities (text, programming, image, 3D,
Blender, audio, video, interactive; optional 9th observation
field) is one general observable error-pattern law candidate,
not evidence of a shared internal mechanism.
`symbol-engine attack-rounds --rounds 10:10:10,11:10:10,13:10:4,14:10:0`
escalates rounds until a confirmed 0% round (>= 5 valid tasks, no
passes; a 0/2 round is noise and re-probes the same level with a
bigger batch): the attack score is the highest level with a pass
plus rounds survived and rate-curve area, and no zero within
budget is a lower bound only. Between rounds the adversary mines
the model's error patterns and designs the next round from them.
The local UI exposes the same Rust engine (`/api/escalate`,
`/api/attack`, `/api/compare`) with an Arabic attack panel; no
Python is involved in any of these paths.

`symbol-engine analyze LABEL=results.jsonl ...` is a
provider-neutral, descriptive-only replay of published raw
records: it reproduces strict counts (verdict == 1, headline
ruler unchanged), Wilson 95% intervals, repeatability across
attempts, descriptive difficulty bands by family/track/level,
controlled noise-dose curves, correctness-gated READ
accuracy-length Pareto frontier, and cross-lingual invariance
when `pair_id` + `language` are present (explicit no-data
otherwise). Partial/error rows are preserved and counted,
never silently dropped or scored. The `crosslingual-invariance`
extension generates the same question and ideal answer in
Arabic/English/German variants sharing an engine-private
`pair_id`. These reports strengthen measurement evidence;
they do not change the headline verdict or claim validity
beyond the stated limits (premise hH remains unproven).

**Format clarity.** The engine format is taught explicitly
before measurement. Knowing it is not cheating — tasks and
seeds are fresh and answers unknown — and following it is
one measured rule-following component under premise hH, visible in form score
and strictness. The format need not be the theoretically
shortest description; the contract is a clear format plus
proven exact regeneration.

**READ tasks — description language v2.** The prompt teaches an
expressive description language explicitly (region expressions:
`rect`/`frame`/`circle`/`ring`/`ellipse`/`line`/`steps`/`poly`/
`parity`/`bands`, boolean `union`/`inter`/`sub`/`xor`/`not`,
transforms `shift`/`mx`/`my`/`rot`/`scale`, whole-grid
`PAINT`/`FILL`, `MIRRORX`/`MIRRORY`/`MIRRORBOTH`, `TILE`,
`SHIFT`, `FLIPX`/`FLIPY`/`ROT90`, row-run fallback covering
every finite drawing) and asks for the shortest description
*inside this language* regenerating exactly the drawing. Any
description that regenerates it is correct (semantic acceptance);
economy `min(1, canonical/model)` is reported separately, canonical
being the encoder's optimum over its declared strategy space
(rect-union rows, every fill base + deviations, exact primitives,
symmetry fold, tiling, v1 canonical) with a certificate: no
description in that space is shorter (`./lean/DescriptionDSL.lean`,
13 theorems, 0 sorryAx; expressiveness and the refutation of
language-independent shortest included). Shortest is meaningful
only inside a fixed taught language — that is the provable form.
Re-scoring stored DeepSeek READ replies under semantic
acceptance: 0/15 → 10/15 correct (mean economy 0.256 over
the 10 correct replies); the
remaining 5 named a shape without its occupancy profile and
still do not determine the drawing.

## Future goals and roadmap

The long-term goal is for Mizan to become the best-known and most
important standard for measuring model general capabilities: a general,
intelligent measurement engine, not a narrow test. Its generalized
algorithms should read finer and more complex error patterns, probe
models' strengths and weaknesses within certified task families,
choose adversarial tasks itself, compare models by deviation
pattern, and extend through the admission gate to future
language, 3D, Blender-style performance, and other task kinds. Improving the generalized core should
multiply measurement accuracy across branches, and the same engine
should be able to run other benchmarks' tests more intelligently.

That is a goal, not a claim about today. Whether the score measures
general intelligence is earned only through external evidence:
independent reproduction, calibration, and transfer.

The project needs GitHub stars to grow its fame and reach users and
independent replicators. Stars are therefore genuinely useful, but
they are not the scientific goal and never buy a change to the
ruler, scoring, or reported results. [ROADMAP.md](ROADMAP.md) ties community-growth
milestones (first external user, 100/500/1000 stars) to work
they unlock — more models measured, populated READ/noise/
multilingual tracks, IRT calibration, an extensions gallery,
temporal transforms, a future 3D track, and a training-transfer
study — each with its proof obligations and the fairness
invariants that never change. No star count is promised.

## License

Mizan itself is licensed under the Apache License, Version 2.0
only — see `LICENSE`.

The word “OR” in dependency notes does not change that. For example,
the external test-only dependency `proptest` is offered by its
authors under either the MIT license or the Apache License 2.0;
the user of that library may choose either license for that library.
`proptest` is not linked into the engine, and Mizan's own license
remains Apache-2.0 only.
