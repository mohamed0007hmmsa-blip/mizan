# Mizan (ميزان) — symbol-engine (Rust)

A fixed-ruler, proof-first engine that measures language-model
**general capabilities** through symbol-drawing tasks. The ruler
never changes: tasks are generated fresh from a seed, the ideal
solution is constructed together with the task, and a task is only
issued for headline measurement when its solution is *proven*
unique. Models are measured raw — no internet, no tools, no
thinking limits — so the score reflects logical inference, not
memorised tool use or harness engineering.

This workspace is the Rust port of the Python engine (`./engine/*.py`),
ordered by Mohamed on 2026-12-18. The ruler must not change:
divergence from the Python engine is a bug, and the equivalence
harness below checks that continuously. Lean proofs stay in
`./lean/`; the workspace runtime is std-only (normal
dependencies only between its own crates). The sole external
crate is proptest 1.12.0 (MIT OR Apache-2.0), a
dev-dependency of engine-verify for property tests of the
scoring core, never linked into the engine. Python is internal
only — the equivalence reference below, never a runtime
requirement.

Homepage: <https://github.com/mohamed0007hmmsa-blip/mizan>

## Future goals

The ambition for Mizan is to become the best-known and most
important standard for measuring model intelligence — a general,
intelligent measurement engine, not a narrow test: generalized
algorithms that read finer and more complex error patterns, catch
any model's strengths and weaknesses (including in an adversarial
mode where the engine itself chooses what to put to the model),
compare models by their deviation patterns, and extend to future
task kinds (language, 3D, Blender-style performance tracing, and
beyond) without artificial limits. Improving the generalized core
should multiply measurement accuracy across every branch, and the
same engine should be able to run other benchmarks' tests more
intelligently than they run themselves.

That is a goal, not a claim about today: whether the score
measures general intelligence is the hardest question, answered
only by accumulating external evidence (independent reproduction,
calibration, transfer), and this README states the current limits
plainly below. Reaching the goal also needs an audience: the
project needs GitHub stars to grow its fame and reach the users
and independent replicators who can test it. A star is therefore
genuinely useful — see [ROADMAP.md](ROADMAP.md) — while stars
never buy a change to the ruler.

## Download (no programming needed) — not yet published

No prebuilt release archives are claimed as published yet
(checked locally 2026-12-20): the release workflow
(`.github/workflows/release.yml`, five portable archives —
Windows x86_64, macOS arm64/x86_64, Linux x86_64/arm64, each
with a `.sha256` checksum, `START-HERE.txt` and the license)
exists in the local working copy, but it is not in this
uploaded tree or on GitHub yet, so
there is no verified archive to download from the
[Releases page](https://github.com/mohamed0007hmmsa-blip/mizan/releases)
at the time of this check. Until a tagged release with
checksums actually appears there, build from a clone instead:
`./install.sh` (Linux/macOS) or `.\install.ps1` (Windows)
builds once and opens the easy UI, or use the Quickstart
below. Do not trust any archive that does not come with a
matching `.sha256` file.

Running the program opens the easy UI in your browser by itself
at `http://127.0.0.1:7878`. Connect your model there (your key,
a local model, or the no-key demo), pick difficulty and task
count, and watch the live score and final strength/weakness
report.

## Documentation

Start here, in this order:

- [Release notes v0.1.0](docs/RELEASE-v0.1.0.md) — what's in the
  release, verification commands, checksum instructions, and
  exactly what is and is not claimed (including premise hH).
- [CHANGELOG.md](CHANGELOG.md) — notable changes per version.
- [ARCHITECTURE.md](ARCHITECTURE.md) — the ten-crate workspace,
  dependency graph, module map, data flow, and the generated code
  maps in [`docs/`](docs/) (including the interactive 3D map,
  `docs/code-map-3d.html`).
- [lean/INDEX.md](lean/INDEX.md) — the linked Lean proof corpus,
  audited totals, and what each file proves or refutes.
- [research/verification-matrix.md](research/verification-matrix.md)
  — claim-by-claim evidence layers (unbounded Lean model, bounded
  Kani code checks, tested counts) and their exact boundaries.
- [research/quality-certificate.md](research/quality-certificate.md)
  — what was verified, with counts, and the known limits.
- [General engine architecture](docs/general-engine-architecture.md)
  — witness-first kernel for future image / 3D / Blender /
  interactive adapters: solution generated with the question,
  compact certificate verified cheaply, no brute-force judging.
- [Three-way development loop](docs/development-loop.md) —
  Mohamed, Muse team and Copilot developing together during
  the build: proposal packets, adversarial review, evidence
  levels, upload/CI verification, re-review on the new commit.
- [ROADMAP.md](ROADMAP.md) — milestones and the invariants that
  never change. [CONTRIBUTING.md](CONTRIBUTING.md),
  [SECURITY.md](SECURITY.md), and
  [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) cover contributing and
  project conduct.

## Easy UI for non-programmers

Prebuilt archives are not yet published (see *Download*
above), so today this runs from a clone: `./install.sh`
(Linux/macOS) or `.\install.ps1` (Windows) builds once and opens
the same UI. In the page you connect your own model — a remote
OpenAI-compatible provider with your API key, or a local model
(Ollama, LM Studio; key optional). The UI can detect your
provider from the key's prefix shape and/or the provider site
URL and guess its OpenAI-compatible base URL (any manual
OpenAI-compatible base URL + key also works), then fetch the
provider's model list and filter it to free, paid, or all
available models (free/paid from the provider's pricing fields
when present; unpriced models are labelled unknown, never
guessed free). Pick difficulty and task
count, and watch the score live during the run. The final report
shows the strength range, weakness range, score per test family,
the full conversation/context with the program, and the weakness
profile. Your key stays in process memory only: never written to
disk, never logged, never echoed back; disconnecting or stopping
the program erases it. The terminal CLI below remains for experts.

## Quickstart

The repository root is the Cargo workspace root — there is no
`rust/` subdirectory to enter. The Python reference (`./engine/`),
Lean proofs (`./lean/`), research notes (`./research/`) and
measurement runs (`./runs/`) sit at the same root, alongside
`crates/`. From a fresh clone, at the repository root:

```sh
cargo build
./target/debug/symbol-engine gen --seed 42 --family pyramid --size 7x7 > /tmp/mizan-task.json
cat /tmp/mizan-task.json
python3 -c "import json; t=json.load(open('/tmp/mizan-task.json')); print(json.dumps({'task': t, 'answer': '\n'.join(t['ideal_rows'])}))" > /tmp/mizan-score-input.json
./target/debug/symbol-engine score < /tmp/mizan-score-input.json
```

The `gen` command prints one JSON object (the task, its proven
ideal rows, its rules, and the exact prompt a model would see).
Exact output of the command above:

<details>
<summary>Exact <code>gen</code> output (seed 42, pyramid, 7x7)</summary>

```json
{"seed": 42, "family": "pyramid", "width": 7, "height": 7, "unique": true, "ideal_rows": [".,.,.,.,.,.,.", ".,.,red=#,.,.,.,.", ".,red=#,red=#,red=#,.,.,.", ".,.,.,.,.,.,.", ".,.,.,.,.,.,.", ".,.,.,.,.,.,.", ".,.,.,.,.,.,."], "rules": [{"kind": "construction", "params": {"apex_x": "2", "apex_y": "1", "rows": "2", "shape": "pyramid"}}, {"kind": "count", "params": {"n": "4", "op": "==", "target": "color", "value": "red"}}, {"kind": "count", "params": {"n": "4", "op": "==", "target": "symbol", "value": "#"}}, {"kind": "equal_division", "params": {"each": "4", "target": "color", "values": "red"}}, {"kind": "equal_division", "params": {"each": "4", "target": "symbol", "values": "#"}}, {"kind": "position", "params": {"color": "red", "symbol": "#", "x": "1", "y": "2"}}, {"kind": "position", "params": {"color": "red", "symbol": "#", "x": "2", "y": "1"}}, {"kind": "position", "params": {"color": "red", "symbol": "#", "x": "3", "y": "2"}}], "prompt": "Draw on a 7 by 7 grid of blocks, x from 0 to 6 left to right, y from 0 to 6 top to bottom. The base shape family is pyramid; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require. Use only these symbols: -, *, #, +. Use only these colours: red, blue, green, yellow. General rules: Every cell of the pyramid with apex at x=2, y=1 and 2 rows (row widths 1, 3, 5 and so on downward) is filled; this rule alone does not forbid filled cells elsewhere. Exactly 4 blocks hold color red. Exactly 4 blocks hold symbol #. The filled blocks are divided equally among color red, 4 each. The filled blocks are divided equally among symbol #, 4 each. The block at x=1, y=2 must be red #. The block at x=2, y=1 must be red #. The block at x=3, y=2 must be red #. There is exactly one drawing that satisfies all the rules. Answer with ONLY the drawing: 7 lines, each line 7 cells separated by commas; each cell is colour=symbol, or . for an empty cell. No explanation, no other text.", "prompt_symbol": "You are solving a drawing task. No internet, no tools, no search. Think as long as you need, then answer with ONLY the drawing: 7 lines, each line exactly 14 characters. Each cell is two characters: a colour letter followed by a symbol, for example R- or B+. Colour letters: R=red, B=blue, G=green, Y=yellow. An empty cell is .. (two dots). No commas, no spaces, no explanation, just the drawing.\n\nDraw on a 7 by 7 grid of blocks, x from 0 to 6 left to right, y from 0 to 6 top to bottom. The base shape family is pyramid; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require. Use only these symbols: -, *, #, +. Use only these colours: R, B, G, Y. General rules: Every cell of the pyramid with apex at x=2, y=1 and 2 rows (row widths 1, 3, 5 and so on downward) is filled; this rule alone does not forbid filled cells elsewhere. Exactly 4 blocks hold color R. Exactly 4 blocks hold symbol #. The filled blocks are divided equally among color R, 4 each. The filled blocks are divided equally among symbol #, 4 each. The block at x=1, y=2 must be R #. The block at x=2, y=1 must be R #. The block at x=3, y=2 must be R #. There is exactly one drawing that satisfies all the rules.", "description": "TASK PROP0000002a-pyramid-7x7\nSEED 42\nSIZE 7 7\nSHAPE pyramid\nMODE constrained\nSYMBOLS -,*,#,+\nCOLORS red,blue,green,yellow\nROW 1: 2 red #\nROW 2: 1-3 red #\nRULE construction shape=pyramid apex_x=2 apex_y=1 rows=2\nRULE count target=color value=red n=4 op===\nRULE count target=symbol value=# n=4 op===\nRULE equal_division target=color values=red each=4\nRULE equal_division target=symbol values=# each=4\nRULE position x=1 y=2 color=red symbol=#\nRULE position x=2 y=1 color=red symbol=#\nRULE position x=3 y=2 color=red symbol=#\nUNIQUE yes\nEND\n"}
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

The full local gates:

```sh
cargo build --all-targets
cargo test
cargo fmt --check
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
```

**CI status:** the CI workflow (`.github/workflows/ci.yml`) is
live on GitHub with three jobs — Rust (fmt, clippy, build, test,
doc), Python–Rust equivalence, and Lean (pinned toolchain) —
running on pushes to `main`, on pull requests, and on manual
dispatch. There is no dependency-audit job in CI and no release
workflow on GitHub yet: `cargo audit` is a local check (see
`docs/SECURITY-SCAN.md`), and the Windows/macOS/Linux release archives are **not yet
published** — the release workflow exists only in the local
working copy, not in this uploaded tree or on GitHub yet, so no downloadable archive or
checksum is claimed (see *Download* above). Local gates above remain
the same checks CI runs.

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
The proofs use no Mathlib and no `native_decide`.

Minimum Rust version: 1.87 (edition 2021), as declared in
the workspace `Cargo.toml`. `python3` is needed only for the
score-input wrapping above and the equivalence harness below;
the engine itself has no Python runtime dependency.

## Status: what is implemented, what is evidence, what is not yet external

| Area | Status | Evidence and limits |
|---|---|---|
| Rust engine: ten crates, CLI (`gen`, `semantic`, `custom`, `compositional`, `battery`, `extension`, `score`, `leaderboard`, `analyze`, `adaptive`, `diagnose`, `escalate`, `attack`, `compare`, `manual`, `trace`, `space`, `attack-rounds`, `ui`) | Implemented | Quickstart above runs verbatim from the repository root; gates are `cargo build/test/fmt/clippy/doc`. |
| Per-task uniqueness for headline tasks | Implemented | `prove_unique` (forced propagation) or the exhaustive counter certifies exactly one solution; unproven tasks stay out of headline measurement. |
| Python–Rust equivalence | Evidence present in repo | `equivalence*.py` harnesses against `./engine/`; last full match is recorded in `./research/quality-certificate.md`. Run by CI; `equivalence.py` re-verified runnable from the repository root on 2026-12-18 (ALL MATCH). |
| Lean theory proofs | Evidence present in repo | `./lean/` as one linked structure (`Foundation.lean` shared helpers, `Master.lean` composing all 51 other modules into `MizanMaster.mizan_master`; one-command check from the root: `sh lean/build.sh`; toolchain pin `leanprover/lean4:v4.36.0` in `lean-toolchain`), claim-by-claim matrix in `./research/verification-matrix.md`. They prove the abstract model under named premises, not the Rust binary; premise hH remains explicitly unproven. CI includes a Lean job. |
| CI + release downloads | CI live; downloads not yet | `.github/workflows/ci.yml` runs three jobs on GitHub (Rust, equivalence, Lean; no audit job — `cargo audit` is local, see `docs/SECURITY-SCAN.md`). The release workflow exists only in the local working copy, not in this uploaded tree or on GitHub yet, so no Windows/macOS/Linux archive or checksum is claimed as published. |
| Model results | One measured round (2026-12-18) | Table below, with relay-identity and partial-coverage caveats; absolute scores fluctuate between rounds, so this is not a final ranking. |
| External replication / adoption | None claimed yet | No external users or independent replication are reported; `ROADMAP.md` milestones are goals, not results. |
| Generated code maps (`docs/`) | Dated 2026-12-18, stale | Generated 2026-12-18 from the ten-crate workspace (`python3 tools/gen_code_map.py`, `cargo arc`, `cargo atlas`); modules added since (relational/mosaic/nested/crosslingual, syndrome/manual/thinking-trace, UI/analysis) are not in the maps yet — regenerate before citing them as current. |

## Architecture

Ten small single-responsibility crates with an acyclic
dependency graph — see [ARCHITECTURE.md](ARCHITECTURE.md) for
the graph, module map, data flow and the generated 3D code map
(`docs/code-map-3d.html`, regenerate with
`python3 tools/gen_code_map.py`). One module per Python module;
same seed = same task, byte-identical
prompt / prompt_symbol / description on the equivalence
batteries below. That requires reproducing
CPython behaviour exactly where the Python engine depends on it:
`pyrng` is a bit-exact `random.Random` (MT19937 with CPython
seeding), and `drawing::PySet` emulates the CPython 3.12 set table
(candidate lists are built from sets, then `rng.choice`/`shuffle`
run over them).

| Rust | Python | Contents |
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
| `crates/engine-complexity/src/{syndrome_witness,dual_witness,unified_witness,pcas_lc}.rs` | — | deviation witness + locked confirmation (**unvalidated as weakness confirmation**: K6a/K6b untested, K6d killed in its literal form (pre-lock grinding not prevented; context-bound lock is a partial fix, no in-repo caller migrated), only K6c certificate fuzzing survived; syndrome `Puzzle` is scorer-private, only `PresentedPuzzle` (`n`/`q`/`r`) is presentable; see K1–K7 status below) |
| `crates/engine-complexity/src/{manual_tests,thinking_trace,diversity,adversarial,shortcut_gate}.rs` | — | manual tests, thinking traces, diversity, adversarial suite, shortcut gate |
| `crates/engine-extensions/src/*.rs` | — | eight registered extensions + general witness-first kernel (`general.rs`) |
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

All subcommands print one JSON object on stdout; errors go to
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
only, and **within one emitted battery only**: near-duplicates
are not rejected, and two separately generated batteries can
still share tasks. This contract is the core battery's;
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
their kill signals, and K4(ii) specialist/transfer
stereotypy is untested (see K1–K7 status below). Semantic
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
#  "distinctness_guarantee":"strict: prompts, non-empty prompt_symbols, ideals and actual seeds are pairwise distinct",
#  "seed_encoding":"slot","seeds_consumed":...,"seeds_skipped":...,
#  "distinct_tasks":40,"distinct_prompts":40,"prompt_collisions":0,
#  "distinct_prompt_symbols":...,"prompt_symbol_collisions":0,
#  "distinct_ideals":40,"collisions":0,
#  "entries":[{"order":0,"seed":...,"family":...,
#  "size":...,"content":...,"symbol":...,"generated":true,
#  "unique":true,"prompt":...,"ideal_rows":[...]}, ...]}
```

Presets `easy|medium|hard|extreme` are monotone in the
engine's own difficulty score (size,
coupling, content and permutation. A profile JSON may override
`families`, `sizes`, `contents` (`single|multi`), `symbols`,
`permutation`, `seed_start`, `count`, `custom_specs` (rotated
when family `custom` is included, alongside `semantic` and
`compositional`), `strict_distinct` (default `true`),
`seed_encoding` (`slot|grid_index`), and
`max_attempts_per_slot`. Unknown keys/families are rejected loudly.
Concept mapping (PCG quality/diversity/controllability, IRT
difficulty placement, contamination): see
`./research/pcg-irt-concepts-20261218.md`.

## Scoring profiles: fixed core, adjustable relative layer

Evaluation has two layers, and only one is adjustable:

- **Fixed core.** Every headline task has one explicit proven
  solution, and the verdict measures right/wrong against it
  deterministically: 1.0 only for a fully correct reply, else
  0.0. No configuration can change the verdict, make a non-ideal
  reply pass, or make the exact ideal fail. The full relative
  grade (1.0) is likewise reserved for the exact ideal.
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
`generate(seed, params) -> task + ideal`, `score`, and a stated
uniqueness obligation; the registry validates the invariants
(determinism, ideal passes, mutations fail, probe-seed
distinctness, proven-unique claim) before it may enter a
strict-distinct battery. Preservation is proven in
`./lean/NoiseChannel.lean`.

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

Second extension, `mixed-language`: each question word comes
from a different language (Arabic/English/German), every word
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
counting separators. Brute-forcing distortion sites costs a
product of word lengths (exponential in sentence length)
against a linear smart scan — proven in
`./lean/LetterDistortion.lean`.

```sh
symbol-engine extension dataset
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

Three further registered extensions (eight in total, as
`extension list` reports): `crosslingual-invariance` (the same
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

## Equivalence harness

Four Python scripts compare this workspace against the Python engine
field by field and exit nonzero on any mismatch. Build first
(`cargo build`, plus the examples where noted):

```sh
python3 equivalence.py         # propagation families + semantic + scoring
python3 equivalence_new.py     # custom + compositional
cargo build -p engine-cli --example legacy_dump && python3 equivalence_legacy.py
python3 equivalence_axes.py    # axes/complexity/held-out/inference/levels/planning
```

- `equivalence.py` — 81 propagation tasks (symmetry/tiling/pyramid/
  irregular single, symmetry/tiling/pyramid multi,
  symmetry_tiling/symmetry_irregular; sizes 13/25/33; seeds
  1/42/2026) comparing ideal_rows, rules, prompt, prompt_symbol,
  description, unique, plus scoring of the ideal answer and a
  1-cell mutant, plus semantic cases.
- `equivalence_new.py` — ≥20 custom specs (number/word/letter/
  free-text/multi-part/Arabic/mixed/punctuation/explicit-grid/
  symbols/leak-allowed, plus rejection cases) and ≥30 compositional
  seeds, including verdicts for ideal and mutant answers.
- `equivalence_legacy.py` — the legacy exhaustive generator
  (`generate_task`/`generate_full_task`/`generate_tasks`): shape
  kinds, rule-kind sets, symbol modes, palettes, budgets, degenerate
  sizes and error messages. Only `uniqueness_detail`'s embedded
  wall-clock seconds are normalised; node counts must match exactly.
- `equivalence_axes.py` — axes, complexity, held-out, inference,
  levels and planning via `crates/engine-cli/examples/axes_dump.rs`, deep equality
  per category.

## Proof status and honest limits

- **Per-task uniqueness is proven, not sampled.** Headline tasks are
  issued only when deterministic forced propagation
  (`propagate::prove_unique`) certifies exactly one satisfying
  drawing, or the exhaustive counter (`uniqueness::count_solutions`)
  proves it within its node budget. Tasks without proven uniqueness
  stay out of headline measurement. In unconstrained mode ("any
  symbol may be used", and the scorer accepts any symbol) the
  proof is over the **expanded domain** — palette + mentioned
  symbols + one fresh representative symbol, which decides the
  whole infinite symbol domain — never over the finite palette
  alone (`uniqueness::enforce_uniqueness_expanded`).
- **The theory is proven or refuted in Lean** (`./lean/`: 52 files,
  2,637 theorems, 55,824 lines, one linked structure composed by
  `lean/Master.lean` plus standalone attack/witness files,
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
  nine named no-global-planning baselines, never all shortcuts.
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
  proptest suites (36,864 configured cases/run, dev-dependency only),
  differential fuzz vs the Python oracle (4,160 cases, 0
  divergence/false-pass), boundary attacks (0 false pass).
- **Gates** — `cargo fmt --check`, `clippy -D warnings`,
  `cargo test`, rustdoc `-D warnings`, equivalence batteries:
  all exit 0 / ALL MATCH at certification time.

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
similarity above uses magnitude-aware Bray-Curtis for the
same reason. Detail:
`research/k1-k7-dynamic-attack-20261220.md`.

**K1–K7 status (syndrome-witness list, 2026-12-20 post-fixes,
uploaded 2026-12-20).** Of 21 clauses, 6 were killed (K1a,
K2a, K4(i), K4(iii-a), K6d literal, K7a), 4 survived that
clause only (K1c, K4(iii-b), K5a, K6c), and 11 are untested
(K1b, K2b, K2c, K3a, K3b, K4(ii), K5b, K5c, K6a, K6b, K7b);
no K criterion is fully adjudicated, and thresholds were
illustrative defaults, not one preregistered protocol.
(Pre-post-fix wording said 5 killed / 4 survived / 12
untested; the only verdict change is K6d untested → killed
literal. No killed claim was resurrected.) Consequences:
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
original; K4(ii) untested); the puncture count equals q only
with checks removed/neutralised (K5a 99/99 excluded, 80/81
count 1 retained; K5b/K5c untested); locked confirmation is
a discovery heuristic plus certificate hygiene, not
validated weakness confirmation (K6c 0/470 mirror + 0/84 CLI
invalid certificates accepted; K6a/K6b untested; K6d killed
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
model judges another. Prompt issuance is gated by an independent
prompt-to-rules correspondence check: the printed prompt must
parse back to exactly the computed rules and re-render
byte-identically, or the task is refused.

## Measured results (final Rust engine, 2026-12-18)

One identical 30-task battery for every model (symmetry /
tiling / irregular / pyramid at 25/33/41, multi-colour/symbol,
combined couplings, semantic, compositional, custom-converted,
symbol-permuted), generated and scored by this engine, each
reply evaluated immediately as it arrived (streaming mode; the
batch mode re-scored the same replies from disk with identical
results). No internet or tools for the models.

| Model (route as claimed) | Valid | Strict solved | Content-perfect | Mean content error | Mean form error |
|---|---|---|---|---|---|
| GPT-6.1 Sol (relay, xhigh) | 30/30 | 14 | 14 | 30.8% | 29.9% |
| DeepSeek V4.1 Flash 1214 (free route) | 30/30 | 8 | 10 | 10.1% | 10.4% |
| GPT-6 Astra (relay, xhigh) — **partial** | 13/30 | 11 | 11 | 15.4% | 15.4% |

Astra is partial because the provider's daily quota ran out
after 13 tasks, and those 13 were the classic single-colour
slice only (execution order has since been stratified — see
battery profiles above), so its row is **not** comparable with
the full-battery rows. On the shared 13 tasks: Astra 11,
Sol 11, DeepSeek 7 strict. No model solved any of the 8
semantic/compositional/custom tasks strictly. Relay results
measure model + relay (hidden instructions are injected by
that route) and routed identity is as the provider claims.
Absolute scores fluctuate between rounds; treat this as one
round, not a final ranking.

**Correction (2026-12-19):** the two symbol-permuted tasks in
that battery had prompts byte-identical to the unpermuted text
while replies were unpermuted before scoring. Re-scoring the
saved replies against the prompt as printed gives Sol 15/30,
DeepSeek 9/30 and Gemini 4/8 partial; Astra is unchanged at
11/13 because it never attempted those tasks. The historical
rows above are preserved as originally recorded. Regenerating
the same 30 seeds after the prompt-correspondence fix keeps
every seed, rule set and ideal identical (30/30); 23 prompts
change wording to state the computed semantics exactly, and
total prompt length rises from 42,774 to 48,515 characters.
Task sizes, rule counts (475) and cells (29,784) do not change,
so intrinsic task complexity is unchanged; clarity and
measurement complexity increase.

### Leaderboard by track

The merged row above is never the whole report. Results split
into capability tracks — spatial 2D, noise/multilingual
decoding, symbolic glyph drawing, semantic/compositional,
custom question, READ description economy — so a model's
strength in one branch is not hidden by weakness in another.
Generate it from runner result files:

```sh
symbol-engine leaderboard \
  "Sol=./runs/final-rust-sol-20261218.jsonl" \
  --note "Sol=Relay, xhigh; model + relay" \
  "Astra=./runs/final-rust-astra-20261218.jsonl" \
  --note "Astra=PARTIAL 13/30, spatial slice only" \
  "DeepSeek=./runs/final-rust-deepseek1214-20261218.jsonl" \
  "Muse=./runs/muse-results-20261218.jsonl" \
  --note "Muse=In-agent; possible context contamination"
```

Per track it reports tasks, strict, content-perfect, mean
content error, and READ economy when present; overall appears
only alongside the tracks. An unmeasured track is shown as
no-data, not zero. Current populated board:
`./research/leaderboard-20261218.md`.

## Dynamic difficulty: adaptive ceiling finding

`symbol-engine adaptive --track spatial --outcomes 1110010` replays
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
measured intelligence (rule-following), visible in form score
and strictness. The format need not be the theoretically
shortest description; the contract is a clear format plus
proven exact regeneration.

**READ tasks — description language v2.** The prompt teaches an
expressive description language explicitly (region expressions:
`rect`/`frame`/`circle`/`ring`/`ellipse`/`line`/`steps`/`poly`/
`parity`/`bands`, boolean `union`/`inter`/`sub`/`xor`/`not`,
transforms `shift`/`mx`/`my`/`rot`/`scale`, whole-grid
`MIRRORX/Y/BOTH`/`TILE`/`FLIP`/`ROT90`, row-run fallback covering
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
acceptance: 0/15 → 10/15 correct (mean economy 0.256); the
remaining 5 named a shape without its occupancy profile and
still do not determine the drawing.

## Roadmap

Stars are encouragement for development, not the goal in
themselves. [ROADMAP.md](ROADMAP.md) ties community-growth
milestones (first external user, 100/500/1000 stars) to work
they unlock — more models measured, populated READ/noise/
multilingual tracks, IRT calibration, an extensions gallery,
temporal transforms, a future 3D track, and a training-transfer
study — each with its proof obligations and the fairness
invariants that never change. No star count is promised.

## License

Licensed under the Apache License, Version 2.0 — see `LICENSE`.
