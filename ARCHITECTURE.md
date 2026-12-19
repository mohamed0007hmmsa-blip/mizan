# Architecture — Mizan (ميزان) Rust workspace

A fixed-ruler, proof-first engine that measures language-model
**general capabilities** through symbol-drawing tasks. The ruler
never changes: tasks are generated fresh from a seed, the ideal
solution is constructed together with the task, and a headline
task is issued only when its solution is *proven* unique.

The engine is Rust only. Python (`./engine/`, at the repository
root alongside `crates/`) is internal: the
reference implementation the Rust port is checked against by the
equivalence harnesses, never a runtime requirement. Lean proofs
live in `./lean/` and stay Lean. The repository root is the
Cargo workspace root; there is no `rust/` subdirectory.

At >30k lines a single crate compiles slowly and hides who owns
what, so the engine is a Cargo **workspace of ten small
single-responsibility crates** with an acyclic dependency graph.
Dependencies point one way only: vocabulary at the bottom,
measurement design at the top, CLI as the composition root. The
runtime is std only — normal dependencies are only between
workspace crates. The sole external crate is proptest
(MIT OR Apache-2.0), a dev-dependency of engine-verify used
only by its property tests (`tests/proptest_scoring.rs`); it
is never linked into the engine.

## Dependency graph

```mermaid
graph BT
    core["engine-core<br/>blocks · program · pyrng · pyset · helpers"]
    rules["engine-rules<br/>rules"]
    verify["engine-verify<br/>verify · scoring"]
    uniq["engine-uniqueness<br/>propagate · uniqueness"]
    text["engine-text<br/>textgen · semantic · custom<br/>compositional · axes"]
    gen["engine-generation<br/>drawing"]
    audit["engine-audit<br/>audit"]
    comp["engine-complexity<br/>complexity · held_out · inference<br/>levels · planning"]
    ext["engine-extensions<br/>extension contract · registry · noise-channel<br/>mixed-language · glyph-drawing · noise-distort-letter"]
    cli["engine-cli<br/>symbol-engine binary · engine facade · examples"]

    rules --> core
    verify --> core
    verify --> rules
    uniq --> core
    uniq --> rules
    uniq --> verify
    text --> core
    text --> verify
    text --> uniq
    gen --> core
    gen --> rules
    gen --> verify
    gen --> uniq
    gen --> text
    audit --> core
    audit --> rules
    audit --> verify
    audit --> text
    comp --> core
    comp --> rules
    comp --> verify
    comp --> uniq
    comp --> text
    comp --> gen
    comp --> audit
    cli --> core
    cli --> rules
    cli --> verify
    cli --> uniq
    cli --> text
    cli --> gen
    cli --> audit
    cli --> comp
    ext --> core
    ext --> text
    cli --> ext
    audit -. "dev only (tests)" .-> gen
```

Reading the graph (why each edge exists, and the one cycle that
had to be broken):

- **engine-core** depends on nothing. It is the shared vocabulary:
  `Block`/`Drawing`, `Rule`/`Task`, the CPython-exact RNG
  (`PyRandom`) and set table (`PySet`/`CellSet`), and the
  Python/JSON string helpers. Everything speaks this vocabulary,
  so it must not know what a rule means or how a task is scored.
- **engine-rules** is the one rule system (checkers, canonical
  rule text, feasibility). It needs only the core model.
- **engine-verify** scores answers (binary verdict, content
  score, form score) and hosts `scoring`: user-adjustable
  relative scoring profiles. The split is the dispute boundary
  (Mohamed, 2026-12-18): the proven unique solution and the
  deterministic right/wrong verdict are fixed core; only the
  relative points deducted for violations (cells, rules per
  kind, form per kind, semantic wrongness) are configurable,
  under validated non-negative weights so monotonicity and
  verdict invariance hold for every profile. A verdict is
  defined by rule satisfaction, hence the edge to engine-rules.
- **engine-uniqueness** proves exactly one solution exists:
  deterministic forced propagation (`propagate`, scales to any
  size) and the exhaustive counter/discriminator loop
  (`uniqueness`, legacy path). It needs rule semantics to
  propagate/count, and the scorer because its difficulty floor
  checks one-cell mutants through real verification.
- **engine-text** is where text and drawing meet: `textgen`
  (the exact description/prompt a model sees), `semantic`,
  `custom`, `compositional`, `axes`. It proves its tasks unique
  (engine-uniqueness) and scores/validates through engine-verify.
- **engine-generation** (`drawing`) is the headline generator.
  A task is not finished until its description/prompt text is
  filled in, so generation depends on engine-text — and therefore
  engine-text must **not** depend back on generation. That cycle
  is broken by keeping `CellSet`/`PySet` in engine-core (core
  vocabulary) instead of in `drawing`; `drawing` re-exports them
  so `drawing::PySet` / `drawing::CellSet` keep working.
- **engine-audit** runs the nine no-global-planning shortcut
  baselines through the real checker/scorer and reads task text
  like a model would. It never generates the tasks it audits —
  its only edge to generation is a dev-dependency so its tests
  can audit real generated tasks.
- **engine-complexity** is the measurement-design layer
  (complexity mechanisms, held-out gap, inference, levels
  ladder, planning). It composes everything below it; nothing
  except the CLI depends on it.
- **engine-extensions** is where future complexity features
  plug in without touching seed generation, battery fairness or
  the unique-solution guarantee (see "Extension contract"
  below). It depends on engine-core and engine-text (the
  semantic layer's canonical glyph tables and JSON parser,
  reused — never duplicated — by the glyph/dataset machinery;
  nothing in engine-text depends back): an extension receives
  a seed and parameters and returns a task plus its proven
  ideal, so adding one cannot perturb existing families, seeds
  or verdicts. Extensions: `noise-channel`, `mixed-language`,
  `glyph-drawing`, `noise-distort-letter`.
- **engine-cli** is the composition root: the `symbol-engine`
  binary, the equivalence-dump examples, and the `engine`
  library facade that re-exports every crate's modules under
  their old single-crate paths (`engine::drawing`,
  `engine::levels`, `engine::json_str`, …), so existing callers
  did not change when the workspace split. It contains no engine
  logic.

Each crate also has its own `README.md` and `src/lib.rs` header
stating its responsibility, why it depends on each dependency,
and what it must not do.

## Module map

Line counts as of the workspace restructure (2026-12-18);
`docs/tokei.txt` and the 3D map regenerate current numbers.
"Depends on" lists workspace crates referenced from the file
(`audit.rs` references generation only from its tests;
`pyset.rs` mentions it only in a doc comment).

| File | Lines | Responsibility | Depends on |
|---|---:|---|---|
| `crates/engine-core/src/blocks.rs` | 407 | `Block`, `Drawing` — one cell = colour + symbol | — |
| `crates/engine-core/src/program.rs` | 558 | `Rule`, `Task` — the shared task model | — |
| `crates/engine-core/src/pyrng.rs` | 473 | bit-exact CPython `random.Random` (MT19937) | — |
| `crates/engine-core/src/pyset.rs` | 399 | CPython set-table order; `Cell`/`CellSet` | — |
| `crates/engine-core/src/helpers.rs` | 109 | Python/JSON string helpers (`json_str`, `py_repr_str`, …) | — |
| `crates/engine-rules/src/rules.rs` | 1897 | the one rule system: checkers, canonical text, feasibility | core |
| `crates/engine-verify/src/verify.rs` | 1353 | scoring: binary verdict, content/form scores, answer parsing | core, rules |
| `crates/engine-verify/src/scoring.rs` | 1141 | adjustable relative scoring profiles over the fixed verdict | core, rules |
| `crates/engine-uniqueness/src/propagate.rs` | 1208 | forced propagation; `prove_unique` | core, rules |
| `crates/engine-uniqueness/src/independent.rs` | 1313 | independent semantics + full-domain brute force + seeded adversarial fuzz + proof-level labels | core, rules |
| `crates/engine-uniqueness/src/uniqueness.rs` | 3194 | exhaustive counting + discriminator loop; expanded any-symbol domain for unconstrained mode | core, rules, verify |
| `crates/engine-text/src/textgen.rs` | 848 | describe / prompt / prompt_symbol / read_prompt / parse | core, verify |
| `crates/engine-text/src/semantic.rs` | 1319 | semantic drawing: arithmetic, glyphs (incl. Arabic), words | core, verify, uniqueness |
| `crates/engine-text/src/custom.rs` | 3417 | any external question with a known answer → drawing task | core, verify, uniqueness |
| `crates/engine-text/src/compositional.rs` | 2078 | several parts in one grid with spatial relations | core, verify, uniqueness |
| `crates/engine-text/src/axes.rs` | 3186 | orthogonal parameter axes: script, alphabet, scale, layout, relations | core, verify, uniqueness |
| `crates/engine-text/src/prompt_ast.rs` | 1017 | prompt AST inverse parser, correspondence + semantic-gap labels, mutation attack | core, uniqueness |
| `crates/engine-generation/src/drawing.rs` | 3448 | task generators: propagation path + legacy exhaustive path | core, rules, verify, uniqueness, text |
| `crates/engine-audit/src/audit.rs` | 1054 | nine shortcut baselines, gain | core, rules, verify, text (+ generation in tests) |
| `crates/engine-audit/src/stereotypy.rs` | 661 | distribution/stereotypy metrics, log10 state space, thinking-cost proxies | core, rules, text |
| `crates/engine-complexity/src/complexity.rs` | 3885 | creative-complexity mechanisms, measured parameters | core, verify, uniqueness, text, generation, audit |
| `crates/engine-complexity/src/held_out.rs` | 888 | held-out measurement; specification gap as a number | core, verify, generation, audit |
| `crates/engine-complexity/src/inference.rs` | 550 | reverse-inference tasks (infer the rule / resemblance) | core, rules, verify, text |
| `crates/engine-complexity/src/levels.rs` | 284 | difficulty ladder (calls `generate_task`) + per-model level | core, verify, generation |
| `crates/engine-complexity/src/planning.rs` | 954 | non-spatial planning: text maze, blocksworld-lite | core |
| `crates/engine-complexity/src/adversarial.rs` | 554 | randomised adversarial suite beside formal proof (criteria + proof levels) | core, uniqueness, text, generation, audit |
| `crates/engine-complexity/src/diversity.rs` | 1456 | generator diversity: entropy/coverage/concentration, duplicates/rejection, structural similarity, held-out combinations, stratified diverse batches (evidence in `crates/engine-complexity/DIVERSITY.md`) | core, generation, verify |
| `crates/engine-extensions/src/extension.rs` | 522 | extension contract (`TaskExtension`), registry validation, strict-distinct extension batteries | core |
| `crates/engine-extensions/src/noise.rs` | 809 | noisy-channel tasks: obfuscated question, answer re-encoded in the same pattern | core |
| `crates/engine-extensions/src/dataset.rs` | 537 | built-in question dataset (1638 enumerated distinct entries) + user data files | text (JSON parser) |
| `crates/engine-extensions/src/mixed.rs` | 700 | mixed-language tasks: per-word Arabic/English/German, separator-glyph patterns | core |
| `crates/engine-extensions/src/glyph.rs` | 439 | glyph-drawing tasks: letter with symbols only or in a distracting composition | core, text (glyph tables) |
| `crates/engine-extensions/src/distort.rs` | 595 | noise-distort-letter tasks: one intruder letter per word, donor/positions unstated | core |
| `crates/engine-cli/src/lib.rs` | 64 | `engine` facade: re-exports all modules | all |
| `crates/engine-cli/src/battery.rs` | 1041 | strict-distinct task batteries: presets, profiles, seed encoding | via facade |
| `crates/engine-cli/src/leaderboard.rs` | 483 | leaderboard by capability track from result JSONL; overall only alongside tracks | text (JSON parser), core |
| `crates/engine-cli/src/main.rs` | 1135 | `symbol-engine` CLI (gen/semantic/custom/compositional/score/battery/extension/leaderboard) | via facade |
| `crates/engine-cli/examples/legacy_dump.rs` | 350 | equivalence dump for the legacy generator | via facade |
| `crates/engine-cli/examples/axes_dump.rs` | 619 | equivalence dump for axes/complexity/held-out/inference/levels/planning | via facade |

Each module is a faithful port of its Python counterpart
(`engine/blocks.py` → `blocks.rs`, `engine/shortcut_audit.py` →
`audit.rs`, `random.Random` → `pyrng.rs`, …). Same seed = same
task, byte-identical prompt/description; that is why CPython
behaviour (RNG stream, set iteration order) is reproduced
exactly where the Python engine depends on it.

## Data flow: seed → task → prompt → score

```
seed
  │  PyRandom (engine-core): bit-exact CPython random stream
  ▼
candidate construction (engine-generation / engine-text /
  engine-complexity): ideal drawing + rules built together
  (witness-first), RNG call order identical to Python
  │
  ▼
uniqueness proof (engine-uniqueness): propagate::prove_unique,
  or exhaustive count + discriminator loop on the legacy path.
  No proof → task is not issued for headline measurement.
  │
  ▼
task text (engine-text::textgen): description, prompt,
  prompt_symbol, read_prompt — the exact text the model sees.
  TASK id and SEED stay in the engine's private record; they
  never leak into what the model must produce.
  │
  ▼
model answer (raw text, no tools/internet, no thinking limit)
  │
  ▼
score (engine-verify): binary verdict (exact, fixed core),
  content score and form score reported separately, every cell
  deviation counts; then the adjustable relative layer
  (scoring profiles) prices violations for imperfect replies
  without ever moving the verdict or the proven ideal.
  Shortcut gain (engine-audit) and level/held-out
  aggregation (engine-complexity) sit on top of the verdicts.
```

## General kernel: witness-first, any modality

Mohamed's expanded vision (2026-12-19): Mizan is a general
engine for huge future ideas — images, 3D, Blender scenes and
additions not yet named — not only text grids. The core is a
certified constructive generation kernel
(`crates/engine-extensions/src/general.rs`, full design in
[`docs/general-engine-architecture.md`](docs/general-engine-architecture.md)):

- Sample a latent recipe/world from a seed; construct the
  witness (ideal solution) **with** the public task, never by
  searching the answer space afterwards.
- Emit a compact certificate (reconstruction, propagation,
  injective encoding, invariant system, equivalence
  canonicalization, or composition) proving the public
  constraints force exactly one acceptance class.
- Verify cheaply: near-linear in task + witness + certificate,
  never brute force over a huge image/3D/Blender solution
  space. Generation and judging stay cheap; only the tested
  model's inference is expensive.
- Admit or refuse with no exceptions: witness satisfaction,
  uniqueness, prompt binding, encoding faithfulness, declared
  answer domain/equivalence and step budget must all pass.

Text/grid families are the first adapters. Image, 3D and
Blender adapters mount through `DomainAdapter`, owning their
canonical representation, renderer/parser, equivalence and
certificate checker while the kernel owns admission and verdict
discipline. Honest boundaries: a witness alone is not
uniqueness, a fingerprint is not uniqueness, a many-to-one
renderer can destroy uniqueness, approximate similarity never
decides the verdict, and Blender is a sandboxed
execution/rendering adapter whose output is canonicalized and
checked by Mizan — never an oracle and never trusted as opaque
`.blend` bytes.

## Extension contract: complexity plugs in, the ruler does not move

Mohamed's requirement (2026-12-18): any future complexity
addition must slot into the engine without rebuilding it and
without disturbing seed generation fairness or the
one-proven-solution guarantee. The mechanism is
`crates/engine-extensions`:

- **Contract.** An extension implements `TaskExtension`:
  `generate(seed, params) -> ExtensionTask` (deterministic in
  the seed; the ideal is constructed with the task,
  witness-first), `score(task, answer) -> ExtensionScore`
  (verdict 1.0 iff the answer is exactly the ideal, with
  content/form diagnostics alongside), and
  `uniqueness_obligation()` — a stated proof obligation for why
  exactly one answer can score verdict 1.0. Unknown parameters
  are rejected loudly.
- **Registry validation.** Registration alone does not admit an
  extension to measurement. `Registry::validate` probes it:
  determinism (same seed, same task), ideal passes with verdict
  1.0, mutations of the ideal fail, probe seeds give
  pairwise-distinct prompt+ideal pairs, every probed task
  claims `unique = true`. A failing extension is rejected with
  the violated invariant named; it can never silently enter a
  battery.
- **Batteries.** `Registry::generate_battery` re-validates, then
  applies the same strict-distinct discipline as the core
  battery: duplicates advance the seed deterministically and
  are counted; finite-space exhaustion is a loud error, never
  an emitted collision.
- **Preservation proof.** `./lean/NoiseChannel.lean` §4 proves
  that any contract-satisfying extension keeps the verdict
  invariant (score 1 iff ideal) and that strict-distinct
  acceptance over any candidate stream — the extension's alone
  or mixed with existing families — emits a pairwise-distinct
  battery. Adding an extension therefore cannot break seed
  distinctness or verdict exactness; existing families, seeds
  and scores are untouched because extensions are leaf
  machinery (core, plus text's glyph tables/JSON parser read
  only) and nothing depends on them except the CLI.

### First extension: noisy-channel tasks

The engine asks a question (generated arithmetic/reverse, or a
custom question with known answer) but sends it obfuscated:
symbols interleaved between the letters in a specified pattern.
The model must understand the language, decode the pattern,
answer, and encode the answer back interleaved with the same
noise pattern at exact precision — linguistic understanding,
generative encoding and creativity within a rule in one task.
Styles: `fixed`, `alternating`, `runs`, `mirrored`,
`permutation` (seed-derived alphabet substitution, stated in
the prompt). Difficulty axes: `density` 1..=4, style,
`language` en/ar/de, question kind. The pattern is
deterministic from the seed and stated exactly in the prompt;
decoding is positional, proven injective with
`decode(encode(x)) = x` for every style
(`./lean/NoiseChannel.lean` §1–§3), so the encoded ideal is
the unique verdict-1 answer. Scoring separates knowing from
encoding: `exact`, `right_answer_wrong_encoding`,
`wrong_answer_right_encoding`, `both_wrong`, `undecodable`,
with content/form scores and the decoded answer reported
alongside the verdict. Refuted boundaries, stated honestly:
naive strip-the-noise decoding is not injective if content may
contain the noise symbol (hence positional decoding plus a
loud disjointness check at generation), and zero density is
the identity (hence density ∈ 1..=4).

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

### Mixed-language tasks and the question dataset

Each question word is rendered in a seed-chosen language
(Arabic/English/German, extensible by adding a vocabulary
column), so meaning must be understood across languages; every
word is decomposed into letters interleaved with separator
glyph patterns (`_+_`, `-=-`, `~^~`, `.:.`, … 16 shapes;
styles `fixed|alternating|growing|mirrored`), and the answer
must be re-encoded in exactly the specified pattern — general
linguistic intelligence, instruction following and encoding in
one task. Questions come from a built-in dataset of **1638
procedurally enumerated, pairwise-distinct entries** (compact
templates + trilingual vocabulary; forms: arithmetic,
translation, reverse, letter-count, first/last letter,
sequence, comparison, parity, double, half — every answer
known by construction), from a user data file, or both mixed
(`source=builtin|user|mixed`). User format: a JSON array of
`{"question": "...", "answer": "..."}` (optional `"form"`), or
`{"items": [...]}`; duplicates and empty entries are rejected
loudly. Separator patterns are derived disjoint from the plain
answer, decoding is positional and proven injective
(`./lean/MixedLanguage.lean`), and scoring separates
understanding from encoding exactly as in the noisy channel.
`extension dataset [--data-file path]` reports counts,
distinct counts and the form distribution.

### Glyph-drawing tasks

Draw a letter (e.g. Arabic ي, dots below the body) textually
with symbols only (`mode=symbols`), or inside a mixed
words+symbols+shapes composition designed to distract
(`mode=mixed-distract`): the glyph box plus a deterministic
distractor-cycle background, every cell fixed by the stated
conditions and verified as one whole composition. Bitmaps are
the semantic layer's canonical glyph tables, reused, never a
second table. Scoring separates glyph from frame:
`right_glyph_wrong_frame`, `wrong_glyph_right_frame`,
`both_wrong`, with ink-cell content and whole-grid form scores.

```sh
symbol-engine extension dataset
symbol-engine extension gen --name mixed-language --seed 42
symbol-engine extension battery --name mixed-language \
    --count 20 --seed-start 7000 --param source=mixed \
    --param data_file=my-questions.json
symbol-engine extension gen --name glyph-drawing --seed 7 \
    --param letter=ي --param mode=mixed-distract
```

## Leaderboard by track, and format clarity

Results are reported split into capability tracks (branches) —
spatial 2D, noise/multilingual decoding, symbolic glyph
drawing, semantic/compositional, custom question, READ
description economy — with the overall row only alongside them,
never as a single merged number, because a merged number hides
the strength/weakness profile (refuted as sufficient in
`./lean/Leaderboard.lean`: models can tie overall while differing
on every track). `symbol-engine leaderboard LABEL=results.jsonl
[--note LABEL=text] [--format md|json]` generates it from runner
JSONL; track assignment is a partition, duplicate scored rows
collapse only when identical, provider errors are counted
separately, and an unmeasured track is no-data, not zero.

Format clarity is part of the contract: the engine's format is
taught explicitly before measurement. Knowing it is not
cheating — tasks/seeds are fresh and answers unknown — and
following it is measured intelligence (rule-following). The
format need not be theoretically shortest; the contract is a
clear format plus proven exact regeneration.

## Where the proofs live

- **Per-task uniqueness** is proven at generation time by
  `engine-uniqueness` (above), not sampled.
- **Scoring profiles** — verdict invariance under every valid
  profile, monotonicity under non-negative weights, the exact
  ideal uniquely maximal, and the refutations (negative weights
  break monotonicity, zero weights collapse relative
  distinctions, profile choice can flip the relative order of
  two imperfect replies) are proven in
  `./lean/ConfigurableScoring.lean` for the abstract model;
  the Rust implementation is fuzz-tested against the same
  invariants.
- **Theory** — that success without general capability gets
  provably harder/costlier as engine complexity and coverage
  grow, symbolic expressive power, refutations of the tempting
  absolute forms — is proven or refuted in Lean in `./lean/`.
  What is measured is *general capabilities*: a necessary gate
  for general intelligence, not a proof of it. Premise hH
  (held-out performance = general intelligence itself) is
  explicit and unproven by design; `held_out` measures the
  specification gap, it does not discharge hH.

## Equivalence story

The ruler must not change, so the Rust engine is checked
field-by-field against the Python reference (`./engine/`) by
four harnesses at the repository root (Python is only the
checker here, never a runtime
dependency). Build first, then:

```sh
cargo build --all-targets
python3 equivalence.py         # propagation families + semantic + scoring
python3 equivalence_new.py     # custom + compositional
python3 equivalence_legacy.py  # legacy exhaustive generator
python3 equivalence_axes.py    # axes/complexity/held-out/inference/levels/planning
```

Each exits nonzero on any mismatch (only embedded wall-clock
seconds in `uniqueness_detail` are normalised; node counts must
match exactly). The levels ladder is covered by the
`levels-ladder-42-3` case in `equivalence_axes.py`, which runs
the real `ladder_tasks` → `generate_task` path in both
languages. The workspace restructure itself was verified by
re-running all four harnesses plus `cargo fmt --check`,
`cargo clippy --all-targets -- -D warnings` and `cargo test`
(74 tests, same count as the single crate).

## Code map and the tools that generate it

`docs/code-map-3d.html` is a self-contained interactive 3D map
(no CDN, no external assets): nodes are the workspace crates and
their modules sized by line count, edges are crate dependencies
from `cargo metadata` and cross-crate module dependencies parsed
from `use` statements. Drag to rotate, wheel to zoom, click a
node to focus its neighbours. Regenerate everything with:

```sh
python3 tools/gen_code_map.py
```

which also rewrites `docs/cargo-tree.txt`, `docs/depgraph.dot`
(Graphviz; render with `dot -Tsvg depgraph.dot -o depgraph.svg`),
`docs/module-tree.txt` and `docs/tokei.txt`. Every generated
file is stamped with the tool and version that produced it; a
missing tool is reported as missing, never faked.

Tools evaluated/used, with licenses (2026-12-18):

| Tool | Version | License | Used for |
|---|---|---|---|
| `cargo metadata` / `cargo tree` | cargo 1.100.1 | MIT OR Apache-2.0 | crate graph (source of truth), `cargo-tree.txt`, DOT graph |
| tokei | 15.0.0 | MIT OR Apache-2.0 | line counts (`docs/tokei.txt`) |
| cargo-modules | 0.28.0 | MPL-2.0 | module tree (`docs/module-tree.txt`); external tool only, no code merged |
| cargo-depgraph | 1.6.0 | GPL-3.0-or-later | **rejected** — GPL; the DOT graph is generated from `cargo metadata` instead |
| three.js / 3d-force-graph | — | MIT | evaluated for the 3D view; not vendored — a large minified blob was judged worse than the small purpose-written canvas viewer in the generated HTML, fed by the same real metadata |
| proptest | 1.12.0 (pinned in `Cargo.lock`) | MIT OR Apache-2.0 | property-based tests of the scoring core; **dev-dependency of engine-verify only** (default-features off), never linked into the engine; transitive dev-deps likewise MIT/Apache-2.0 |
| cargo-arc | 0.6.2 | MIT OR Apache-2.0 (verified in the crate's `Cargo.toml` + `LICENSE-MIT`/`LICENSE-APACHE`) | collapsible arc diagram of crates/modules and their `use` dependencies: `docs/arc-diagram.svg`; also offers `cargo arc check` architecture rules (`arc-rules.toml`) — evaluated, no rules file adopted yet |
| cargo-atlas | 0.19.1 | MIT OR Apache-2.0 (verified in the crate's `Cargo.toml` + `LICENSE-MIT`/`LICENSE-APACHE`; bundled Pele 1.8.0 renderer MIT, per its `NOTICE`) | file-level call-dependency diagram of all ten packages including `engine-extensions`: `docs/atlas-dependencies.svg` (SVG needs Node.js ≥ 20); regenerated 2026-12-18 from the current workspace (atlas reported: drew all 10 packages) |

The two SVG diagrams are generated from the real workspace
(not by `tools/gen_code_map.py`) with, from the repository root:

```sh
cargo arc -o docs/arc-diagram.svg
cargo atlas dependencies --relation calls --as svg --out docs/atlas-dependencies.svg
```

`docs/arc-diagram.svg` (387,640 bytes) is the
readable overview; `docs/atlas-dependencies.svg` (165,851
bytes) draws every file-level call edge, so it is
very tall — scope it (e.g. `cargo atlas dependencies
crates/engine-complexity/src --as svg`) for a readable view.
Atlas also writes sidecars beside the SVG: the Mermaid source
`docs/atlas-dependencies.mmd` (29,519 bytes) is kept; the
~11M JSON evidence file is not kept in the repo.

Install the optional tools user-locally with
`cargo install --locked tokei cargo-modules cargo-arc cargo-atlas`.
On the development VM `/tmp` is a 512M tmpfs and a plain
`cargo install cargo-arc` failed there with `No space left on
device (os error 28)`; setting `TMPDIR` to a workspace
directory made both installs succeed. The engine itself
has no external runtime dependencies; these tools only
document it, and proptest only tests it.

## Build-time note

Measured 2026-12-18 on the development VM (debug profile,
`time cargo build` after touching one file; a tool install was
running in the background during both measurements):

| Touch | Single crate (before) | Workspace (after) |
|---|---:|---:|
| leaf module (`planning.rs`) | 11.8 s (whole crate) | 5.6 s (complexity + cli) |
| core module (`blocks.rs`) | 12.4 s | 11.1 s (everything depends on core) |
| crate root (`lib.rs`) | 15.4 s | 2.0 s (cli facade only) |

The win is incremental: editing a leaf crate no longer rebuilds
the other ~26k lines. A core edit still rebuilds the world —
that is the dependency graph being honest.
