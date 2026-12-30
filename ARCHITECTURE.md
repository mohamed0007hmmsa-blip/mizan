# Architecture — Mizan (ميزان) Rust workspace

A fixed-ruler, proof-first engine that measures language-model
**general capabilities** through fresh text tasks, including symbol
drawing, language decoding, semantic composition, relational rules,
custom questions, and READ descriptions. The fixed core is the
verdict against one certified ideal; clarified wording or a changed
task distribution is a labelled ruler version, not a silent merge.
In that fixed-core sense, the ruler does not change: tasks are generated fresh from a seed, the ideal
solution is constructed together with the task, and a headline
task is issued only when its solution is *proven* unique.

The engine is Rust only. The Python reference (`./engine/`) was
deleted; the Rust engine is tested directly, and Python is never
a runtime requirement (it remains only in `lean/*.sh` helpers,
examples, and research scripts). Lean proofs
live in `./lean/` and stay Lean. The repository root is the
Cargo workspace root; there is no `rust/` subdirectory.

The engine is a Cargo **workspace of eighteen crates** with an acyclic
dependency graph: ten engine crates plus eight tool/gate crates
(`mizan-gates-a`, `gates-b`, `mizan-seal-incident`, `mizan-atlas-tools`,
`mizan-publish-tools`, `mizan-tools-shared`, `mizan-small-tools`,
`mizan-runner-core`)
holding the Rust conversions of the former Python tools in
`tools/` (differential-tested against those originals; CI and
docs now run the Rust binaries). They are not all small: the current tree has
238 Rust files in `crates/` and 408,686 lines (2026-12-30, `docs/FACTS.json`), and several modules are large split
candidates tracked by the organization gate.
Dependencies point one way only: vocabulary at the bottom,
measurement design at the top, CLI as the composition root. The
runtime is std only — normal dependencies are only between
workspace crates. Proptest is the sole *direct* external dependency, a
dev-dependency of engine-verify used only by its property tests
(`tests/proptest_scoring.rs`); it is never linked into the engine.
Its authors offer it under either MIT or Apache-2.0. That choice
applies to proptest only; Mizan itself is Apache-2.0 only.

## Dependency graph

```mermaid
graph BT
    core["engine-core<br/>blocks · program · pyrng · pyset · helpers"]
    rules["engine-rules<br/>rules"]
    verify["engine-verify<br/>verify · scoring"]
    uniq["engine-uniqueness<br/>propagate · uniqueness"]
    text["engine-text<br/>textgen · semantic · custom · compositional<br/>axes · prompt_ast · description · dsl"]
    gen["engine-generation<br/>drawing"]
    audit["engine-audit<br/>audit"]
    comp["engine-complexity<br/>complexity · held_out · inference · levels · planning<br/>adaptive · diagnostic · error_patterns · diversity<br/>syndrome/dual/unified witness · manual · thinking_trace"]
    ext["engine-extensions<br/>extension contract · registry · general kernel<br/>noise · mixed · glyph · distort · crosslingual<br/>relational · nested-attack · mosaic"]
    cli["engine-cli<br/>symbol-engine binary · engine facade · battery<br/>leaderboard · analysis · ui · examples"]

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
  deterministic forced propagation (`propagate`; no size bound
  in the certificate logic, but certification may stall, such
  tasks are refused, and practical size is resource-bounded) and the exhaustive counter/discriminator loop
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
  or verdicts. Extensions (eight registered):
  `noise-channel`, `mixed-language`, `glyph-drawing`,
  `noise-distort-letter`, `crosslingual-invariance`,
  `relational-rules`, `nested-attack`, `mosaic`.
- **engine-cli** is the composition root: the `symbol-engine`
  binary, the equivalence-dump examples, and the `engine`
  library facade that re-exports 40 of the 49 public modules of
  the other crates under their old single-crate paths; it owns
  battery/leaderboard/analysis/UI composition logic, not new
  measurement logic (`engine::drawing`,
  `engine::levels`, `engine::json_str`, …), so existing callers
  did not change when the workspace split. It contains no engine
  logic.

Each crate also has its own `README.md` and `src/lib.rs` header
stating its responsibility, why it depends on each dependency,
and what it must not do.

## Module map

Line counts recounted 2026-12-20 (`wc -l` per file; the
2026-12-18 restructure counts are superseded). The generated
maps in `docs/` still date from 2026-12-18 and do not include
the newer modules — regenerate them before citing as current.
"Depends on" lists workspace crates referenced from the file
(`audit.rs` references generation only from its tests;
`pyset.rs` mentions it only in a doc comment).

| File | Lines | Responsibility | Depends on |
|---|---:|---|---|
| `crates/engine-core/src/blocks.rs` | 677 | `Block`, `Drawing` — one cell = colour + symbol | — |
| `crates/engine-core/src/program.rs` | 754 | `Rule`, `Task` — the shared task model | — |
| `crates/engine-core/src/pyrng.rs` | 606 | bit-exact CPython `random.Random` (MT19937) | — |
| `crates/engine-core/src/pyset.rs` | 494 | CPython set-table order; `Cell`/`CellSet` | — |
| `crates/engine-core/src/helpers.rs` | 538 | Python/JSON string helpers plus the canonical float renderers and streaming `sha256_hex` (single definitions, deduplicated 2026-12-24; new helpers have no Lean mirror yet, segment partial-model) | — |
| `crates/engine-rules/src/rules.rs` | 2893 | the one rule system: checkers, canonical text, feasibility | core |
| `crates/engine-verify/src/verify.rs` | 1792 | scoring: binary verdict, content/form scores, answer parsing | core, rules |
| `crates/engine-verify/src/scoring.rs` | 1950 | adjustable relative scoring profiles over the fixed verdict | core, rules |
| `crates/engine-uniqueness/src/propagate.rs` | 1471 | forced propagation; `prove_unique` | core, rules |
| `crates/engine-uniqueness/src/independent.rs` | 1467 | independent semantics + full-domain brute force + seeded adversarial fuzz + proof-level labels | core, rules |
| `crates/engine-uniqueness/src/uniqueness.rs` | 3553 | exhaustive counting + discriminator loop; expanded any-symbol domain for unconstrained mode | core, rules, verify |
| `crates/engine-text/src/textgen.rs` | 1276 | describe / prompt / prompt_symbol / read_prompt / parse | core, verify |
| `crates/engine-text/src/semantic.rs` | 3155 | semantic drawing: arithmetic, glyphs (incl. Arabic), words; seed-dependent composition-block placement (seed 0 centred; exact duplication ~58x rarer in expectation, not impossible; semantic ruler changed vs pre-placement) | core, verify, uniqueness |
| `crates/engine-text/src/custom.rs` | 4578 | any external question with a known answer → drawing task | core, verify, uniqueness |
| `crates/engine-text/src/compositional.rs` | 3284 | several parts in one grid with spatial relations | core, verify, uniqueness |
| `crates/engine-text/src/axes.rs` | 4423 | orthogonal parameter axes: script, alphabet, scale, layout, relations | core, verify, uniqueness |
| `crates/engine-text/src/prompt_ast.rs` | 1191 | prompt AST inverse parser, correspondence + semantic-gap labels, mutation attack | core, uniqueness |
| `crates/engine-generation/src/drawing.rs` | 4333 | task generators: propagation path + legacy exhaustive path | core, rules, verify, uniqueness, text |
| `crates/engine-audit/src/audit.rs` | 1311 | nine shortcut baselines, gain | core, rules, verify, text (+ generation in tests) |
| `crates/engine-audit/src/stereotypy.rs` | 1452 | distribution/stereotypy metrics, log10 state space, thinking-cost proxies | core, rules, text |
| `crates/engine-complexity/src/complexity.rs` | 6165 | creative-complexity mechanisms, measured parameters | core, verify, uniqueness, text, generation, audit |
| `crates/engine-complexity/src/held_out.rs` | 1150 | held-out measurement; specification gap as a number | core, verify, generation, audit |
| `crates/engine-complexity/src/inference.rs` | 982 | reverse-inference tasks (infer the rule / resemblance) | core, rules, verify, text |
| `crates/engine-complexity/src/levels.rs` | 382 | difficulty ladder (calls `generate_task`) + per-model level | core, verify, generation |
| `crates/engine-complexity/src/planning.rs` | 1499 | non-spatial planning: text maze, blocksworld-lite | core |
| `crates/engine-complexity/src/adversarial.rs` | 793 | randomised adversarial suite beside formal proof (criteria + proof levels) | core, uniqueness, text, generation, audit |
| `crates/engine-complexity/src/diversity.rs` | 2283 | generator diversity metrics: entropy/coverage/concentration, duplicates/rejection, structural similarity, held-out combinations, stratified diverse batches (evidence in `crates/engine-complexity/DIVERSITY.md`; **not** a general diversity claim — K4(i)/K4(iii-a) kills, K4(ii) survived-that-test only, see K1–K7 status below) | core, generation, verify |
| `crates/engine-extensions/src/extension.rs` | 2162 | extension contract (`TaskExtension`), registry validation, strict-distinct extension batteries (**prompt+ideal pair only** — not the core battery's separate prompt/symbol-prompt/ideal/seed contract) | core |
| `crates/engine-extensions/src/noise.rs` | 1014 | noisy-channel tasks: obfuscated question, answer re-encoded in the same pattern | core |
| `crates/engine-extensions/src/dataset.rs` | 848 | built-in question dataset (1638 enumerated distinct entries) + user data files | text (JSON parser) |
| `crates/engine-extensions/src/mixed.rs` | 903 | mixed-language tasks: per-word Arabic/English/German, separator-glyph patterns | core |
| `crates/engine-extensions/src/glyph.rs` | 641 | glyph-drawing tasks: letter with symbols only or in a distracting composition | core, text (glyph tables) |
| `crates/engine-extensions/src/distort.rs` | 1599 | noise-distort-letter tasks: one intruder letter per word, donor/positions unstated | core |
| `crates/engine-cli/src/lib.rs` | 118 | `engine` facade: re-exports 40 of the 49 public modules of the other crates (syndrome/pcas/dual/unified witness, diversity, shortcut gate, general kernel and READ description/dsl stay owning-crate only) | all |
| `crates/engine-cli/src/battery.rs` | 3588 | strict-distinct task batteries: presets, profiles, seed encoding; strict mode checks prompt, non-empty symbol prompt, ideal and actual seed separately within one battery (exact equality only), output states `distinctness_guarantee` | via facade |
| `crates/engine-cli/src/leaderboard.rs` | 1005 | leaderboard by capability track from result JSONL; overall only alongside tracks | text (JSON parser), core |
| `crates/engine-cli/src/main.rs` | 2392 | `symbol-engine` CLI (gen/semantic/custom/compositional/score/battery/extension/leaderboard/analyze/adaptive/diagnose/escalate/attack/compare/manual/trace/space/attack-rounds/ui) | via facade |
| `crates/engine-verify/src/kani_proofs.rs` | 862 | bounded Kani model-checking harnesses (cfg(kani) only) | core, rules |
| `crates/engine-text/src/description.rs` | 1167 | taught relative READ description format | core, verify |
| `crates/engine-text/src/dsl.rs` | 1171 | READ description language v2 (region/boolean/transform DSL) | core, verify |
| `crates/engine-complexity/src/adaptive.rs` | 581 | adaptive difficulty ladders, ceiling finding | core, verify, generation |
| `crates/engine-complexity/src/diagnostic.rs` | 522 | weakness diagnostic (separate from headline) | core, verify, generation |
| `crates/engine-complexity/src/error_patterns.rs` | 2763 | error-pattern attack, escalation, two-model comparison (Bray-Curtis similarity) | core, verify, generation |
| `crates/engine-complexity/src/manual_tests.rs` | 1285 | manual user tests, always headline:false | core, verify |
| `crates/engine-complexity/src/thinking_trace.rs` | 2402 | thinking traces + possibility-space checking | core, verify |
| `crates/engine-complexity/src/syndrome_witness.rs` | 1891 | syndrome-coded witness (fingerprint/index after K1 demotion); `Puzzle` scorer-private (`a`/`b`/`checks` private, redacted in `Debug`), only `PresentedPuzzle` (`n`/`q`/`r`) presentable — interface split, not a cryptographic boundary | core, verify, uniqueness |
| `crates/engine-complexity/src/dual_witness.rs` | 1318 | dual cycle-regret witness | core, verify, uniqueness |
| `crates/engine-complexity/src/unified_witness.rs` | 474 | merged syndrome + cycle-regret deviation witness | core, verify, uniqueness |
| `crates/engine-complexity/src/pcas_lc.rs` | 1918 | locked-hypothesis confirmation mechanism (disjoint confirmation seeds; versioned `LockContext` bound lock rejects post-lock context substitution, legacy path legacy/unbound, no in-repo caller migrated); unvalidated as weakness confirmation — K6a untested, K6b split verdict, K6d killed literal (pre-lock grinding not prevented), only K6c survived | core, verify |
| `crates/engine-complexity/src/shortcut_gate.rs` | 3212 | anti-shortcut admission gate, variant-drop audit | core, rules, verify, uniqueness, text, generation, audit |
| `crates/engine-extensions/src/general.rs` | 1324 | general witness-first kernel for future modalities | core |
| `crates/engine-extensions/src/crosslingual.rs` | 839 | cross-lingual invariance pairs (ar/en/de, shared pair_id) | core, text |
| `crates/engine-extensions/src/relational.rs` | 3778 | dynamic relational rules + colour law; content/form scored separately | core, text |
| `crates/engine-extensions/src/nested.rs` | 908 | nested request-in-request-in-plan attack tasks | core, text |
| `crates/engine-extensions/src/mosaic.rs` | 4395 | mosaic constructive core: eight mechanism families | core, text |
| `crates/engine-cli/src/analysis.rs` | 1728 | offline replay/measurement analysis of result JSONL | via facade |
| `crates/engine-cli/src/ui.rs` | 3538 | easy local web UI (127.0.0.1:7878 default) | via facade |
| `crates/engine-cli/examples/adversarial_dump.rs` | 191 | equivalence/adversarial dump example | via facade |
| `crates/engine-cli/examples/legacy_dump.rs` | 679 | equivalence dump for the legacy generator | via facade |
| `crates/engine-cli/examples/axes_dump.rs` | 668 | equivalence dump for axes/complexity/held-out/inference/levels/planning | via facade |

**K1–K7 status (syndrome-witness list, updated 2026-12-20).**
21 clauses: 6 killed outright (K1a, K2a, K4(i), K4(iii-a),
K6d literal, K7a), 5 survived-that-clause (K1c, K4(ii),
K4(iii-b), K5a, K6c), 9 untested, and 1 split verdict (K6b);
no K criterion is fully adjudicated as a whole (K4 is fully adjudicated at clause level). Architecturally: syndrome
decoding is sparse-error recovery inside radius plus
fingerprint/index, and syndrome similarity is
fingerprint/index only (K1a/K7a); pin+syndrome checks stay
scorer-private or rank-limited (K2a exact recovery 135/135;
`PresentedPuzzle` removes `a`/`b`/`checks` from the
presentable surface, interface split not a cryptographic
boundary; K2b/K2c untested); no distance=difficulty claim
(K3 untested); no general diversity/non-stereotypy claim
(K4 — K4(iii-a) kill stands, exact semantic duplication
~58x rarer in expectation after placement, not impossible);
puncture q-count only with checks neutralised (K5a; K5b/K5c
untested); locked confirmation is discovery heuristic plus
certificate hygiene (K6c only; K6a untested, K6b split; K6d killed
literal — bound `LockContext` rejects post-lock context
substitution 12/12, pre-lock grinding not prevented, no
in-repo caller migrated). Headline measurement of general
capabilities (قدرات عامة) is unchanged; hH remains
unproven. Detail: `research/k1-k7-status-matrix-20261220.md`
and `research/k-status-matrix-post-fixes-20261220.md`.

The ported families mirror their deleted Python counterparts;
Rust-only families have no Python counterpart, and seed-for-seed
identity holds only within a stated engine version (for example
`engine/blocks.py` → `blocks.rs`, `engine/shortcut_audit.py` →
`audit.rs`, `random.Random` → `pyrng.rs`). The same seed gives
the same task and byte-identical prompt/description as the
historical reference; that is why CPython behaviour (RNG stream,
set iteration order) is reproduced exactly where already-issued
tasks depend on it.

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
  never appear in the prompt shown to the tested model and are
never required by scoring; they do appear in the operator-side
task record/description, which must not be forwarded to the model.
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

No production family is mounted on the kernel yet: the trait and
admission checker exist, all `DomainAdapter` implementations are
test-only, and text/grid families still run on their own paths.
Image, 3D and Blender adapters would mount through `DomainAdapter`, owning their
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
  applies strict-distinct rejection over **prompt+ideal pairs
  only**: duplicate pairs advance the seed deterministically
  and are counted; finite-space exhaustion is a loud error,
  never an emitted duplicate pair. This is weaker than the
  core battery's contract (prompt, non-empty symbol prompt,
  ideal and actual seed each separately distinct within one
  battery): an extension battery can still emit the same
  prompt with two ideals, or the same ideal under two
  prompts, and its output carries no `distinctness_guarantee`
  field. Do not cite extension batteries under the core
  distinctness guarantee.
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
  Registered extensions (eight, as `extension list` reports):
  `noise-channel`, `mixed-language`, `glyph-drawing`,
  `noise-distort-letter`, `crosslingual-invariance`,
  `relational-rules`, `nested-attack`, `mosaic`.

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
description economy, relational rules, and cross-lingual
invariance where present — with the overall row only alongside them,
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

- **Segment certificate map** — every Rust file has one adjacent
  card under `crates/<crate>/proof/` mirroring its path, generated
  from `proof-map/proof-map.json` and gated by
  `cargo run --locked -p mizan-gates-a --bin check_proof_map`. The card names the canonical
  Lean file(s) in `./lean/`, the correspondence level
  (direct-model / partial-model / empirical-only / interface-only),
  the covered capability, and the explicit gap. No segment is
  executable-proven; see `proof-map/README.md`.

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

## Equivalence story (historical)

The ruler must not change, so the Rust engine was checked
field-by-field against the Python reference (`./engine/`, since
deleted) by four equivalence harnesses. That evidence is
historical; the current gate is direct Rust testing:

```sh
cargo build --all-targets
cargo test --workspace --all-targets
```

Each harness exited nonzero on any mismatch (only embedded
wall-clock seconds in `uniqueness_detail` were normalised; node
counts had to match exactly). The levels ladder was covered by
the `levels-ladder-42-3` case in the deleted `equivalence_axes.py`.
The workspace restructure itself was verified by
re-running all four harnesses plus `cargo fmt --check`,
`cargo clippy --all-targets -- -D warnings` and `cargo test`
(74 tests then, same count as the single crate; the suite has
since grown — a full `cargo test --workspace` run passed
555 tests, 0 failed, on 2026-12-20 **before** that day's
post-fix changes; historical count, not a current workspace
total, not re-run in the docs refresh).

## Code map and the tools that generate it

The current map-maker is the **Code Atlas**
([`docs/CODE_ATLAS.md`](docs/CODE_ATLAS.md); the Rust
`code_atlas` binary,
`cargo run --locked -p mizan-atlas-tools --bin code_atlas -- --root .`):
because the codebase is large and complex
for humans and models alike, the project ships the engine's own
generalized algorithm pointed at its code — typed relation
dimensions (structure / declared / semantic / proof / duplication /
impact), deviation from the declared architecture, per-dimension
impact probes, numeric line/token identity, and compression
candidates gated by tests and Lean spec preservation. Semantic
edges are compiler-accurate when a rust-analyzer SCIP index is
supplied and labelled approximate otherwise; 2D/3D views in
`docs/code-atlas/` are projections of the multidimensional graph,
not the graph itself. The older generated maps below are kept as
history and are stale where noted.

`docs/code-map-3d.html` (generated 2026-12-18; stale — it
predates the relational/mosaic/nested/crosslingual,
syndrome/manual/thinking-trace and UI/analysis modules) is a
self-contained interactive 3D map
(no CDN, no external assets): nodes are the workspace crates and
their modules sized by line count, edges are crate dependencies
from `cargo metadata` and cross-crate module dependencies parsed
from `use` statements. Drag to rotate, wheel to zoom, click a
node to focus its neighbours. Regenerate everything with:

```sh
MIZAN_GEN_CODE_MAP_ROOT=. cargo run --locked -p mizan-atlas-tools --bin gen_code_map
```

which also rewrites `docs/cargo-tree.txt`, `docs/depgraph.dot`
(Graphviz; render with `dot -Tsvg depgraph.dot -o depgraph.svg`),
`docs/module-tree.txt` and `docs/tokei.txt`. Every generated
file is stamped with the tool and version that produced it; a
missing tool is reported as missing, never faked.

Tools evaluated/used, with licenses (versions as evaluated
2026-12-18; not re-verified since). In this table,
“MIT OR Apache-2.0” means the external tool's authors offer either
license for that tool. It does not make Mizan dual-licensed:
Mizan itself is Apache-2.0 only, and GPL code is not merged.

| Tool | Version | License | Used for |
|---|---|---|---|
| `cargo metadata` / `cargo tree` | cargo 1.100.1 | MIT OR Apache-2.0 | crate graph (source of truth), `cargo-tree.txt`, DOT graph |
| tokei | 15.0.0 | MIT OR Apache-2.0 | line counts (`docs/tokei.txt`) |
| cargo-modules | 0.28.0 | MPL-2.0 | module tree (`docs/module-tree.txt`); external tool only, no code merged |
| cargo-depgraph | 1.6.0 | GPL-3.0-or-later | **rejected** — GPL; the DOT graph is generated from `cargo metadata` instead |
| three.js / 3d-force-graph | — | MIT | evaluated for the 3D view; not vendored — a large minified blob was judged worse than the small purpose-written canvas viewer in the generated HTML, fed by the same real metadata |
| proptest | resolved to 1.12.0 in the published `Cargo.lock` (`Cargo.toml` requires `proptest = "1"`; CI and the publish gate use `--locked`) | MIT OR Apache-2.0 | property-based tests of the scoring core; **dev-dependency of engine-verify only** (default-features off), never linked into the engine; 16 external test-only packages in the published lockfile, each to be license-checked before redistribution |
| cargo-arc | 0.6.2 | MIT OR Apache-2.0 (verified in that external crate's published source (`Cargo.toml` and its license files, not files in this repository)) | collapsible arc diagram of crates/modules and their `use` dependencies: `docs/arc-diagram.svg`; also offers `cargo arc check` architecture rules (`arc-rules.toml`) — evaluated, no rules file adopted yet |
| cargo-atlas | 0.19.1 | MIT OR Apache-2.0 (verified in that external crate's published source (`Cargo.toml` and its license files, not files in this repository); bundled Pele 1.8.0 renderer MIT, per its `NOTICE`) | file-level call-dependency diagram of all ten packages including `engine-extensions`: `docs/atlas-dependencies.svg` (SVG needs Node.js ≥ 20); generated 2026-12-18 from the then-current workspace (atlas reported: drew all 10 packages); stale for modules added since |

The two SVG diagrams are generated from the real workspace
(not by the `gen_code_map` binary) with, from the repository root:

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
every other crate. The line total in that dated measurement is not
the current 106,124-line tree. A core edit still rebuilds the world —
that is the dependency graph being honest.
