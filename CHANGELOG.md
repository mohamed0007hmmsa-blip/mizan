# Changelog

All notable changes to Mizan are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

First public release of Mizan (ميزان), a fixed-ruler engine for measuring
language models' general capabilities textually through symbol-drawing tasks.
The ruler does not change between runs: tasks are generated fresh from seeds,
and every task admitted to headline measurement carries a proven-unique
solution, generated together with its ideal reference answer.
Release notes: [`docs/RELEASE-v0.1.0.md`](docs/RELEASE-v0.1.0.md).
Homepage: <https://github.com/mohamed0007hmmsa-blip/mizan>.

### Added

- **Rust↔Lean correspondence audit (2026-12-20):** `RustCorrespondence.lean` updated to current
  Rust scoring (172 theorems; `Violations::validate` rejection,
  form-map exactness, checked scoring, i64 saturation,
  degenerate-task verdict; corpus 52 files / 2,637 theorems /
  55,824 lines, `Master.lean` imports all 51 other modules).
  Python reference mirrors prompt/scorer fairness fixes so all
  four equivalence batteries pass exactly, including legacy
  58 specs / 52 tasks / 17 fields at 52/52 and axes 102/102.
  UI word-format verdict now requires comma form and exact
  line count; extension admission leak-checks named private
  metadata with `plain_question` scoped to encoded/distorted
  families. Proptest corrected to 36,864 configured cases/run;
  Kani counts marked historical (harnesses edited, not re-run).
  Full evidence and limits:
  `research/rust-lean-correspondence-audit-20261220.md`.
- **Local iteration notes (2026-12-20, unreleased, not
  uploaded):** relational scoring separates content from form
  (a malformed board keeps partial content; form defects are
  charged to form only, verdict unchanged); observable
  error-pattern similarity uses magnitude-aware Bray-Curtis
  (direction-only cosine demoted to a zero-weight labelled
  diagnostic); the K1/K7 empirical kill check on existing
  dynamic-attack replies fired the K1 signal (13–18 of 19
  pooled content-wrong replies beyond the syndrome decoding
  radius at r=9..3; 0 miscorrections), so syndrome decoding
  is demoted to sparse-error recovery plus fingerprint/index,
  not diagnosis of dense systematic errors, and syndrome
  similarity to fingerprint/index only
  (`research/k1-k7-dynamic-attack-20261220.md`). Full
  syndrome-witness K1–K7 status consolidated the same day
  and updated post-fixes
  (`research/k1-k7-status-matrix-20261220.md`,
  `research/k-status-matrix-post-fixes-20261220.md`): 21
  clauses, 6 killed (K1a, K2a, K4(i), K4(iii-a), K6d
  literal, K7a), 4 survived-that-clause (K1c, K4(iii-b),
  K5a, K6c), 11 untested, no K fully adjudicated — so locked
  confirmation stays unvalidated (K6a/K6b untested; K6d
  killed literal, pre-lock grinding not prevented), checks
  stay scorer-private/rank-limited (K2a), no
  distance=difficulty claim (K3 untested), no general
  diversity claim (K4), and the puncture q-count holds only
  with checks neutralised (K5a). (Pre-post-fix wording said
  5 killed / 4 survived / 12 untested.) Post-fix local
  changes the same day, each partial with its kill/limit
  standing: seed-dependent semantic placement (exact
  duplicates 0/28680 on both re-measured 240-task samples,
  ~58x rarer in expectation, not impossible; semantic ruler
  changed, before/after scores not comparable seed-for-seed);
  core-battery `strict_distinct` now checks prompt,
  non-empty symbol prompt, ideal and actual seed separately
  within one battery (exact equality only; extension
  batteries still pair-only), with `distinctness_guarantee`
  stated in the output; syndrome `PresentedPuzzle`
  presentation split (`Puzzle` scorer-private, `a`/`b`/
  `checks` private and redacted; interface split, not a
  cryptographic boundary); versioned `LockContext` bound
  lock (12/12 post-lock context substitutions rejected;
  pre-lock grinding not prevented, no in-repo caller
  migrated, legacy path legacy/unbound). These
  qualifications were uploaded 2026-12-20. Documentation claims re-audited
  against local code 2026-12-20
  (`research/docs-claims-audit-20261220.md`,
  `research/docs-post-fixes-refresh-20261220.md`); a full
  `cargo test --workspace` run passed 555 tests, 0 failed
  **before** these post-fix changes — that count is
  historical, not a current workspace total, and was not
  re-run in the docs refresh.
- **Unified deviation witness** (2026-12-19): syndrome-coded
  witness generation with locked confirmation, dual-certificate
  cycle-regret, and their merge — free zeroth syndrome moment,
  one-check-fewer exact decoding (`2t <= r+1`), mutual puncture
  protection, deviation profiles for relative scoring, model
  comparison, consistency and targeted generation.
  (Qualification, 2026-12-20 post-fixes:
  locked confirmation is not validated weakness
  confirmation — K6a/K6b untested, K6d killed literal
  (context-bound lock is a partial fix; pre-lock grinding
  not prevented, no in-repo caller migrated), only K6c
  certificate fuzzing survived; syndrome `Puzzle` is
  scorer-private with only `PresentedPuzzle` presentable
  (interface split, not a cryptographic boundary); syndrome
  similarity is fingerprint/index only, K7a killed, K7b
  untested.) Lean:
  `SyndromeWitness` 80 + `DualCycleWitness` 51 +
  `UnifiedDeviationWitness` 18 theorems; corpus 52 files,
  2,637 theorems, 55,701 lines by `lean/count.sh`. Classical
  mathematics; novelty at most protocol composition.
- **Manual user tests + thinking traces + possibility space**
  (2026-12-19): separate-criteria manual tests (never headline,
  uniqueness unproven), premise-graph trace tracking with
  first-error/effort/pattern mining, exact no-ideal checking,
  brute-force and witness-first generation over declared spaces.

### Fixed

- **Prompt-to-rules correspondence gate** (2026-12-19): printed
  prompts previously could contradict the internal rules (solid
  rectangle with holes, literal tiling repetition, pyramid
  exterior cells, unstated percent rounding, adjacency/diagonal
  scope). Prompts now state the computed semantics exactly and
  issuance refuses any prompt that does not parse back to the
  same rules and re-render byte-identically. Same 30 battery
  seeds regenerate identical rules/ideals (30/30); 23 prompts
  change wording only.
- **Symbol-permutation battery bug**: permuted prompts were
  byte-identical while replies were unpermuted; fixed with a
  loud identical-prompt rejection and corrected re-scores
  recorded in `README.md`.
- **Rust 1.87 build**: explicit dereferences where newer type
  inference differed; `cargo +1.87 check --workspace` passes
  (dev-dependency proptest 1.12.0 itself requires 1.88 for
  `--all-targets`).
- **Lean CI**: `lean/build.sh` invokes `count.sh` through `sh`,
  so a lost executable bit cannot fail the Lean job.

- **Adversarial audit fixes**: cross-lingual rendering cycles
  the declared language over every word (no silent English
  tail); sequence questions state arithmetic constant
  difference; parity states the English answer words; glyph
  prompts teach the canonical bitmap instead of hiding the
  font table, and reject letters outside the declared
  alphabet; UI scoring rejects extra cells instead of
  granting exact verdicts.
- **Provenance schema v2 + three-way development loop**:
  battery and extension task JSON now carry `schema_version`,
  certificate method/kind, checker id, answer domain and
  acceptance equivalence (including the distortion equivalence
  class); `leaderboard --require-provenance` refuses legacy or
  non-unique rows for official boards while historical replay
  stays readable. `docs/development-loop.md` fixes the
  Mohamed–Muse team–Copilot loop during development: proposal
  packets, adversarial review, evidence levels, independent
  verification, upload read-back, CI on the exact commit,
  re-review, comparable measurement.
- **General witness-first kernel** (`engine-extensions::general`,
  design in `docs/general-engine-architecture.md`, proof in
  `lean/GeneralWitnessKernel.lean`): modality-agnostic admission
  for future image / 3D / Blender / interactive adapters — latent
  recipe from seed, witness constructed with the question,
  compact certificate verified cheaply without answer-space
  search, declared answer domain/equivalence, exact verdict.
  Refuted in Lean: witness alone, fingerprint, many-to-one
  rendering, similarity threshold, or cheap generation alone
  proving uniqueness/sound judging. Corpus: 46 files, 2,405
  theorems by `lean/count.sh`.
- **All-unique admission hardening**: core tasks re-prove their
  certificate from rules+ideal at battery/CLI/score entry points
  (flag/method labels are claims, not evidence); noise, mixed,
  glyph, cross-lingual and nested extensions gained specialized
  certificate checkers; UI scoring re-certifies through the
  registry; leaderboard refuses explicitly non-unique or
  unrecognised-certificate rows.

- **Mosaic explosion proof** (`lean/MosaicExplosion.lean`, 109
  theorems, composed into `lean/Master.lean`): history-dependent
  interlocking options still give at least `A^k` distinct
  uniquely-solved tasks, with astronomical concrete bounds and
  resource impossibility only under explicit accounting
  premises; unconditional hardness / intelligence claims
  refuted in the same file. Corpus: 42 files, 2,208 theorems.
- **Generator diversity** (`engine-complexity::diversity`,
  evidence in `crates/engine-complexity/DIVERSITY.md`):
  entropy/coverage/concentration, duplicate/rejection
  accounting, structural similarity, held-out combinations,
  stratified diverse batches — privileges (proven uniqueness,
  position fraction, filled floor) are never traded for
  diversity. (Qualification, 2026-12-20 post-fixes,
  uploaded 2026-12-20: this is not a general
  diversity/non-stereotypy claim — K4(i) and K4(iii-a) kill
  signals fired and stand; after seed-dependent semantic
  placement exact duplication was 0/28680 on both
  re-measured samples, ~58x rarer in expectation, not
  impossible; K4(ii) untested; see
  `research/k1-k7-status-matrix-20261220.md` and
  `research/semantic-exact-duplication-20261220.md`.)
- **Randomised adversarial suite beside formal proof**
  (`engine-complexity::adversarial`, with
  `engine-uniqueness::independent`,
  `engine-text::prompt_ast`, `engine-audit::stereotypy`;
  evidence in `docs/CORRESPONDENCE-STEREOTYPY.md`): independent
  semantics + full-domain brute force, seeded edge-biased fuzz,
  prompt AST correspondence + mutation attack, one-cell mutant
  and novel-symbol domain-extension attacks, stereotypy
  diagnostics. Every criterion carries a proof-level label;
  fuzz passes never upgrade a claim.

### Fixed

- **Unconstrained uniqueness domain.** In unconstrained mode the
  prompt said "any symbol may be used" and the scorer accepted
  any symbol, but uniqueness was proven over the finite palette
  — a novel-symbol swap could satisfy every rule and score
  verdict 1 on a task claiming exactly one solution (found by
  the adversarial suite). Decision: keep the any-symbol prompt
  and scorer (the measurement axis is intentional) and expand
  the uniqueness proof instead. Generation now counts over
  palette + mentioned symbols + one fresh representative
  symbol, which decides the infinite domain; discriminators
  may not mention the representative. Applied identically in
  Rust and the Python reference, so seed-for-seed equivalence
  is preserved; constrained tasks are unchanged.

- **Weakness diagnostic mode.** Per-domain (track x axis) weakness
  profile with ease-to-confirm / harden-strength / midpoint targeting,
  explicitly separate from headline measurement
  (`symbol-engine diagnose`).
- **Dynamic difficulty / adaptive ceiling finding.** 21 monotone
  levels per track, binary-search staircase probe, uncertainty-aware
  stopping with explicit residual width and stop reason
  (`symbol-engine adaptive`, `lean/AdaptiveDifficulty.lean`).
  Adaptivity selects difficulty only; the verdict ruler is unchanged.

- **Licensed under the Apache License, Version 2.0** (see `LICENSE`).

- **Rust workspace of 10 crates** (`engine-core`, `engine-rules`,
  `engine-generation`, `engine-text`, `engine-uniqueness`, `engine-verify`,
  `engine-complexity`, `engine-audit`, `engine-extensions`, `engine-cli`),
  each with a single responsibility. (History, not rewritten: the workspace
  first shipped internally as 9 crates; `engine-extensions` — the extension
  contract, noise-channel, mixed-language, and glyph-drawing extensions —
  was added as the tenth crate before this release, so v0.1.0 contains 10.)
  Rust is the only runtime requirement; Python appears only
  in internal equivalence checks and measurement drivers.
- **Fixed ruler with proven-unique tasks.** Constructive generation: a task
  and its ideal solution are generated together, and uniqueness is proven by
  deterministic forced propagation that scales to any size. Only confirmed
  tasks (ideal proven correct and uniqueness proven) enter headline numbers;
  unproven tasks are reported as secondary diagnostics only.
- **Semantic, custom, and compositional tasks.**
  - Semantic drawing: knowledge and reasoning embedded inside the drawing
    (compute the answer, then plan its spatial rendering), separating
    knowing-but-misdrawing from drawing a wrong answer correctly.
  - Custom input: user-supplied questions of any type, entered in the
    engine's format together with their known correct answer, alongside
    seeded random questions the engine generates itself.
  - Compositional tasks: letters, words, and full texts interwoven with
    symbols in one grid, verified as a whole composition, across languages
    and symbol types, with adjacency/meeting conditions between elements.
- **Scoring profiles.** The headline binary verdict (1.0 if and only if the
  drawing is the unique solution and all rules are satisfied, else 0.0) is
  reported together with content score, form score, error rate, and a
  closeness ordering, so a near-perfect answer measures differently from a
  far one. Drawing correctness and general-rule application are scored and
  reported separately.
- **Battery profiles, stratified.** Predefined measurement batteries with
  stratified task selection across families, sizes, and difficulty, so runs
  are comparable and difficulty adapts to find each model's ceiling. Level
  is a first-class result.
- **Proofs and quality certificate.** Lean proofs (kept separate from the
  Rust engine) cover the measurement claims in their exact conditional
  scope, including explicit refutations of the unconditional forms. A
  quality certificate records what was verified — compilation, axiom
  checks, test suites, and Python–Rust equivalence — so every reported
  number can be re-checked against the actual files and test output.
- **Shortcut audit.** Shortcut baselines are measured per task and the
  score is reported with its audit, including shortcut-removed variants
  that expose memorization.
- **Local quality gates:** `cargo fmt --check`, `cargo clippy` with
  warnings as errors, `cargo test`, and `cargo doc` with warnings as
  errors. The CI workflow (`.github/workflows/ci.yml`, three
  jobs: Rust, Python–Rust equivalence, Lean) is live on
  GitHub. The separate release workflow
  (`.github/workflows/release.yml`) exists in this repository
  but is not on GitHub yet (workflow-file permission), so no
  prebuilt release archive or checksum is claimed as
  published for this release yet.

### Notes

- TASK ids and SEEDs are engine-private bookkeeping for regenerating a
  task; they are never shown to the tested model and are never required by
  scoring.
- Tested models get no internet, no tools, and no thinking limits; model
  score and harness score are measured separately.
- Claims are stated only within their proven scope. Held-out performance
  being general capability itself (rather than narrow skill or
  memorization) remains an explicitly named, unproven premise; evidence
  for it accumulates over time.
