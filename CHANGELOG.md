# Changelog

All notable changes to Mizan are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and versioning follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html)
once a release is tagged (the crate is not published to crates.io).

## [Unreleased] - prepared v0.1.3, not yet published

Prepared 2026-12-29 (workspace version bumped to 0.1.3): this
section is **not** a published release. `v0.1.2` remains the
latest published release until the upload, readback, CI, and
release gates complete. Prepared changes include the exact
`native_decide` allowlist gate (47 tactics / 4 files), Lean
INDEX recount (163 files, 6,041 theorems, 116,407 lines, 5,216
`#print axioms` lines), headline banner correction (pass 0/11,
fail 11/11, unknown 0/11, headline refused), pinned Rust
1.88.0 CI/release toolchains with `--locked` release builds and
a tag-equals-version check, and macOS release rows removed
(macOS deferred).

`v0.1.0` was published on 2026-12-18 from an older commit and has
no downloadable program archive or checksum attached. The entries
below include that first release and later work on current `main`;
entries dated after 2026-12-18 are not part of the v0.1.0 release
commit, and are not necessarily part of the v0.1.1 or v0.1.2
release commits either. Mizan is a fixed-ruler engine for measuring language
models' general capabilities textually.
The ruler does not change between runs: tasks are generated fresh from seeds,
and every task admitted to headline measurement carries a proven-unique
solution, generated together with its ideal reference answer.
Release notes: [`docs/RELEASE-v0.1.0.md`](docs/RELEASE-v0.1.0.md).
Homepage: <https://github.com/mohamed0007hmmsa-blip/mizan>.

### Releases since v0.1.0

- **`v0.1.2` (2026-12-26):** latest published release named in the
  README; tagged after the Atlas triple-binding document
  (`docs/atlas-triple-binding.md`: code, Lean proof, and
  deterministic explanation bound together) and a clippy fix.
  macOS is deferred to a later release.
- **`v0.1.1`:** first release carrying Linux and Windows
  builds with checksums (v0.1.0 had no downloadable archive);
  macOS deferred.

### Added

- **SHA-256 integrity seal (2026-12-20):** measured results now
  publish only with a seal (`tools/integrity_seal.py`) binding the
  battery/seeds, Lean ruler specification, raw records, and the
  published results section by exact-byte digests and
  domain-separated Merkle roots; the publish gate rejects any sealed
  digest that differs from the frozen tree. Tamper-evident only: the
  retrospective seal proves neither original honesty nor absence of
  the tasks from training data.

### Fixed

- **Stale dependency-claim incident (2026-12-20):** the README/docs
  audit corrected the root documents, but the refuted wording the refuted sole-external-crate wording for proptest survived in nine
  crate READMEs, `ARCHITECTURE.md`, Cargo comments, the proptest test
  header, and release/research notes, so GitHub still showed it after
  the upload was reported complete and matching. The upload itself
  was exact (506/506); the correction's scope was not. All occurrences
  now state the measured fact: proptest is the sole *direct* external
  dependency, `Cargo.toml` requires `proptest = "1"`, the local
  lockfile resolved 1.12.0 and is git-ignored, its authors offer it
  under either MIT or Apache-2.0, and Mizan itself is Apache-2.0
  only. `tools/publish_corrections.py` now rejects the refuted
  wordings anywhere in the publish manifest (regression-tested), so
  a finished correction cannot again leave the old claim behind.

### Added

- **Current-engine retest values (2026-12-20):** README now shows
  only the new matched 30-task retest, with no older corrected or
  as-recorded values in the table. Sol (OpenMinds relay, xhigh)
  scored strict 4/30, content-perfect 6/30, mean content error
  12.38% and mean form error 30.66%. DeepSeek's TokenRouter pilot
  returned HTTP 429, so it has 0 valid rows and no score; provider
  error is not zero, common scored tasks are 0, and observable
  error-pattern similarity is therefore no data until the same run
  resumes. Raw rows, battery, runner and analysis:
  `runs/current-retest-*-20261220.*`,
  `research/current-retest-20261220.md`.
- **Code Atlas (2026-12-20):** because the
  codebase is large and complex for humans and models, the project
  now ships its own map-maker (`tools/code_atlas.py`,
  `docs/CODE_ATLAS.md`, views in `docs/code-atlas/`): the engine's
  generalized algorithm applied to its own code — typed relation
  dimensions (structure/declared/semantic/proof/duplication/
  impact), deviation from the declared architecture, per-dimension
  impact probes, numeric line/token identity, and compression
  candidates gated by tests + Lean spec preservation. Semantic
  edges are compiler-accurate via rust-analyzer SCIP when supplied
  (measured locally after the scoped-symbol accuracy fixes:
  37,258 nodes, 75,314 edges, 67,210 compiler edges, 0 layering
  violations / cycles / uncertified files; cfg(kani) file named
  as not indexed; direct impact of `scoring.rs` precision/recall
  1.000 on the measured case, versus 0.074 precision before the
  fix) and labelled approximate otherwise. Atlas laws and
  projection/encoding refutations are proven beside the tool in
  `tools/code-atlas/CodeAtlasProofs.lean` (58 theorems, each with
  `#print axioms`; not counted in the lean/ measurement corpus).
  "Beyond 3D" is documented honestly as a multilayer relation
  graph, not a new invention; the narrow claim is the composition.
  The atlas is generalized by a simple `code-atlas.toml` config to
  any Rust + Lean 4 project and was measured inertly (text-only,
  no external code built or run) on external verification and
  critical-cryptography repositories; reports in
  `research/code-atlas-generalization-20261220/` and
  `research/code-atlas-zk-20261220/`, with accuracy limits stated
  there and in `docs/CODE_ATLAS.md`.
- **Automatic proven-improvement upload (2026-12-20):**
  `tools/publish_corrections.py` + `docs/AUTO_UPLOAD.md` — a
  finished improvement is uploaded only with an evidence packet
  whose basis is proven/tested/measured/refuted claims, labelled
  assumptions, a frozen full gate (Rust, tests, equivalence,
  proof-map, organization, Code Atlas, Lean count and full Lean
  build), secret/license checks, file-by-file remote comparison
  and readback, and CI success on the exact pushed commit.
  Assumptions are never uploaded as results.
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
- **Iteration notes (2026-12-20, after v0.1.0):** relational scoring separates content from form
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
  clauses, 6 killed outright (K1a, K2a, K4(i), K4(iii-a), K6d
  literal, K7a), 5 survived-that-clause (K1c, K4(ii), K4(iii-b),
  K5a, K6c), 9 untested, 1 split verdict (K6b), no K fully
  adjudicated — so locked confirmation stays unvalidated
  (K6a untested, K6b split; K6d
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
  migrated, legacy path legacy/unbound). Documentation claims re-audited
  against local code 2026-12-20
  (`research/docs-claims-audit-20261220.md`,
  `research/docs-post-fixes-refresh-20261220.md`); a full
  `cargo test --workspace` run passed 555 tests, 0 failed
  **before** these post-fix changes — that count is historical,
  not a current workspace total. A later gate on the uploaded
  2026-12-20 snapshot passed 651 tests with 0 failed and 1 ignored
  heavy measurement test; that ignored test was then run explicitly
  and passed.
- **Unified deviation witness** (2026-12-19): syndrome-coded
  witness generation with locked confirmation, dual-certificate
  cycle-regret, and their merge — free zeroth syndrome moment,
  one-check-fewer exact decoding (`2t <= r+1`), mutual puncture
  protection, deviation profiles for relative scoring, model
  comparison, consistency and targeted generation.
  (Qualification, 2026-12-20 post-fixes:
  locked confirmation is not validated weakness
  confirmation — K6a untested, K6b split, K6d killed literal
  (context-bound lock is a partial fix; pre-lock grinding
  not prevented, no in-repo caller migrated), only K6c
  certificate fuzzing survived; syndrome `Puzzle` is
  scorer-private with only `PresentedPuzzle` presentable
  (interface split, not a cryptographic boundary); syndrome
  similarity is fingerprint/index only, K7a killed, K7b
  untested.) Lean:
  `SyndromeWitness` 80 + `DualCycleWitness` 51 +
  `UnifiedDeviationWitness` 18 theorems; corpus 52 files,
  2,637 theorems, 55,824 lines by `lean/count.sh` after later
  duplicate-proof compression. Classical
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
- **Provenance schema v2 + development loop**:
  battery and extension task JSON now carry `schema_version`,
  certificate method/kind, checker id, answer domain and
  acceptance equivalence (including the distortion equivalence
  class); `leaderboard --require-provenance` refuses legacy or
  non-unique rows for official boards while historical replay
  stays readable. `docs/development-loop.md` records the revised
  roles: Muse's team researches, builds, verifies, defends, and
  develops; Copilot is final reviewer and critic only.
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
  this is not a general
  diversity/non-stereotypy claim — K4(i) and K4(iii-a) kill
  signals fired and stand; after seed-dependent semantic
  placement exact duplication was 0/28680 on both
  re-measured samples, ~58x rarer in expectation, not
  impossible; K4(ii) survived-that-test only; see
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

### Fixed and added (earlier cycle)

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
  with separated responsibilities; they are not all small. (History, not rewritten: the workspace
  first shipped internally as 9 crates; `engine-extensions` — the extension
  contract, noise-channel, mixed-language, and glyph-drawing extensions —
  was added as the tenth crate before this release, so v0.1.0 contains 10.)
  Rust is the only runtime requirement; Python appears only
  in internal equivalence checks and measurement drivers.
- **Fixed ruler with proven-unique tasks.** Constructive generation: a task
  and its ideal solution are generated together, and uniqueness is proven by
  deterministic forced propagation with no size bound in the
certificate logic; certification may stall, such tasks are
refused, and practical size is resource-bounded. Only confirmed
  tasks (ideal proven correct and uniqueness proven) enter headline numbers;
  uncertified measurement tasks are refused or reseeded, and manual
  tests are separate non-headline tests.
- **Semantic, custom, and compositional tasks.**
  - Semantic drawing: knowledge and reasoning embedded inside the drawing
    (compute the answer, then plan its spatial rendering), separating
    knowing-but-misdrawing from drawing a wrong answer correctly.
  - Custom input: user-supplied questions expressible in the
    engine's format with a known correct answer and an injective
    encoding (uniqueness via private constraints, not public
    conditions alone), alongside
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
  GitHub. The separate release workflow is local only (the
  connector cannot write workflow files).
  No prebuilt release archive or checksum is published for
  v0.1.0 or current `main` yet.

### Notes

- TASK ids and SEEDs are engine-private bookkeeping for regenerating a
  task; they never appear in the prompt shown to the tested model
and are never required by scoring, though they appear in the
operator-side task record/description, which must not be
forwarded to the model.
- Tested models get no internet, no tools, and no thinking limits; model
  score and harness score are measured separately.
- Claims are stated only within their proven scope. Held-out performance
  being general capability itself (rather than narrow skill or
  memorization) remains an explicitly named, unproven premise; evidence
  for it accumulates over time.
