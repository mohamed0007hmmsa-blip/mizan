# Mizan (ميزان) — Roadmap

## The ambition

The future goal is for Mizan to become the best-known and most
important standard for measuring model general capabilities: a general,
intelligent measurement engine whose generalized algorithms read
finer and more complex error patterns, catch any model's
strengths and weaknesses (adversarially choosing what to put to
the model), compare models by deviation pattern, and extend to
future task kinds — language, 3D, Blender-style performance
tracing, and beyond — with no artificial limits, running even
other benchmarks' tests more intelligently. That ambition is a
direction, not a present claim: measuring general intelligence
is the hardest question and is earned only through external
evidence (independent reproduction, calibration, transfer).

The project needs GitHub stars to grow its fame: without an
audience there are no external users, no independent replication,
and no path from a strong engine to a standard. Stars are the
signal that carries the work to those people.

## Stars are encouragement, not the goal

Mizan exists to measure language-model general capabilities with a
fixed ruler: fresh tasks from seeds, a proven unique ideal
solution, deterministic verdicts, and honest limits. GitHub stars
are welcome because they tell us the work is useful and encourage
continued development — they are **not** the goal in themselves,
and no milestone below is a promise that any star count will be
reached. Adoption depends on clarity, usefulness, and trust, not
on code size or marketing.

The milestones below use community growth as a *signal* for when
larger investments become worthwhile: each threshold unlocks work
that needs users, data, or maintainers to be done honestly. Work
that correctness requires is never gated on stars — bug fixes,
proof repairs, and fairness fixes ship whenever they are found.

## Invariants every milestone must preserve

Whatever ships, these do not change:

- **Fixed ruler.** The verdict is deterministic right/wrong
  against one explicit proven solution. Relative scoring points
  stay adjustable; the verdict never is.
- **Proven uniqueness for every measurement task.** Every task,
  in every state, difficulty and probability, enters measurement
  only with a proven unique ideal acceptance class and a verified
  certificate. There is no non-unique branch; uncertified tasks
  are refused or their seed is replaced.
- **Fresh, distinct tasks.** Seeds generate new tasks; in the
  core battery, strict-distinct rejection (the default) makes
  prompt, non-empty symbol prompt, ideal and actual seed each
  pairwise distinct **within one emitted battery** (exact
  equality only; near-duplicates are not covered. Cross-battery
  repeats are covered only when the opt-in `seen_set_file`
  fingerprint file is used; extension batteries enforce
  prompt+ideal pairs only), with loud failure on exhaustion instead of
  silent collisions, and the output states its
  `distinctness_guarantee` in words. Distinctness is not
  diversity: as of the 2026-12-20
  updated K1–K7 status (syndrome-witness list; 21 clauses,
  6 killed outright, 5 survived-that-clause, 9 untested, 1 split
  verdict, none fully adjudicated as a whole (K4 is fully adjudicated at clause level)), no general diversity/non-stereotypy claim is
  made (K4(i) and K4(iii-a) kill signals fired and stand;
  seed-dependent semantic placement made exact duplication
  ~58x rarer in expectation, not impossible, and changed the
  semantic ruler; K4(ii) survived-that-test only).
- **Fair measurement.** No internet, no tools, no harness for the
  tested model; no thinking limits; model score and harness gain
  reported separately; routed/relay identity and hidden
  instructions labelled.
- **Format clarity.** The engine format is taught explicitly
  before measurement. Knowing it is not cheating — tasks and
  seeds are fresh and answers unknown — and following it is
  measured rule-following intelligence.
- **Honest limits.** Premise hH (held-out performance is general
  capability itself, not narrow skill or memorisation) stays
  explicit until evidence, not assertion, discharges it. Every
  claim is proven, refuted, or labelled partial with exact
  conditions. Diagnostic/protocol claims stay demoted per the
  2026-12-20 K1–K7 matrix
  (`research/k1-k7-status-matrix-20261220.md`): syndrome decoding/similarity is
  fingerprint/index only beyond sparse in-radius recovery
  (K1a/K7a killed, K7b untested), checks stay scorer-private
  or rank-limited (K2a killed; only `PresentedPuzzle`
  `n`/`q`/`r` is presentable, an interface split not a
  cryptographic boundary), no distance=difficulty claim
  (K3 untested — calibration only), puncture counts need
  checks neutralised (K5a; K5b/K5c untested), and locked
  confirmation is unvalidated (K6a untested, K6b split, K6d killed
  literal — context-bound lock rejects post-lock context
  substitution but pre-lock grinding is not prevented and no
  in-repo caller has migrated; K6c only).
- **Extension contract.** New complexity plugs in through the
  registry (generate from seed + ideal, score, uniqueness
  obligation) and is validated before it may enter a battery, so
  additions never break seed fairness or the unique-solution
  guarantee.
- **General witness-first kernel.** Future modalities (images,
  3D, Blender, audio, video, interactive, unnamed ideas) mount
  as domain adapters on one kernel: latent recipe sampled from a
  seed, witness constructed with the question, compact
  certificate verified cheaply without answer-space search.
  See `docs/general-engine-architecture.md`. A modality enters
  measurement only when its certificate passes the same gate;
  the trait and admission checker exist now, but no production
  adapter is mounted yet; each adapter still has to earn admission.

## Milestones

### Now — first public release (no threshold)

The starting point, independent of any audience. The
repository is public and CI is live; prebuilt release
archives are **not yet published**, so
installing today means building from a clone:

- Rust workspace, CLI, difficulty presets and custom profiles,
  strict-distinct stratified batteries.
- Tracks: spatial 2D, noise/multilingual decoding, symbolic
  glyph drawing, semantic/compositional, custom questions, READ
  description economy, relational rules, and cross-lingual
  invariance where present — reported per track, never one merged
  number alone.
- Lean proof corpus with mandatory refutations, quality
  certificate and verification matrix.
- First measured results on the then-current engine, with partial runs
  and provider limits labelled.

### First external user — someone installs it from the docs alone

Signal: a person outside the project builds Mizan, generates a
battery, and scores a model using only the README.

Ships in response to that signal:

- Fix every documentation gap that user hit; a quickstart that
  works verbatim from a clean checkout.
- Issue templates and a contribution guide exercised by a real
  first issue.
- Leaderboard data for tracks not yet on the published
  per-track board (noise/multilingual, READ economy; measured
  data exists in research notes) on at least the models
  already measured spatially.

Proof obligations: none new for docs; any behaviour change keeps
the equivalence batteries green and the quality certificate
updated with commands and counts.

### 100 stars — a small community is watching

Signal: enough users that results and requests arrive regularly.

Unlocked work:

- **More models measured** on identical stratified batteries,
  including completing partial runs, with per-track leaderboards
  and error-pattern analysis (where errors are, what is correct,
  systematic vs random).
- **READ / noise / multilingual leaderboard data** as first-class
  published results, not side experiments.
- **Difficulty calibration data**: measured pass-rate bands per
  preset and family, published with denominators, so presets mean
  something empirical.

Proof obligations: calibration claims stated as measurements
with sample sizes, never as intrinsic difficulty; any new family
or extension passes registry validation and ships its uniqueness
argument.

### 500 stars — sustained adoption

Signal: Mizan is used by people we do not know, for comparisons
we did not run.

Unlocked work:

- **IRT calibration**: fit difficulty/discrimination parameters
  from accumulated response data (items measure most near the
  ability midpoint), with the fitted model, data, and uncertainty
  published. Until then, no IRT parameters are claimed.
- **Plugin extensions gallery**: community extensions listed with
  their validation evidence — determinism, ideal passes,
  mutations fail, distinctness, uniqueness obligation — so a
  gallery entry is a checked claim, not a link.
- **Temporal transforms track**: drawings that evolve under a
  stated rule across steps, measured as its own track through
  the extension contract.

Proof obligations: extension preservation theorems extended to
each new track class; temporal tasks need proven unique ideals
per step and for the whole trajectory before headline use.

### 1000 stars — a reference tool

Signal: Mizan is cited or used as a reference measurement by
others.

Unlocked work:

- **3D / image / Blender tracks at scale**: the general
  witness-first architecture and kernel already exist; what
  community growth unlocks is the expensive adapter work at
  scale — canonical scene forms, deterministic rendering,
  sandboxed Blender execution, calibration data. Each adapter
  ships only when its certificate checker passes the admission
  gate; until then it is design, not a measured track.
- **Training-transfer study**: train a small model on
  engine-generated data, measure before/after with Mizan itself,
  and test transfer to held-out families and external tasks —
  narrowing and side effects measured, not assumed away.
- **External comparison programme**: systematic comparison with
  independent and non-independent benchmark sites; superiority
  claimed only if proven under stated conditions, otherwise the
  comparison is published as-is.

Proof obligations: 3D uniqueness by construction or propagation
before any headline 3D number; training claims in conditional
form with exact premises (absolute no-side-effects forms are
already refuted); hH evidence accumulated and reported, never
declared discharged by fiat.

## What stars will never buy

- No change to the ruler to flatter any model, sponsor, or
  ranking.
- No headline number from unproven-uniqueness tasks.
- No merged single score hiding per-track weakness.
- No claim that passing Mizan certifies general intelligence:
  strong general capabilities are necessary, not sufficient.
- No publication of results we cannot re-derive from files.

If the stars never come, the engine still measures what it
measures, and the proofs still hold. If they do come, they fund
attention and effort — the milestones above — not conclusions.
