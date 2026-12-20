# Docs post-fixes refresh — 2026-12-20

Local only, unuploaded. No upload, no model/provider calls, no
code logic edits. Owned files only: `README.md`,
`rust/README.md`, `rust/CHANGELOG.md`, `rust/ARCHITECTURE.md`,
`rust/ROADMAP.md`, `rust/crates/engine-complexity/DIVERSITY.md`,
`rust/crates/*/src/lib.rs` (doc comments only), plus this
report.

Source reports read first, in full:
`k-status-matrix-post-fixes-20261220.md`,
`syndrome-puzzle-presentation-split-20261220.md`,
`battery-strict-distinct-semantic-20261220.md`,
`k6-lock-context-binding-20261220.md`,
`semantic-exact-duplication-20261220.md`. Code facts
re-checked by grep/read in `syndrome_witness.rs` (`Puzzle`
private `a`/`b`/`checks`, `PresentedPuzzle` `n`/`q`/`r`),
`pcas_lc.rs` (`LockContext`, `lock_hypothesis_bound`, no
in-repo caller outside that file), `battery.rs`
(`distinct_prompts`, `prompt_collisions`,
`distinct_prompt_symbols`, `prompt_symbol_collisions`,
`distinctness_guarantee`, strict emission gate as `Err`),
`extension.rs` (extension battery key is the
`(prompt, ideal)` pair only), and `semantic.rs`
(`placement_origin`, seed 0 centred).

## Counts

- Relevant claims checked: **64**.
- Fixed (stale, incomplete or overstated wording corrected,
  or a missing post-fix contract added): **38**.
- Already correct (checked, left unchanged): **22**.
- Unverifiable in this round (left unchanged, not cited as
  verified here): **4**.
- 38 + 22 + 4 = 64.
- Replacement edits: **30**, across **9** owned files edited
  (`rust/README.md` 5, `rust/CHANGELOG.md` 3,
  `rust/ARCHITECTURE.md` 11, `rust/ROADMAP.md` 2,
  `rust/crates/engine-complexity/DIVERSITY.md` 3,
  `engine-complexity/src/lib.rs` 3, `engine-cli/src/lib.rs`
  1, `engine-text/src/lib.rs` 1,
  `engine-extensions/src/lib.rs` 1), plus this new report.
  Root `README.md` and the other 6 `lib.rs` files were
  checked and not edited.

Per file (checked / fixed / already correct / unverifiable):

- `README.md` (root, historical spec): 2 / 0 / 2 / 0. Its
  banner already scopes it as the 2026-12-09 spec, not
  current product docs, and already says local K1–K7 notes
  are not in the published copy. No K counts live there, so
  none were added.
- `rust/README.md`: 14 / 9 / 4 / 1.
- `rust/CHANGELOG.md`: 9 / 6 / 2 / 1.
- `rust/ARCHITECTURE.md`: 14 / 10 / 3 / 1.
- `rust/ROADMAP.md`: 5 / 3 / 2 / 0.
- `rust/crates/engine-complexity/DIVERSITY.md`: 7 / 4 / 2 / 1.
- `rust/crates/*/src/lib.rs` (10 files): 13 / 6 / 7 / 0.

## What was fixed

- **K1–K7 counts everywhere they were stale**
  (`rust/README.md`, `rust/CHANGELOG.md`,
  `rust/ARCHITECTURE.md`, `rust/ROADMAP.md`): pre-post-fix
  "5 killed / 4 survived / 12 untested" → **6 killed**
  (K1a, K2a, K4(i), K4(iii-a), K6d literal, K7a) /
  **4 survived-that-clause** (K1c, K4(iii-b), K5a, K6c) /
  **11 untested** of 21, no K fully adjudicated. The old
  counts remain only where explicitly labelled pre-post-fix
  history. Only verdict change: K6d untested → killed
  literal; no killed claim resurrected.
- **K6d / locked confirmation**: every "K6a/K6b/K6d untested"
  became K6a/K6b untested, K6d killed literal. The versioned
  `LockContext` bound lock is stated as a partial fix:
  post-lock context substitution rejected (12/12
  `ContextMismatch` per the source report), legacy path
  legacy/unbound, **no in-repo caller migrated**, declared
  context strings not proven truthful, fingerprint not a
  cryptographic commitment, and **pre-lock grinding is not
  prevented** — the K6d kill stands.
- **K4(iii) / semantic duplication**: every "current binary
  unverified" was replaced with the placement-fix numbers:
  exact pairs 1/28680 fresh → **0/28680 on both**
  re-measured 240-task samples, near 1187/28680 = 4.1388%
  fresh and 1156/28680 = 4.0307% original, expected
  ~0.377 → ~0.00651 pairs per 240, **~58x rarer, not
  impossible** (e.g. 1/99 for «ن» 17x17 given the same
  content draw), distinct semantic prompts per (size,
  symbol) at 17: 19901 → 1292454 where stated. K4(iii-a)
  kill stands; near-duplication barely moved; skeleton
  narrowness not addressed (26/36 and 21/36 are
  pre-placement sample values, scoped as such in
  `DIVERSITY.md`); semantic ruler changed, before/after
  scores not comparable seed-for-seed.
- **Core-battery `strict_distinct` contract**
  (`rust/README.md` distinctness paragraph + JSON example,
  `rust/ARCHITECTURE.md` battery row, `rust/ROADMAP.md`,
  `engine-cli/src/lib.rs` battery doc): prompt, non-empty
  symbol prompt, ideal and actual seed are each checked
  **separately** — same prompt/different ideal and same
  ideal/different prompt are both refused, not only exact
  prompt+ideal duplicates; final strict gate is a real
  error; output carries `distinct_prompts`/
  `prompt_collisions`, `distinct_prompt_symbols`/
  `prompt_symbol_collisions` and `distinctness_guarantee`
  in words; opting out (`strict_distinct: false` /
  `--allow-collisions`) states `none: ...` with duplicates
  counted. Limits stated everywhere the contract is stated:
  exact byte equality only, near-duplicates not rejected,
  **within one emitted battery only**, cross-battery repeats
  not covered.
- **Extension batteries are weaker, now said so**
  (`rust/ARCHITECTURE.md` extension row + batteries bullet,
  `engine-extensions/src/lib.rs`): they enforce
  pairwise-distinct prompt+ideal **pairs only**, so the same
  prompt with two ideals (or same ideal, two prompts) is not
  refused there and there is no `distinctness_guarantee`
  field. The old "same strict-distinct discipline as the
  core battery" wording was false after the core fix and
  was removed.
- **Syndrome presentation split** (`rust/README.md` module
  row + deviation section + K2a consequence,
  `rust/ARCHITECTURE.md` syndrome row + K status,
  `rust/ROADMAP.md`, `rust/CHANGELOG.md`,
  `engine-complexity/src/lib.rs` responsibility + trust
  boundary): `Puzzle` is scorer-private, `a`/`b`/`checks`
  private with no public accessors and redacted in `Debug`;
  only `PresentedPuzzle` (`n`/`q`/`r` +
  `decoding_radius()`, JSON `present`,
  `include_witness=false` emits `presented`) is presentable.
  Limits stated: **interface split, not a cryptographic
  boundary**; whoever holds a `Puzzle`, seed or scorer-side
  JSON holds the witness; other JSON modes still emit
  scorer-private data by design; `PresentedPuzzle` alone is
  not a task; K2a kill stands.
- **Semantic placement in module docs**
  (`rust/ARCHITECTURE.md` semantic row,
  `engine-text/src/lib.rs`): seed-dependent block placement,
  seed 0 centred, ~58x rarer not impossible, ruler changed.
- **Stale line counts in `rust/ARCHITECTURE.md`** for the
  modules this round touched, re-read with `wc -l`:
  `semantic.rs` 2992 → 3269, `battery.rs` 1973 → 2229,
  `syndrome_witness.rs` 1653 → 1891, `pcas_lc.rs` 900 →
  1924, `diversity.rs` 1785 → 2369, `engine-cli/src/lib.rs`
  65 → 117; and its "re-exports all modules" corrected to
  40 of 49 (syndrome/pcas/dual/unified, diversity, shortcut
  gate, general kernel, READ description/dsl stay
  owning-crate only).
- **Test counts**: no count was changed on a source
  report's word alone. The 555-test workspace count in
  `rust/CHANGELOG.md` and `rust/ARCHITECTURE.md` is now
  explicitly scoped as a **pre-post-fix historical** run,
  not a current total, not re-run here. `DIVERSITY.md`
  counts were updated only from this round's own listing
  (below): diversity lib filter 10 → 17 listed,
  `diversity_adversarial` 7 → 10 listed, `shortcut_gate`
  lib filter 6 → 18 listed, `shortcut_gate_adversarial`
  4 → 6 listed, each labelled listed-not-re-run.

## Already correct (22, examples)

Root `README.md` banner scope (2); `rust/README.md`
empirical K1/K7 demotion, K7b-untested similarity limit,
`grid_index` combination distinctness, strict-by-default
presets (4); `rust/CHANGELOG.md` K7 fingerprint/index limit,
manual tests never headline (2); `rust/ARCHITECTURE.md`
diversity-row K4 kills, registry prompt+ideal pair wording
as stated, headline/hH unchanged (3); `rust/ROADMAP.md`
fixed-ruler and hH invariants (2); `DIVERSITY.md` K4(i)
macro AUC 0.999907 (239/240) and the scoped stratified-batch
counts (2); `lib.rs` facade non-export list and the 6
`lib.rs` files with no relevant stale claim
(`engine-audit`, `engine-core`, `engine-generation`,
`engine-rules`, `engine-uniqueness`, `engine-verify`) (7).

## Unverifiable in this round (4, left unchanged)

- Lean theorem counts quoted in `rust/README.md`
  (80/51/18) and `rust/CHANGELOG.md` (52 files / 2,637
  theorems): not re-counted here.
- The extension preservation-proof claim in
  `rust/ARCHITECTURE.md` (Lean, `NoiseChannel.lean` §4):
  not re-verified here; only its distinctness wording was
  scoped to prompt+ideal pairs against the code.
- Semantic skeleton distinctness **after** placement: not
  re-measured in the source reports; `DIVERSITY.md` now
  scopes 26/36 and 21/36 to the pre-placement samples.
- Current workspace test total: not re-run; 555 is
  historical pre-post-fix only (above).

## Verification

- Stale-phrase grep over all owned docs for `5 killed`,
  `12 untested`, `5/4/12`, `K6a/K6b/K6d untested`,
  `current-binary.*unverified`, `current binary unverified`,
  `duplication unverified`, `same strict-distinct`,
  `re-exports all`: remaining hits are only the explicitly
  labelled pre-post-fix history lines in `rust/README.md`,
  `rust/CHANGELOG.md`, `rust/ARCHITECTURE.md` (each stating
  the current 6/4/11 alongside), plus the accurate
  "combined prompt+ideal key" mention inside the new
  separate-checks contract. No unlabelled stale claim
  remains.
- Test listing (this round, source for the `DIVERSITY.md`
  counts): `cargo test -p engine-complexity --lib diversity
  -- --list` → 17 tests; `--test diversity_adversarial
  -- --list` → 10; `--lib shortcut_gate -- --list` → 18;
  `--test shortcut_gate_adversarial -- --list` → 6.
  Listed, not run, in this docs round. All other test
  numbers quoted in the edited docs (12/12, 0/28680,
  1187/28680, 1156/28680, ~58x) are from the five source
  reports named above.
- `cargo check -p engine-complexity -p engine-cli
  -p engine-text -p engine-extensions`: exit 0.
- `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps` on the
  same 4 crates: exit 0. `lib.rs` edits are doc comments
  only; no code logic changed anywhere in this round.

## Limits

- Docs only: no generator, scorer, criterion or verdict
  changed; no measurement re-run; no model/provider calls.
- K6d-literal kill stands (pre-lock grinding not
  prevented); K4(iii-a) kill stands (~58x rarer, not
  impossible); K2a/K4(i)/K1a/K7a kills stand; 11/21 clauses
  untested; no K fully adjudicated.
- Exact distinctness holds within one core battery only;
  extension batteries remain prompt+ideal pair-only.
- `PresentedPuzzle` is an interface split, not a
  cryptographic boundary.
- Semantic scores before/after placement are not the same
  ruler.
- Everything local and unuploaded; the published copy is
  unchanged until Mohamed orders an upload and it is read
  back. No upload was made or claimed.
