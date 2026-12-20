# Code Atlas generalization: any Rust + Lean 4 project (2026-12-20)

Mohamed's direction: generalize the atlas so a simple config file
makes it usable on any Rust + Lean 4 project (blockchain, zkEVM,
critical systems), then measure it on other open-source projects:
accuracy first, and whether it discovers real gaps — with no false
vulnerability claims.

## What was implemented

- `code-atlas.toml` at a project root (or `--config PATH`, or a dict
  in the Python API): `name`, `rust` / `lean` / `proof_cards` globs,
  `exclude`, `crate_order` (declared layering, `[]` = none),
  `require_proof_cards` (default: only when cards exist),
  `proof_links` (`cards|stem|both`), `proof_card_segment`
  (`path|stem`). Unknown keys / wrong types fail loudly.
- No config = layout-agnostic defaults: `**/*.rs`, `**/*.lean`,
  `**/proof/**/*.md`, excluding `.git/target/.lake/node_modules`.
  No layering or proof-card requirement is invented for a project
  that never declared one; missing cards / unlinked Lean files are
  coverage gaps beside the deviation score, not deviations.
- Crate identity = nearest ancestor `Cargo.toml` package name (any
  layout: `crates/<c>/src`, `<c>/src`, `src/`), module paths from
  the first `src/` segment, Cargo path/workspace dependencies
  resolved relative to each manifest in any layout.
- Stem proof links for card-less projects: Rust `vec-methods.rs`
  <-> Lean `VecMethods.lean` by unique normalized stem, labelled
  `approximate` name-convention edges, never exact proof links.
- Gap signals (textual precision, path always shown, never a
  vulnerability claim): Lean `sorry|admit` and `axiom` declarations
  after stripping Lean comments/strings, Rust `unsafe` after
  stripping Rust comments/strings.
- Mizan pins its exact scope in `rust/code-atlas.toml`; its measured
  stats are unchanged (77 Rust / 52 Lean / 77 cards, deviation 0).
- Tests: 25/25 (`tools/test_code_atlas.py`), including generic
  layout, default discovery, and loud config validation.

Two accuracy bugs were found by the external measurement and fixed
in the same round:

1. Workspace-inherited *external* dependencies were counted as
   internal Cargo edges: dependency precision 0.488 on cryspen/hax
   (63 false positives) and 0.918 on cryspen/libcrux. After the fix
   (internal only when the workspace table gives a path or the label
   is a known local package): precision and recall 1.000 on both
   (60/60 and 246/246 internal dependencies vs an independent TOML
   re-derivation).
2. Lean `sorry` signal false-positived on header prose ("no sorry"):
   38 hits in 34 Mizan Lean files, all prose. After stripping Lean
   comments/strings: 0 on Mizan.

## External measurement (text-only)

Projects cloned shallow, analysed by reading text only — no cargo,
no rust-analyzer, no build/test execution of external code (an
execution-risk check on the downloaded content required this), so
external semantic edges are the labelled approximate resolver, not
SCIP compiler precision. Licences respected; no external code copied
into this repo. Script: `evaluate_external.py`; raw numbers:
`results.json`.

| Project | Commit | Rust | Lean | Build | Discovery P/R | Cargo internal deps P/R |
|---|---|---:|---:|---:|---|---|
| AeneasVerif/aeneas (Apache-2.0) | 6aaefc2 | 123 | 421 | 4.0s | 1.000/1.000 both | none declared (0/0) |
| cryspen/hax (Apache-2.0) | c9708f9 | 457 | 272 | 9.6s | 1.000/1.000 both | 1.000/1.000 (60) |
| cryspen/libcrux (Apache-2.0 OR MIT) | ba253df | 705 | 3 | 10.5s | 1.000/1.000 both | 1.000/1.000 (246) |

Discovery ground truth is an independent directory walk with the
same exclusions, so 1.000 there proves scope handling, not semantic
accuracy. No zkEVM Rust+Lean project was in the measured set:
aeneas/hax are Rust-to-Lean verification infrastructure and libcrux
is critical cryptography; a zkEVM claim would need its own run.

## Gaps discovered — verified context, not vulnerabilities

- **aeneas**: 100 stem proof links (tests/src/*.rs <->
  tests/lean/*.lean, e.g. `adt-borrows.rs` <-> `AdtBorrows.lean`);
  321/421 Lean files unlinked by stem/card (backends, std models —
  the link model does not cover them). `sorry` signal 22 in 3 files,
  all explained on inspection: 17 in `tests/lean/Tutorial/
  Exercises.lean` (intentional exercises), 5 tactic-syntax
  constructions (`(tactic| sorry)`) in tactic implementation code.
  Zero shipped-proof `sorry` found. 31 `axiom` declarations in 20
  files are modelling axioms for Rust std/core (e.g. atomic types) —
  declared assumptions, exactly what a reviewer should enumerate,
  not a defect by themselves. `unsafe` 9, all in test files.
- **hax**: only 4 stem links; 268/272 Lean files unlinked (proof
  libraries and snapshots do not follow the stem convention — the
  card/stem model is the limiting factor here). `sorry` signal 50
  in 21 files: 9 bare `sorry` lines in
  `examples/sha3/proofs/.../Verification/Equivalence.lean` are a
  real unfinished-proof gap in an example; the rest are in
  `legacy-lean-xfail` snapshot tests (expected-failure fixtures).
  `unsafe` 98 in 18 files, concentrated in core-models
  (iter/num/mem) — a review surface, not a finding.
- **libcrux**: 3 Lean files (SHA3 aeneas-lean extraction), 0 stem
  links, 0 sorry/axiom signals. `unsafe` 365 in 28 files,
  concentrated in SIMD intrinsics (avx2.rs 99, arm64.rs 93) — the
  expected shape for critical crypto, and precisely the surface a
  proof-coverage map should join against. No proof cards exist in
  any external project, so card coverage is 0% everywhere: the
  atlas reports it as a coverage gap, deviation stays 0 because
  none of them declared our card spec.

## Honest limits

- External semantic/impact accuracy is **not** compiler-measured:
  approximate resolver only, because external code was not executed
  or indexed with rust-analyzer in this round. Impact examples are
  plausible file-unit closures (hax-types lib.rs depth-1: 20 files;
  libcrux traits kem.rs depth-1: 8 files), not precision-scored.
- Stem links are name convention; aeneas's 100 look systematic, but
  uniqueness-on-both-sides is the only guard.
- Gap signals are textual; context classification above was manual
  sample inspection, not automated judgement.
- Ambiguous Lean basenames (aeneas 62, hax 23) are counted and
  excluded from card-link lookup rather than guessed.
