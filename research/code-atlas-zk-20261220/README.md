# Code Atlas on zk/crypto verification projects — 2026-12-20

Second external generalization round for the generalized Code Atlas
(`rust/tools/code_atlas.py`), on five repositories suggested via
Gemini. Method, same as the first round: inert read-only text
analysis only. No external code was built, run, tested, imported,
or installed. Semantic edges are the approximate text resolver
(no SCIP index of external code). Accuracy first, strength second,
speed last; code size is not a criterion.

Reproduce: `python3 evaluate_external.py` in this directory
(configs in `configs/`, machine-readable output in `results.json`).
External snapshots were shallow clones outside the repository;
commits are pinned below. google/anneal was verified by GitHub
API metadata only — its checkout was not completed, the atlas was
not run on it, and no accuracy/gap claim is made for it.

## Repository existence and license (observed 2026-12-20)

- `Verified-zkEVM/rust-lean` — exists, 17 stars / 5 forks, commit
  `49a83d2a231c24f8a26a694ca2badaa36fb3914d`. 18 Rust / 86 Lean
  files. **No license file found** in the snapshot and the API
  reports no license: public visibility is not a license grant,
  so it must not be called open-source licensed without
  qualification. A collection of separate zkVM-component
  verification subprojects (Hax/Aeneas), not one engine.
- `succinctlabs/sp1-lean` — exists, 30 stars / 2 forks, commit
  `512e944ab2a680593125265694dcbd9b058b4dcb`. **0 Rust / 396 Lean**
  files: the SP1 Rust constraint code is not in this repository;
  it holds Lean verification of SP1 Hypercube RISC-V chips with
  extracted Lean circuit representations. `LICENSE-APACHE` and
  `LICENSE-MIT` present (recipient choice); API reports Apache-2.0.
- `Beneficial-AI-Foundation/curve25519-dalek-lean-verify` — exists,
  14 stars / 18 forks, commit
  `52cad87d054943c96c984d99d9ea9e5d043b0d65`. 51 Rust / 244 Lean.
  Root license Apache-2.0; nested `curve25519-dalek` crate is
  BSD-3-Clause. Its README says latest development moved to a
  fork and this repository will later be updated/archived.
- `google/anneal` — exists, 4,771 stars / 159 forks, commit
  observed `694bbfacf0d2e21181de4801a125525951070bff`. API tree:
  3,477 files, 1,146 Rust / 1,471 Lean. License files for
  Apache-2.0, BSD, and MIT are present (user's option per its
  docs); API reports Apache-2.0. Metadata only in this round.
- `hardenedlinux/cedar-poo-spec` — exists, 2 stars / 2 forks,
  commit `cd832a51b669b5faa744f8683ea429136ff72b7b`. 171 Rust /
  397 Lean, root license Apache-2.0. Not simply "Amazon Cedar
  Rust engine + Lean spec": it composes typed authorization
  capabilities with an upstream Cedar Lean specification and
  checks exported cases against the official Rust Cedar
  authorizer.

## Accuracy measured

- Discovery: atlas Rust/Lean file counts matched independent
  walks exactly on all four cloned repositories (18/86, 0/396,
  51/244, 171/397; precision/recall 1.000 where defined). This
  proves scope handling under the same exclusions, not semantics.
- Internal Cargo dependencies vs independent TOML re-derivation:
  rust-lean 1/1 and cedar 19/19, precision/recall 1.000/1.000;
  sp1-lean and dalek have none in scope (0/0, undefined ratio).
- Deviation was 0 on all four because the configs declare no
  crate order and do not require proof cards. That is a coverage
  gap (undeclared spec), **not** evidence of architectural
  correctness. Proof cards: 0 in all four; Rust files without a
  card: 18 / 0 / 51 / 171.
- Stem proof links: 0 / 0 / 0 / 7. The three zeros are the honest
  finding: extraction projects relate Rust and Lean by
  generation (Hax/Aeneas/SP1 extraction), not by file-name
  convention, so name matching finds nothing despite real
  relationships. Unlinked Lean files (86/86, 396/396, 244/244,
  390/397) therefore mean "this link model does not cover
  extraction", never "unproven".

## Two accuracy defects found and fixed in this round

1. **Bare-word `admit` was precision 0 on cedar.** First run
   reported 33 Lean sorry/admit hits in 11 files; context
   inspection showed all 33 were a domain function
   (`def admit`, `ledger.admit`, `simp [admit]`, `admit?`), none
   the admit tactic. Fix: `admit` counts only in tactic position
   (line start, after `by`, `;`, `<;>`); `sorry` keeps comment/
   string stripping plus def/theorem/dot guards. After the fix
   cedar reports 0, and the other counts are unchanged
   (rust-lean 23, sp1-lean 1, dalek 6). Regression cases are in
   `tools/test_code_atlas.py` (25 tests, all passing).
2. **Lean files had no import dimension.** Impact starting at a
   Lean file reached only itself, so on Lean-only sp1-lean the
   atlas graph was islands. Fix: `import Foo.Bar` becomes a D3
   declared-text edge when it resolves to a unique in-repo file
   (`Foo/Bar.lean` suffix); external (Mathlib/Clean/…) or
   ambiguous imports emit no edge, and unresolved counts are
   reported. Resolved/seen: rust-lean 128/212, sp1-lean
   1,899/2,404, dalek 1,203/1,268, cedar 931/1,055. The sp1-lean
   AddChip impact example went from 1 file to 5 files at depth 1
   and 33 at depth 2. Resolution is declared-text, not exact:
   Lean search-path roots are not modelled.

A third fix addresses the extraction-link gap without guessing:
config `proof_link_pairs = ["src/lib.rs -> lean/Lib.lean"]`
declares Rust↔Lean pairs explicitly (edge precision
declared-text; unknown endpoints fail loudly). The atlas still
does not infer extraction relationships on its own.

## Gap signals in context (textual; never vulnerabilities)

- rust-lean: 23 `sorry` in 7 files (raw word upper bound 24; the
  extra hit is comment prose, correctly stripped) — real
  unfinished proof obligations in the snapshot. 22 `axiom`
  declarations in 6 files, largely generated/external modelling
  axioms for core/Rust library functions: declared assumptions
  to enumerate, not defects by themselves. 9 Rust `unsafe` in
  2 files (field-arithmetic models): review surface only.
- sp1-lean: exactly 1 `sorry`, in
  `SP1Clean/Soundness/SP1GatedVm.lean`, documented in surrounding
  comments as the sole residual decode seam (raw bound 27, the
  rest prose about sorry-free status, correctly stripped). Its
  own docs are internally inconsistent about completeness
  (README lists five deferred completeness skeletons including
  DivRem; a registry file says only DivRem; the DivRem contract
  file says completeness is proved) — a documentation-consistency
  finding the atlas surfaces but cannot adjudicate without
  building, which this round forbids. 0 axioms, 0 unsafe.
- dalek: 6 `sorry` in 3 files (raw bound 28). Inspected cases
  include Edwards associativity, Ristretto representation, and
  Montgomery multiplication with a TODO/issue reference; one
  further bare `sorry` sits inside a doc-comment code block and
  is correctly not counted, and the project has an
  `@[externally_verified]` attribute distinguishing intentional
  externally-proved sorries. 22 axioms in 2 files (generated
  external-function models). 33 `unsafe` in 4 files, concentrated
  in vector/AVX2 field code.
- cedar: 0 sorry/admit after the fix (raw bound 35, all domain
  `admit`/prose), 0 axioms, 14 `unsafe` in 2 files (allocation
  bridge).

Compression signal (top-50 repeated 5-line blocks, window-saved
lines, upper bound only because windows overlap): rust-lean 530,
sp1-lean 5,325, dalek 1,790, cedar 1,205. Not safe-deletion
savings.

## Strength and market importance — evidence and limits

What the evidence supports:

- The problem area is real and active: google/anneal (a Rust→Lean
  verifier) had 4,771 stars / 159 forks and a 1,146-Rust /
  1,471-Lean tree when observed; four smaller zk/crypto/
  authorization verification projects exist with the same
  Rust+Lean shape. Criticality does not track stars
  (cedar-poo-spec: 2 stars; dalek-verify: 14).
- The atlas now covers that shape more honestly: exact discovery,
  exact internal Cargo dependencies where present, Lean import
  graph, declared extraction pairs, and gap signals whose two
  measured false-positive classes (comment prose, domain
  `admit`) are fixed and regression-tested.
- Its distinctive composition remains governance, not
  verification: proof-card dimension, declared-architecture
  deviation, typed impact, pattern fingerprints, gated
  compression. Anneal verifies Rust in Lean; it is not an
  atlas/governance layer, and its stars do not transfer.

What is **not** proven: atlas users, adoption, willingness to
pay, market size, development speedup (the 25–40% figure remains
an unmeasured estimate), semantic accuracy against compiler
truth on external code (no SCIP run), extraction-link coverage
without declared pairs, and any claim on anneal itself.
Specialist tools still beat the atlas inside their own function
(rust-analyzer semantics, ripgrep search, ast-grep structure,
jscpd clones); the atlas claim is breadth of typed governance
with labelled precision, nothing stronger.
