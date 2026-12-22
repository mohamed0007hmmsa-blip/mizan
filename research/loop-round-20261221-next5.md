# Loop round 2026-12-21 next5 — organization ratchet baseline recalibration

Local only. No publish/push, freeze snapshot untouched, no model/provider
calls, no headline ruler/task/scoring change, infer_kernel unchanged and
still disabled diagnostic-only. No Lean file and no Rust source touched;
the change is the baseline in `tools/check_organization.py` (plus its
explanatory comments) and `docs/CODE_ORGANIZATION.md`. This closes queue
item (1) from next4: the reviewed recalibration decision, with item 1
decided explicitly.

## Verified starting point (re-run, not copied from summaries)

Before this round, `python3 tools/check_organization.py` exit 0:
56 Lean files, 2710 theorems, 44 duplicate groups, extra copies 62 vs
baseline 106, 32 short aliases, full re-proof groups 31 vs baseline 66.
Rust side, unchanged throughout: 86 files, 116039 lines, 26 files
>= 1500 lines, largest 6189. No cargo/lean/publish process was running
and no publish lock file existed before editing.

## Decision: baseline 106/66 -> 62/31, headroom explicitly zero

The new baseline is exactly the measured count under namespace-aware
statement identity: extra copies 62, full re-proof groups 31. Headroom
is zero, on purpose, and that is the small-headroom justification: this
gate is a ratchet whose whole function is "counts may fall, never rise
without a reviewed change naming the new duplicate". The old 44 extra /
35 full-group slack was not earned by dedup; it appeared because the
counting identity changed in next4 (namespace-distinct definitions
stopped colliding). Keeping any of that slack would license that many
new true duplicates to enter silently, which is exactly the failure the
ratchet exists to prevent. A future legitimate duplicate is not blocked
forever; it must arrive with a reviewed baseline change that names it,
the same review this round applied to item 1. Dedup work lowers the
baseline from here.

After the change, checker exit 0: 56 Lean files, 2710 theorems,
44 duplicate groups, extra copies 62 (baseline 62), 32 short aliases,
full re-proof groups 31 (baseline 31). Exit 0 now means "at the
measured debt level", no longer "44/35 below an obsolete baseline".
It still does not mean the debt is repaid: 62 extra copies and 31 full
re-proof groups remain counted debt.

## Item 1 disposition: kept, counted, named — not absorbed, not deleted

`BayesSelect.refute_greedy_not_batch_optimal` (lean/BayesSelect.lean,
section 6b: greedy one-step score does not imply batch optimality) and
`InferKernel.refute_pair_greedy_not_batch_optimal`
(lean/InferKernel.lean, section 5e: greedy joint-pair choice is still
not batch-optimal) state the identical arithmetic:
`(10 : Nat) > 9 ∧ 10 + 0 < 9 + 9`, each proved by `decide`. Verified
by grep over the tree: the only references to either name are its own
`#print axioms` line and the next3/next4 research notes; no other Lean
file uses either theorem. Neither file imports the other; neither file
has any import at all — both are standalone proof cards for their Rust
modules, and refutations are mandatory in this project.

Options considered: (a) delete one — rejected, it would remove a
mandatory refutation from a standalone file to flatter a count;
(b) alias one to the other — rejected, it requires adding an import
coupling between two diagnostic modules (one of them the disabled
infer_kernel) purely for ratchet cosmetics, and would only move the
pair from full re-proof to alias while the extra copy stayed counted;
(c) keep both and count them — chosen. The pair contributes exactly
1 of the 62 extra copies and 1 of the 31 full re-proof groups, and is
named in the baseline comment in `tools/check_organization.py` and in
`docs/CODE_ORGANIZATION.md`, so the recalibration does not silently
absorb it. If the two modules are ever coupled for their own sake,
dedup then and lower the baseline in that change.

## Adversarial check: the ratchet still bites (scratch copies only)

All adversarial runs were in a scratch copy of the checker plus the
live `lean/*.lean` files outside the live tree; the live tree was
re-verified clean afterwards (56 files, 2710 theorems, 62/31, exit 0,
no scratch files present) and the scratch copy was removed.

- Scratch baseline, unmodified copy: 62 (baseline 62), 31 (baseline
  31), exit 0 — the copy reproduces the live counts exactly.
- Scratch + one true duplicate (a third copy of the item 1 statement
  in a new file): extra copies 63 vs baseline 62, exit 1, FAIL line
  printed. Full groups stayed 31 because that group already had >= 2
  full re-proofs; the extra-copies arm caught it alone.
- Scratch + a novel duplicate pair (two copies of a statement not
  previously present): extra copies 63 vs 62 and full re-proof groups
  32 vs 31, exit 1, both FAIL lines printed.
- Scratch + a namespace-distinct same-text pair (`ScratchAlpha.score`
  vs `ScratchBeta.score`, identical statement text `score = score`):
  counts unchanged at 62/31, exit 0 — namespace-distinct identity from
  next4 still does not trip the recalibrated ratchet.

## Tests

- `tools/test_check_organization.py`: 11/11 passed (plain runner).
- `tools/test_publish_corrections.py`: 17 tests, OK (it invokes the
  checker in the publish path; publish itself was not run).
- `py_compile` on `tools/check_organization.py` and its test: OK.
- No Lean touched, so no Lean compile and no sorryAx check this round;
  no Rust touched, so no cargo run. Stated, not implied.

## Incidents / side findings

- `docs/CODE_ORGANIZATION.md` contained a mangled fragment line
  `s (one thing, one home)` where a heading had been split by the
  next4 paragraph insertion. Restored as the heading
  `## Rules (one thing, one home)` in this round; no rule text changed.
- `research/external-reproduction-packet-20261221.md` still cites the
  historical "110 vs baseline 106" from when it was written. That is a
  dated research snapshot, left untouched as history; living docs
  (CODE_ORGANIZATION.md, checker comments) now carry only 62/31 as the
  current baseline, with 106/66 mentioned solely as the retired value.
- No other incidents. No process or lock conflicts; sole worker.

## Verdicts / limits / next queue

- DONE (routine governance, not a breakthrough): baseline recalibrated
  106/66 -> 62/31 at zero headroom from re-measured counts; item 1 kept
  deliberately, counted, and named in code and docs; ratchet proven to
  fail on one added true duplicate and to pass namespace-distinct
  same-text statements, in scratch copies with the live tree restored
  clean.
- PARTIAL / unchanged limits: 62 extra copies and 31 full re-proof
  groups of real counted debt remain; verbatim definitions copied under
  different namespaces and renamed-definition duplicates are still not
  detected (next4 limits stand); exact-text floor, not semantic
  equivalence. No headline, scoring, or model claim.
- Publish still parked 11/15 batches, 18/573 files missing, no publish
  attempted, freeze snapshot untouched. Copilot final review still
  owed, no route; not impersonated.
- Next queue: (1) twin/hybrid successor pre-registration or park
  infer_kernel robustness for external reproduction; (2) counted-debt
  dedup tranche against the new 62/31 baseline (each removal lowers
  it), only where proof meaning and references are preserved;
  (3) external-reproduction packet completion after publish;
  (4) Copilot final review when a route exists; (5) publish completion
  only with Mohamed pressing approval cards, then readback and CI.
  Never a competing publish.
