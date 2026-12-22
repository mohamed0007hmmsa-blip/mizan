# Loop round 2026-12-21 next6 — counted-debt dedup tranche vs 62/31

Local only. No publish/push, freeze snapshot untouched, no
model/provider calls, no headline ruler/task/scoring change,
infer_kernel/bayes unchanged and still disabled diagnostic-only.
Routine governance round, not a breakthrough. Queue item (2) from
next5, bounded to generic counting helpers only.

## Verified starting point (re-run, not copied from summaries)

Before editing, `python3 tools/check_organization.py` exit 0:
56 Lean files, 2710 theorems, 44 duplicate groups, extra copies
62 (baseline 62), 32 short aliases, full re-proof groups 31
(baseline 31). Rust unchanged throughout: 86 files, 116039 lines,
26 files >= 1500 lines, largest 6189. No cargo/lean/publish
process was running.

## What was NOT deduped, and why (counterexample to naive dedup)

Several counted pairs state the identical existential text but
carry different witnesses, and the witness is the meaning:
`ac7_two_kind_free_L` vs `ac7_ideal_channel_free_L`
(AuditConditional), the `red6_*`/`red7_strict_*` pairs
(RedCounterexamples), `side_allowed_alone_not_unique` vs
`side_forbidden_alone_not_unique` (RelationalRules). Aliasing the
second to the first would keep the formal statement and destroy
the named construction/refutation. Those stay counted. Item 1
(BayesSelect/InferKernel greedy pair) also stays, per next5.

## Change: three generic helpers to their canonical home

`lean/Foundation.lean` gained, verbatim proofs, with `#print
axioms` each: `MizanFoundation.nodup_map_inj`,
`MizanFoundation.nodup_flatMap_disjoint`,
`MizanFoundation.sum_const_range`. Nine full re-proofs deleted:

- `nodup_map_inj`: AxesCardinality (3 use sites qualified, import
  Foundation added, its `#print axioms Axes.nodup_map_inj` line
  removed — the canonical print lives in Foundation),
  SeedCoverage and SeedDistinctness (unused locally, already
  imported Foundation).
- `nodup_map_inj_on` (same statement, binder name aside),
  `nodup_flatMap_disjoint`, `sum_const_range`: DiverseGeneration
  (10 + 2 + 2 qualified use sites) and MosaicExplosion
  (9 + 2 + 2), both now import Foundation only; headers updated
  from "no imports" to say so. AxesCardinality's own distinct
  `sum_const_range (b c)` and `nodup_flatMap_disjoint` variants
  were left alone (different statements).

No theorem statement, witness, or reference changed meaning: every
deleted name either was unused in its file or its uses now name
the canonical theorem with the identical statement. No external
file referenced any deleted qualified name (grep over lean/;
Master.lean references none of them). Baseline lowered by exactly
the earned amount in `tools/check_organization.py` and
`docs/CODE_ORGANIZATION.md`; `lean/INDEX.md` counts updated
(Axes 21->20, SeedCoverage 15->14, SeedDistinctness 9->8,
DiverseGeneration 64->61, MosaicExplosion 108->105, Foundation
importers thirteen->sixteen family files).

Files owned/edited this round: lean/Foundation.lean,
lean/AxesCardinality.lean, lean/SeedCoverage.lean,
lean/SeedDistinctness.lean, lean/DiverseGeneration.lean,
lean/MosaicExplosion.lean, lean/INDEX.md,
tools/check_organization.py, docs/CODE_ORGANIZATION.md, this
report, research/loop-log.md. No Rust source touched.

## Exact counts old -> new (checker + count.sh output)

- Theorems 2710 -> 2704 (-9 deleted, +3 canonical).
- Duplicate groups 44 -> 40; extra copies 62 -> 57 (baseline 57);
  full re-proof groups 31 -> 27 (baseline 27); aliases 32 -> 32.
- count.sh: 56 files, 2704 theorems, 57175 lines (was 57260),
  2408 `#print axioms` lines (was 2412), INDEX tables match,
  exit 0. Checker exit 0 at zero headroom again.

## Verification (actual output read)

- Lean 4.36.0 compile, exit 0 each, zero sorryAx each:
  Foundation, AxesCardinality, SeedCoverage, SeedDistinctness,
  DiverseGeneration, MosaicExplosion, Master. Warnings: 2 in
  MosaicExplosion (pre-existing exponent-threshold), 0 elsewhere.
  Canonical axioms: nodup_map_inj [propext, Quot.sound],
  nodup_flatMap_disjoint [propext, Quot.sound],
  sum_const_range [propext].
- `tools/test_check_organization.py`: all tests passed (11/11).
- `python3 -m unittest tools.test_publish_corrections`: 17 tests OK.
- Adversarial (scratch copy, live tree restored and re-verified
  2704/57/27 exit 0, scratch removed): scratch baseline 57/27
  exit 0; +one true duplicate of sum_const_range -> extra 58 vs
  57, groups 41, exit 1, both FAIL lines; +namespace-distinct
  same-text pair (ScratchAlpha.score vs ScratchBeta.score) ->
  unchanged 57/27, exit 0.

## Incidents disclosed

- The block-deletion script's doc-comment regex spanned from an
  earlier doc comment, deleting two extra items in
  DiverseGeneration.lean: `nodup_filter` (theorem) and
  `ExactlyOne` (def). Caught by theorem count (2703 vs expected
  2704) and by the DiverseGeneration compile failing on unknown
  `ExactlyOne`. Both restored verbatim; count back to exactly
  2704 and compile exit 0 zero sorryAx. No other file lost
  anything (per-file counts matched the intended deletions
  exactly after restoration).
- First compile attempt failed exit 2: `lean` not on PATH;
  used ~/.elan/bin/lean (4.36.0). No tree effect.
- FACTS.json / publish-evidence packet are now staler by these
  counts (already stale); refresh belongs to the publish gate.
  No publish attempted.

## Verdicts / limits / next queue

- DONE (routine): 4 duplicate groups repaid by canonical-home
  dedup, baseline 62/31 -> 57/27 at zero headroom, proof meaning
  and references preserved, ratchet proven to still bite.
- PARTIAL / unchanged limits: 57 extra copies and 27 full
  re-proof groups of counted debt remain, including deliberate
  witness-distinct pairs and item 1; exact-text floor, not
  semantic equivalence; renamed-definition duplicates still
  undetected. No headline, scoring, or model claim.
- Priority correction received during this round (Mohamed,
  2026-12-21 16:16): future rounds prioritize algorithm
  intelligence/generalization over speed, duplication, and
  governance unless those block algorithm work. This round was
  already assigned as the dedup tranche and was finished bounded;
  it does not set the next priority.
- Publish still parked 11/15 batches, 18/573 files missing, no
  publish attempted, freeze snapshot untouched. Copilot final
  review still owed, no route; not impersonated.
- Next queue: (1) algorithm intelligence/generalization first
  (hypothesis discovery from real deviation traces, causal
  intervention/twins, unified any-data representation/adapters,
  misspecified + real-reply evidence; twin/hybrid successor
  pre-registration belongs here); (2) external-reproduction
  packet completion after publish; (3) Copilot final review when
  a route exists; (4) publish completion only with Mohamed
  pressing approval cards, then readback and CI. Dedup only if
  it blocks algorithm work. Never a competing publish.
