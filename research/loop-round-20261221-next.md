# Mizan local loop round — 2026-12-21 next (queue items 1 + 3)

Checkpoint written as work proceeds; final numbers only from files /
test output rerun by this worker. No publish/push, freeze snapshot
untouched, no model/provider calls, no headline ruler/task/scoring
change, infer_kernel stays disabled behind kill gate, diagnostic
only. Copilot final review: owed (no route in this session; not
faked).

## Plan (from loop-round-20261221-1323.md queue)

1. Canonical-key row merging integrated into infer_kernel
   representatives (library), exactness vs uncompressed incl.
   tie-break + used-seed + cost/risk penalties, adversarial
   all-distinct overhead measured, twin-pair quadratic pair-count
   measured, 990->994 doc fix. Mandatory refutations.
3. Lean wiring: INDEX.md entries ConditionalIdentification +
   RowMerge, Master.lean composition if honest, count/build
   updates, full Lean 4.36.0 compile sweep exit 0 + axiom sweep
   zero sorryAx, exact counts from output.

## Findings before editing (read from files)

- Library compression today is feature-signature only
  (signature_eq/signature_hash/representatives in
  crates/engine-complexity/src/infer_kernel.rs); canonical key
  exists only in examples/row_merge_measure.rs.
- Doc comment says grammar over 44 atoms = 990; formula
  4 + 44 + 946 = 994. Fix owed.
- lean/: 56 .lean files; Master.lean imports 53, missing exactly
  ConditionalIdentification.lean and RowMerge.lean (plus itself).
  INDEX.md has no entry for either; its totals paragraph is stale
  (says 52 files / Master imports 51).
- Design hazards found by reading, to be handled/tested:
  (a) Twin pairs: keeping ONE representative per merged class can
      delete the only feasible pair (two same-class candidates in
      one twin group) or the optimal same-class pair. Integration
      must keep up to two lowest-id members per twin-scoped class.
  (b) Duplicate-atom order: signature_eq is multiset-based, so
      [(0,0.5),(0,0.9)] and [(0,0.9),(0,0.5)] merge today although
      feature() is first-wins and their rows genuinely differ.
      Canonical key (first-wins referenced loads) must NOT merge
      them; this also fixes that inexactness in the diagnostic
      selector. To be proven by test, disclosed as incident.
  (c) Permuted distinct atoms can change total-load summation
      bits (floating order), so canonical key is sufficient, not
      necessary: some ulp-equal signature duplicates stop merging.
      Exactness (same argmax) is preserved; class count can rise
      on such pools. To be tested/disclosed, not hidden.

## Results

(appended below as each item is verified)

## Item 1 result — canonical-key row merging INTEGRATED (library)

Changed: crates/engine-complexity/src/infer_kernel.rs (1492 ->
2037 lines incl. tests), new
crates/engine-complexity/examples/row_merge_library_measure.rs,
header note in examples/row_merge_measure.rs (its "signature"
scheme now measures the library canonical path), proof-map
entry/card for infer_kernel.rs (lean: InferKernel + RowMerge)
and new example entry/card. 990 -> 994 doc comment fixed, with
test grammar_44_atoms_is_994_hypotheses.

Design: `compress: true` now groups by canonical key (cost
bits, risk bits, total-load bits in feature order, first-wins
loads of hypothesis-referenced atoms) instead of feature
signature. Allocation-free hash + exact canonical_eq on bucket
hits. Representative = feasible lowest id; twin-scoped classes
keep TWO lowest ids (hazard (a) above) and twin tie-break is
now explicit by sorted pair ids (previously first-max-wins in
representative order, so pair identity under ties was order
dependent; score was exact). EPIG exactness holds when top-k
covers all classes; screened top-k remains exact only within
the screened set, as before.

Incident found+fixed (hazard (b)): previous multiset signature
merged [(0,0.5),(0,0.9)] with [(0,0.9),(0,0.5)] although
first-wins rows differ. Diagnostic selector only, kill gate
closed, no headline effect. Now tested not to merge.
Tradeoff disclosed (hazard (c)): permuted features with
different total-load summation bits, and saturation collisions,
do not merge (key sufficient, not necessary).

Tests (cargo test --release -p engine-complexity infer_kernel):
14 passed / 0 failed (7 pre-existing + 7 new). New exactness:
200/200 randomized trials (10 atoms/59 hyps, pool 120,
penalties lambda=0.3 mu=0.7, used seeds) identical chosen id +
score <1e-12 vs uncompressed; 20/20 at 44 atoms/994 hyps;
50/50 EPIG top-k-covering; 60/60 twin trials identical pair +
score. Refutations tested explicitly: near-identical 1e-9 no
merge; identical rows + different cost no merge (cheap wins);
different risk no merge; duplicate-order no merge;
permuted in-grammar no merge; saturation rows identical but
no merge; summation-order bits no merge; same key different
twin group no merge; all-distinct gains nothing (classes =
pool, below). Full crate: 246 + 10 + 6 = 262 passed / 0 failed.

Library measurement (row_merge_library_measure, median of
repeats, shared cell, exactness asserted every pool):
- adversarial all-distinct pool 5000: classes 5000/5000,
  merged 27.146 ms vs raw 25.876 ms = 0.95x (overhead ~5%).
- adversarial near-identical 1e-9 pool 2000: classes 2000/2000,
  10.485 vs 10.090 ms = 0.96x.
- sigdup 500 classes x25 pool 12500: 18.84x vs raw.
- row-collapse 500 signatures -> 3 classes pool 12500: 89.71x.
- 44 atoms/994 hyps pool 8000 -> 3 classes: 972.71x.
- Twin 45 groups x 4 patterns, copies 5/10/25 per pattern:
  pairs merged constant 1260 at every scale; pairs raw
  8550 / 35100 / 222750 (quadratic in copies); pair reduction
  6.8x / 27.9x / 176.8x; wall speedup 6.41x / 25.57x / 161.07x;
  chosen pair identical to uncompressed at 3/3 scales.
Verdict: integration exact under stated conditions; speedups
only where row classes << pool; adversarial overhead bounded
~5% measured on these pools (not a proof for all pools;
worst case feature lists with many referenced duplicates make
first-wins tracking quadratic in feature-list length, bounded
by distinct referenced atoms in the hash path).
Proof-map gate still FAILS on pre-existing items not owned
here: 4 unmapped sources (infer_kernel_robust_measure.rs,
infer_sim.rs, row_merge_measure.rs, infer_select.rs) and 3
stale hashes (bayes_select.rs, error_patterns.rs, lib.rs).
This round's two files pass their entries.

## Item 3 result — Lean wiring DONE

Changed: lean/INDEX.md (entries ConditionalIdentification 26
theorems + RowMerge 7 theorems in section C; totals/intro
recounted; stale AttackBounds "not imported" claim fixed),
lean/Master.lean (imports both files, 55/55 other modules;
new composition theorems
mizan_master_conditional_identification and
mizan_master_row_merge, each composing the positive result
with its refutations, premises visible), lean/build.sh
comment 51 -> 55 modules. lean/count.sh needed no change
(glob-based; it now passes: files 56, theorems 2710, lines
57255, print_axioms_lines 2412, tables match every family
file, exit 0).
Master standalone compile (Lean 4.36.0, LEAN_PATH=.olean-out):
exit 0; both new theorems depend only on standard axioms
(conditional: propext/Classical.choice/Quot.sound; row_merge:
propext/Quot.sound), zero sorryAx. First full build attempt
failed exit 1 at Master (implicit-argument mismatch in the
row_merge composition term, sorryAx in error-recovery output);
fixed in the composition term only, no theorem statement in
RowMerge/ConditionalIdentification touched. Full build.sh
sweep rerun for the final exact counts.

Full sweep final (research/loop-verify-lean-20261221.txt):
lean 4.36.0 pinned match; count.sh files 56 / theorems 2710 /
lines 57255 / print_axioms_lines 2412, tables match; build.sh
exit 0, ok lines 56/56, warnings 2 (both pre-existing
MosaicExplosion exponent-threshold notices), banner ALL
PROOFS COMPILED, ZERO sorryAx. Axiom sweep over the 56
.olean-out logs: sorryAx in 0/56 logs; printed lines 2412
(2170 depends-on + 242 no-axioms), every dependency set only
propext / Classical.choice / Quot.sound or none; no empirical
axiom in any printed dependency.

## Verdicts

- PROVEN (Lean, abstract): row merging by a score-factoring
  key with lowest-id representatives preserves max + optimal
  representative incl. tie-break (RowMerge 7 theorems, now
  composed in Master); five-condition conditional
  identification pin with necessity/refutations
  (ConditionalIdentification 26 theorems, now composed).
  Conditions explicit; hH remainder unproven premise.
- TESTED exact (Rust, not formalized): canonical key =>
  bit-identical rows and identical argmax/pair vs uncompressed
  in 200/200 + 20/20 + 50/50 + 60/60 randomized trials plus
  witness/refutation unit tests, 14/14 infer_kernel tests,
  262/262 crate tests.
- REFUTED / must-not-merge, each tested: near-identical 1e-9,
  identical rows with different cost or risk, duplicate-atom
  order swap, permuted in-grammar atoms, same key across twin
  groups; literal row hashing speedup (previous round);
  universal speedup (adversarial all-distinct 0.95x).
- PARTIAL: canonical key sufficient not necessary (saturation
  and summation-order-bit collisions unmerged); EPIG screened
  top-k exact only within screened set; speedup ratios
  pool/machine dependent; proof-map gate still fails on 4
  pre-existing unmapped sources + 3 stale hashes outside this
  round; docs/FACTS.json and publish packet counts now stale
  from this round's edits (refresh owed at publish gate, not
  done here); Copilot final review owed, no route, not faked.
- infer_kernel remains disabled behind kill gate, diagnostic
  only; kill criterion 1 still unmet (previous round). No
  headline ruler/task/scoring change; no model calls; publish
  untouched (parked 11/15, 18/573 missing).

## Next queue

1. Robustness successor (pre-registered, fresh seeds,
   splitmix64 seed mixing): predictive-only averaging /
   grammar+twins predictive mixing vs kill criterion 1.
2. Difficulty-calibration / external-reproduction packet
   (third-party runnable, no model calls).
3. Proof-map debt: classify 4 unmapped sources, reclassify 3
   stale hashes, so the gate passes again; refresh FACTS /
   publish evidence packet only at the publish gate.
4. Copilot final review of infer-kernel + row-merge +
   conditional-identification rounds when a route exists.
5. Publish completion only with Mohamed pressing approval
   cards: remaining 18/573 files, readback, CI. Never a
   competing publish; freeze snapshot untouched.
