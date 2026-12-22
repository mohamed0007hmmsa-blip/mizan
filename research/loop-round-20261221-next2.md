# Mizan local loop round — 2026-12-21 next2 (queue item 3 first)

Checkpoint written as work proceeds; final numbers only from files /
test output rerun by this worker. No publish/push, freeze snapshot
untouched, no model/provider calls, no headline ruler/task/scoring
change, infer_kernel stays disabled behind kill gate, diagnostic
only. Copilot final review: owed (no route in this session; not
faked).

## Plan

Queue item 3 (proof-map debt) first: classify 4 unmapped sources
(infer_kernel_robust_measure.rs, infer_sim.rs, row_merge_measure.rs,
infer_select.rs), reclassify 3 stale hashes (bayes_select.rs,
error_patterns.rs, lib.rs), rerun the gate itself, run affected
crate tests. Then, only if clean with time remaining, start queue
item 2 as a checkpointed partial.

## Verified before editing (rerun, not summary)

- `python3 tools/check_proof_map.py` exit 1: mapped=81 actual=85,
  unmapped exactly the 4 named sources, orphan=[]; stale hashes
  exactly bayes_select.rs, error_patterns.rs, lib.rs.
- Sizes read from files: robust_measure 970 lines, infer_sim 22,
  row_merge_measure 874, infer_select 1231, bayes_select 2115
  (card said 1427), error_patterns 2740 (card 2624), lib.rs 58
  (card 56).
- Refutation found by recounting every entry with the
  audit_claims.py fn regex: 4/81 entries disagree with their
  source on lines/functions/tests. Three are the known stale
  hashes. The fourth, infer_kernel.rs, has a MATCHING hash yet
  claims 38 functions vs 56 counted — the gate never checked
  lines/functions/tests against the source, so a wrong count
  passed. Fix: correct the count and teach the gate to verify
  lines/functions/tests per entry (programmed prevention).
- Lean coverage recount: 56 lean files, 55 referenced by entries
  or theory list; ConditionalIdentification.lean referenced by
  neither. It is theory layer (identification meaning, composed
  in Master.lean, owned by no Rust segment): add to
  theory_lean_files, never as a code proof.
- lib.rs header is stale as documentation: it enumerates modules
  but omits bayes_select/infer_kernel/infer_select and says
  "17 public modules" while the file declares 20 `pub mod`.
  Refreshing its hash without fixing the header would certify a
  false count; fix header text only (no behavior change).
- BayesSelect.lean section 8 explicitly models infer_select.rs
  v2 robust inference (contamination bounds, forgetting shrink
  + erasure refutation, calibration mixture normalization), and
  section 7 the kill gate / purpose separation infer_select
  reuses. So infer_select is partial-model on BayesSelect.lean,
  scoped to those abstract claims only.

## Classification decisions (each file read)

- infer_select.rs: partial-model, lean [BayesSelect.lean].
  Feature-conditional logistic rows, robust contamination/
  forgetting posterior, per-branch calibration grid fit,
  optional two-step lookahead, gated entry rejecting headline/
  locked confirmation. Gap: logistic rows/calibration/lookahead/
  simulation empirical, integer-model bounds only, clean
  held-out not passed (research/infer-select-20261221.md:
  clean_heldout=false, enabled=false), diagnostic only.
- infer_kernel_robust_measure.rs: empirical-only, lean [].
  Pre-registered misspecification-robustness measurement;
  5-law ensemble implemented in-example over public infer_kernel
  API, library unchanged. Gap: synthetic only; ensemble
  robustness refuted 2026-12-21 (misspec held-out log-loss
  0.5548 vs single 0.5393, per-law wins 0/4, matched exact
  449/1000 vs grammar 498/1000); no theorem claim for ensemble.
- infer_sim.rs: empirical-only, lean []. 22-line CLI printing
  simulate_strategies table (matched/misspecified/drift/
  out-of-model). Gap: matched scenario favours v2 by
  construction; synthetic table, not model evidence.
- row_merge_measure.rs: empirical-only, lean [] (consistent
  with row_merge_library_measure). In-example row-literal and
  row-canonical variants vs raw/library, exact chosen id +
  score asserted per pool. Gap: abstract merging theorem lives
  on infer_kernel card (RowMerge.lean); this harness, its EIG
  replica and wall timings are empirical/machine-dependent;
  header already notes signature scheme now measures library
  canonical path.
- bayes_select.rs: partial-model, lean [BayesSelect.lean]
  (level unchanged, capability/gap refreshed): now also
  intent-aware templates, strength-grid model averaging,
  optional-experimental diagnostic mode, forgetting discount,
  prequential calibration, intent-policy simulation. Still
  DISABLED by kill evidence; optional mode diagnostic-only,
  headline/locked-confirmation forbidden in every mode.
- error_patterns.rs: direct-model, lean [ErrorPatternAttack,
  MeasurementAnalysis] (level unchanged, refreshed): optional
  experimental bayes reorder of same fixed diagnostic probes,
  pattern laws, Bray-Curtis observable similarity, precise
  score. Gap: similarity/precise-score calibration empirical,
  observable behaviour only never mechanism, selector disabled
  by default.
- lib.rs (engine-complexity): interface-only, lean []
  (unchanged level; header module list/count fixed to 20).

## Results

(appended below as each item is verified)

## Item 3 result — proof-map debt DONE, gate passes

Changed: proof-map/proof-map.json (4 new entries, 3 refreshed,
infer_kernel functions 38->56, ConditionalIdentification.lean
added to theory_lean_files 22->23, snapshot 2026-12-21),
7 regenerated/new cards under crates/engine-complexity/proof/
(infer_select, infer_kernel_robust_measure, infer_sim,
row_merge_measure new; bayes_select, error_patterns, lib,
infer_kernel regenerated), tools/check_proof_map.py (gate now
recomputes lines/functions/tests per entry and fails on drift),
crates/engine-complexity/src/lib.rs header only (module list
completed, 17->20 public modules; no behavior change),
proof-map/README.md counts refreshed from computed values
(56 lean files; 85 rust files, 115,054 lines, 3,092 functions,
710 inline tests; level table direct 6/10,344, partial
42/83,982, empirical 27/20,273, interface 10/455; theory 23).

Gate rerun by this worker: before exit 1 (mapped=81 actual=85,
4 unmapped, 3 stale hashes); after --write-cards exit 0 and
plain gate exit 0: segments 85, levels direct-model=6,
partial-model=42, empirical-only=27, interface-only=10,
rust lines mapped 115,054, functions 3,092, inline tests 710,
large >=1500 lines 26, "PROOF MAP OK: every Rust segment has
one adjacent card; no executable-proof claim".

Refutations run: (1) recount of all 81 old entries found
4/81 count mismatches incl. hash-matching infer_kernel
38 vs 56 functions — gate blind spot, now closed; (2) tamper
test: setting infer_kernel functions back to 38 makes the new
gate exit 1 naming card vs source, restored exit 0;
(3) lean reference recount: 55/56 referenced before,
ConditionalIdentification.lean unreferenced, now theory layer
23 files, 56/56 referenced, 0 missing refs; (4) lib.rs header
claimed 17 modules vs 20 declared — fixed before rehashing.
Classification refutations kept on cards: ensemble robustness
refuted numbers on robust_measure card; infer_select clean
held-out false; matched simulation favours v2 by construction;
canonical key sufficient not necessary; similarity observable
only. No proof claimed where none exists: 3 of 4 new entries
empirical-only with lean [], infer_select partial-model scoped
to BayesSelect sections 7-8 abstract claims.

Tests rerun: cargo test --release -p engine-complexity exit 0,
246 + 10 + 6 + 0 = 262 passed / 0 failed; cargo fmt --check
-p engine-complexity exit 0. Incident: first cargo invocation
failed exit 127 (cargo not on PATH in this shell); rerun with
~/.cargo/bin on PATH, disclosed, no code effect.
check_organization.py exit 1, pre-existing and not caused by
this round (no Lean file touched): exact duplicate extra
copies 110 vs baseline 106, full re-proof groups 68 vs
baseline 66; rust files 85, lines 115,054, large 26 agree with
the gate. Baseline NOT raised here; duplicate review owed.

## Item 2 started — PARTIAL checkpoint only

research/external-reproduction-packet-20261221.md: outsider
commands with expected counts (build, proof-map gate, Lean
build/count, independent reproduction, difficulty calibration,
seal verify-manifest with corrected --manifest argument),
explicit blockers (no named published commit, publish parked
11/15 with 18/573 missing; no external seal anchor; 12
historical semantic tasks + historical extension ideals
non-regenerable; provider identity taken from rows; difficulty
proposal-only small-n; check_organization failure above), and
ordered completion steps. The two harnesses were NOT rerun
end-to-end this round; their numbers are cited from saved
reports and labelled as such. Not a third-party reproduction.

## Verdicts

- PROVEN (unchanged, no new Lean this round): BayesSelect
  sections 7-8 abstract kill-gate/purpose/robust-inference
  bounds now correctly mapped to infer_select; RowMerge/
  InferKernel as before. hH still unproven premise.
- TESTED: proof-map gate exit 0 at 85/85 segments with count
  verification; tamper refutation exit 1 then restored exit 0;
  engine-complexity 262/262, fmt exit 0.
- REFUTED: "gate passing implies card counts are true"
  (infer_kernel 38 vs 56 passed before); lib.rs "17 public
  modules" (20 declared); ensemble robustness and clean
  held-out for infer_select remain refuted/not passed on cards.
- PARTIAL: external-reproduction packet checkpoint only;
  check_organization duplicate-baseline failure open;
  FACTS.json/publish packet still stale, refresh at publish
  gate; Copilot final review owed, no route, not faked.
- infer_kernel disabled behind kill gate, diagnostic only;
  kill criterion 1 unmet. No headline ruler/task/scoring
  change; no model calls; publish untouched (parked 11/15,
  18/573 missing, freeze snapshot untouched).

## Next queue

1. Robustness successor (pre-registered, fresh seeds,
   splitmix64 seed mixing): predictive-only averaging /
   grammar+twins predictive mixing vs kill criterion 1.
2. External-reproduction packet completion: fresh-clone dry
   run after publish; review Lean duplicate baseline
   (110 vs 106, 68 vs 66) before any re-baseline.
3. Copilot final review of infer-kernel + row-merge +
   conditional-identification + proof-map rounds when a
   route exists.
4. Publish completion only with Mohamed pressing approval
   cards: remaining 18/573 files, readback, CI, FACTS/packet
   refresh at the gate. Never a competing publish.
