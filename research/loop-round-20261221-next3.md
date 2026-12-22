# Mizan local loop round — 2026-12-21 next3 (queue item 1)

Status: PRE-REGISTRATION below written BEFORE any code for the
new variants was written and before any run of them. Results are
appended after; the pre-registration is not edited afterwards
except a dated freeze note written after tuning and before the
final run. No publish/push, freeze snapshot
(~/workspace/mizan-publish-freeze-src) untouched, no
model/provider calls, no headline ruler/task/scoring change,
infer_kernel stays DISABLED behind its kill gate, diagnostic
only. Copilot final review: owed (no route in this session;
not faked). Durable outputs only.

## Why this design (from prior rounds, read this round)

- Law-ensemble posterior averaging was REFUTED on fresh seeds
  (research/infer-kernel-robust-20261221.md): pooled misspec
  held-out log-loss 0.5548 vs single-only 0.5393, per-law wins
  0/4, matched exact 449/1000 vs grammar 498/1000. Mechanism:
  members disagree about which program, averaged posterior
  dilutes p(truth) below the 0.5 exact threshold.
- Twin pairs had the best pooled misspec log-loss in that suite
  (0.5297 vs single 0.5393, grammar 0.5396) at matched-exact
  cost 265/1000. Twins also probe longer before stopping
  (mean probes capped ~13.3-15.1 misspec vs grammar ~11.2-14.2),
  so part of the twin predictive advantage may simply be more
  probes before the early stop, not pair structure. That is a
  hypothesis to test, not a fact.
- Seed caveat verified last round: per-trial seeds differing
  only in low bits make the first uniform nearly identical
  within a (law, truth) cell. Queued fix: splitmix64 mixing
  of the trial seed. It WAS part of the queued design
  (loop-round-20261221-next.md and -next2.md next queue item 1:
  "predictive-only averaging / grammar+twins predictive mixing
  vs kill criterion 1", "splitmix64 seed mixing"), so it is
  included here for every strategy, baselines included, paired
  streams preserved.

## Hypothesis

Keeping selection, stopping-for-exact, and exact location on
the base grammar posterior (so no posterior dilution), while
changing ONLY the held-out predictive, can beat single-only
on misspecified held-out log-loss (kill criterion 1) without
the matched-exact cost that refuted posterior averaging.
Sub-hypotheses per variant below; each is falsifiable by the
frozen thresholds.

## Variants (frozen structure; choice among them by tuning rule)

All variants: grammar EIG selection via library select_kernel
(except D's first phase), base grammar posterior for exact
location (argmax label = truth and p >= 0.5, ever-located
within budget counts, as before), budget 16 probes, same pool
(sim_candidates, 212), same 5 truths, same 5 laws (matched,
misspec_exp135, misspec_step, misspec_saturating,
misspec_cliff) and same 45-candidate held-out reference as the
refuted ensemble suite, so old vs new is comparable in design
(seeds and seed mixing differ, stated).

- A pred_law_avg_stop: predictive = prequentially weighted,
  floored average over the same 5 law members as the refuted
  ensemble (beta 0.5, floor 0.10), members updated on the same
  probes; predictive taken at the base posterior's stopping
  point. Exact/stopping from base posterior only. Tests
  whether predictive-only law averaging helps once dilution
  of exact location is removed. (Prior evidence predicts it
  may still hurt log-loss; that is the point of testing it
  isolated.)
- B pred_grammar_full_budget: predictive = base grammar
  predictive after probing to the full budget 16 even after
  exact location is first reached (exact = ever-located,
  found_at recorded; probe count for predictive = 16).
  Tests the "early stopping starves the predictive"
  hypothesis. Budget cap is unchanged; baselines stop early
  by their own rule, so this is a strategy comparison under
  the same cap, disclosed.
- C pred_mix_grammar_single_full: predictive = 0.5 * grammar
  predictive + 0.5 * single-only posterior predictive, both
  posteriors updated on the SAME grammar-chosen probes to
  full budget. (Literal grammar+twins two-stream predictive
  mixing would spend 2x probes and is excluded as unfair;
  twin structure enters via D instead. Grammar+single mixing
  on one stream is the fair predictive-mixing analogue:
  single-only was the log-loss baseline to beat.)
- D hybrid_twin_grammar_full: first 4 twin pairs (8 probes,
  library select_twin_pair), then grammar EIG for probes
  9-16; exact = ever-located on the base posterior;
  predictive = base grammar predictive at full budget.
  Tests whether twin probe structure itself (not just more
  probes) carries the twin log-loss advantage, while grammar
  finishing recovers exact location.

Baselines, same seeds/streams/budget: single_only_greedy,
grammar_greedy, grammar_twin_pairs (all replicated from the
previous suite, library posterior/selectors unchanged).

Implementation: one new example file
crates/engine-complexity/examples/infer_kernel_pred_measure.rs
using only the public infer_kernel API; library unchanged.
Variants A/B/C share one probe stream per trial (selection
depends only on the base posterior), computed in one pass;
D is a separate stream. This sharing is exact, not an
approximation, because none of A/B/C's predictive rules feed
back into selection or stopping.

## Seeds (fresh, disjoint from all prior runs)

Prior seed bases: v3 0xC0FFEE, ensemble tuning 0x7A11CE,
ensemble final 0xF1A15EED. New bases, checked by grep to be
unused in the tree before this round:
- tuning: 0xA11CE2026
- final: 0xF17A12026
- adversarial: 0xAD20261221
Per-trial seed = splitmix64(base ^ law_index<<48 ^
truth_index<<32 ^ trial ^ 0x9E3779B9), then xorshift64 stream
as before. Same stream seed for every strategy in a trial
(paired comparison). Bases are distinct from every prior base
and the mixing function differs from the prior scheme, so no
trial stream repeats a prior run. No seed grinding: bases are
fixed here before any run; if the frozen variant fails, it
fails.

## Sample sizes and stopping rule

- Tuning: 80 trials/type = 400 trials/law/strategy, all 5
  laws, baselines + A/B/C/D.
- Final: 200 trials/type = 1000 trials/law/strategy, all 5
  laws, baselines + frozen variant only. Timing clause: if
  tuning wall time extrapolates final beyond ~25 minutes,
  final trials/type may be reduced uniformly (minimum 100)
  before the final run, on timing only, recorded in the
  freeze note. No other change.
- Adversarial: 100 trials/type = 500 trials/law/strategy on
  adversarial seeds, baselines single/grammar + frozen
  variant, laws below. Run after final, never used for
  tuning or choice.

## Choice rule (frozen)

Among A/B/C/D whose tuning matched exact >= grammar tuning
matched exact minus 3% relative AND > single-only tuning
matched exact, pick lowest tuning pooled misspec log-loss
(mean over 4 misspec laws, equal trials). If none satisfies
the matched constraint, pick lowest pooled misspec log-loss
among variants with matched exact above single-only; if still
none, pick B. Frozen variant recorded in a dated freeze note
before final seeds run. Final seeds never used for tuning.
Any later exploratory run labelled exploratory, separate seeds.

Note, disclosed in advance: B and C exact location equals
grammar ever-located by construction (same selection, same
base posterior, exact = ever-located), so their matched-exact
clause is structural, not evidence. A likewise. Only D's
exact is a genuine measurement. The log-loss clauses are the
real test for A/B/C.

## Kill criterion 1 thresholds (frozen, exact)

The frozen variant PASSES this round's test iff on final seeds
ALL of:
1. pooled misspec held-out log-loss strictly below
   single_only_greedy pooled value (same seeds);
2. per-law misspec log-loss beats single-only on at least
   3 of 4 misspec laws (all per-law values reported);
3. matched exact >= grammar matched exact minus 3% relative
   AND strictly above single-only matched exact.
Any clause failing = failure/refutation of the variant as
specified, reported as such. Even full success does NOT open
the kill gate: criterion 1 also names v2 (infer_select), not
in this suite, and criteria 2-3 (real-model arm,
leave-one-branch-out) remain untested. infer_kernel stays
disabled/diagnostic only regardless of outcome.

## Refutation / counterexample stated in advance

- A: mixture predictive <= best member predictive pointwise,
  and the refuted ensemble's predictive was already worse
  than single-only on every misspec law; removing dilution
  fixes exact, not necessarily log-loss. A may refute
  predictive-only law averaging cleanly.
- B: under misspecification, more probes concentrate the
  posterior on a wrong program; full-budget predictive can
  be MORE overconfident-wrong than at-stop predictive,
  especially misspec_cliff / exp135 where grammar exact is
  high but the law is wrong. If B loses pooled, "early
  stopping starves the predictive" is refuted as the twin
  mechanism.
- C: single-only posterior on grammar-chosen probes is not
  the single-only strategy; its predictive may be worse than
  both parents on laws where grammar probes are uninformative
  for single hypotheses. 50/50 mixing can also flatten a
  correct sharp predictive under matched/cliff.
- D: twin pairs spend 8 probes on pair structure; if twin
  advantage was only probe count, D <= B on log-loss and
  D exact may stay below grammar (twin exact cost was
  265/1000 matched). D vs B is the discriminating comparison.

## Adversarial attack (pre-registered, after final)

Two heavier / different-family misspecifications, frozen
variant vs single/grammar, adversarial seeds above,
100 trials/type:
- misspec_heavy_profile: strict sigmoid(2.0*(0.30-load)),
  profile [0.05,0.05,0.10,0.70,0.10] (capacity shifted down,
  failure mass concentrated on one outcome).
- misspec_permuted_labels: misspec_exp135 true row with
  outcome probabilities 1 and 4 swapped (label permutation
  the model family cannot represent).
Conclusion "survives" iff frozen variant pooled adversarial
log-loss (mean of the 2 laws) is strictly below single-only
pooled adversarial log-loss; per-law values reported either
way. Adversarial failure does not retroactively change the
final-seed verdict; it bounds its generality and is reported
as such.

## Limits

Synthetic only: grammar-generated truths, invented laws,
abstract loads; no real-model evidence, no headline claim.
Wall times reported from run output. Proof-map: new example
file needs a proof-map entry/card or the gate fails; that
bookkeeping is part of this round, empirical-only, no theorem
claim. Lean duplicate review (check_organization exit 1,
110 vs 106, 68 vs 66) only if item 1 fully verified with time
remaining; baseline never raised silently.

## Freeze note (written after tuning, before final run)

Tuning command: `cargo run --release -p engine-complexity
--example infer_kernel_pred_measure -- tune 80` (seed
0xa11ce2026, splitmix64 mixing, 80 trials/type, exit 0,
total wall 183.3 s; full output
research/loop-next3-tune-20261221.txt).
Self-checks in output: member0_row_max_diff_vs_library=
0.000e0; splitmix first-uniform range in cell (law0,truth0)
over 200 trials 0.0097..0.9964 (prior low-bit scheme:
identical within 1.3e-8).

Tuning headline (exact / pooled misspec log-loss):
single 145/400 matched, pooled 409/1600, 0.5385;
grammar 199/400, 585/1600, 0.5396;
twins 111/400, 446/1600, 0.5285;
A law-avg 199/400, 585/1600, 0.5643;
B full-budget 199/400, 585/1600, 0.5318;
C mix 199/400, 585/1600, 0.5434;
D hybrid 192/400, 631/1600, 0.5262.

Choice rule applied exactly: grammar matched 199 minus 3%
relative = 193.03. A/B/C (199) satisfy matched constraint
and exceed single (145); D (192) does NOT satisfy it,
despite the lowest pooled log-loss, so D is excluded by the
frozen rule. Among A/B/C lowest pooled misspec log-loss is
**B pred_grammar_full_budget, 0.5318**. B frozen in code
(FROZEN = Variant::B; comment updated, no behavior change).
Honest reading at tuning: A refuted again in isolation
(0.5643, worse than single 0.5385 and grammar 0.5396);
C worse than single (0.5434); B beats single pooled at
tuning (0.5318 vs 0.5385) driven mostly by cliff
(0.2268 vs single 0.2723) while losing exp135
(0.6128 vs 0.5997) and step (0.5302 vs 0.5251) and
saturating (0.7573 vs 0.7570) per-law at tuning — so clause 2
(>=3/4 per-law) is already doubtful; final run decides.
Timing: tuning 183.3 s at 80/type with 7 slots; final has
4 slots at 200/type, extrapolates well under 25 min, final
stays 200/type.

## Results

(appended after runs; exact output pasted from run files)

## Final results (fresh seeds, frozen B) — VERDICT: FAIL clause 2

Command: `cargo run --release -p engine-complexity --example
infer_kernel_pred_measure -- final 200` (seed 0xf17a12026,
splitmix64, 200 trials/type = 1000/law/strategy, exit 0,
total wall 310.7 s; full output
research/loop-next3-final-20261221.txt). Self-checks:
member0 diff 0.000e0; splitmix first-uniform range
0.0019..0.9919.

Exact / held-out log-loss, final seeds:
- matched: single 360/1000, 0.4290; grammar 495/1000,
  0.4151; twins 275/1000, 0.4195; B 495/1000, 0.4049.
- misspec_exp135: single 192/1000, 0.6017; grammar
  258/1000, 0.6110; twins 246/1000, 0.5958; B 258/1000,
  0.6106.
- misspec_step: single 293/1000, 0.5265; grammar 407/1000,
  0.5308; twins 204/1000, 0.5178; B 407/1000, 0.5286.
- misspec_saturating: single 176/1000, 0.7574; grammar
  268/1000, 0.7583; twins 253/1000, 0.7564; B 268/1000,
  0.7581.
- misspec_cliff: single 386/1000, 0.2712; grammar
  571/1000, 0.2554; twins 371/1000, 0.2441; B 571/1000,
  0.2263.
- pooled misspec: single 1047/4000, 0.5392; grammar
  1504/4000, 0.5389; twins 1074/4000, 0.5285;
  B 1504/4000, 0.5309.

Criterion adjudication (pre-registered):
1. Pooled: B 0.5309 < single 0.5392. PASS.
2. Per-law vs single: exp135 0.6106 vs 0.6017 lose;
   step 0.5286 vs 0.5265 lose; saturating 0.7581 vs
   0.7574 lose; cliff 0.2263 vs 0.2712 win. Wins 1/4,
   needed >=3/4. FAIL.
3. Matched exact B 495/1000 = grammar 495/1000 (structural,
   same stream, disclosed in pre-registration), > single
   360/1000. PASS but not evidence.

Verdict: FAIL. Kill criterion 1 remains unmet; infer_kernel
stays DISABLED/diagnostic only. Old vs new: refuted law
ensemble pooled 0.5548 vs single 0.5393 (0/4 per-law);
B pooled 0.5309 vs single 0.5392 (1/4 per-law) — pooled
improvement is real on these seeds but is carried by cliff
alone (-0.0449) against three small losses
(+0.0089/+0.0021/+0.0007). "Early stopping starves the
predictive" is therefore only partly supported: full budget
helps where the law is sharper than the model (cliff,
matched 0.4049 vs grammar-at-stop 0.4151) and hurts
slightly where extra probes concentrate a wrong program
(exp135/step/saturating, B vs grammar-at-stop:
0.6106 vs 0.6110, 0.5286 vs 0.5308, 0.7581 vs 0.7583 —
full budget still beats grammar-at-stop on every law, but
not single-only). Twins again best pooled (0.5285) and best
per-law on exp135/step/cliff; D hybrid at tuning had best
pooled (0.5262) and best misspec exact (631/1600) but was
excluded by the frozen matched constraint (192 < 193.03).
A successor centred on twin/hybrid probe structure with a
matched-exact recovery mechanism needs its own
pre-registration and fresh seeds; none was run here.
Tuning refutations also stand: A law-average predictive
0.5643 pooled (worse than single 0.5385) refutes
predictive-only law averaging in isolation; C mix 0.5434
refutes 50/50 grammar+single predictive mixing as specified.

## Adversarial results — conclusion does NOT survive

Command: `-- adv 100` (seed 0xad20261221, 100/type =
500/law, exit 0, wall 15.7 s; research/
loop-next3-adv-20261221.txt).
- misspec_heavy_profile: single 60/500, 1.5021; grammar
  131/500, 1.5117; B 131/500, 1.5176 (B loses).
- misspec_permuted_labels: single 103/500, 0.5845; grammar
  174/500, 0.5753; B 174/500, 0.5718 (B wins).
- pooled adversarial: single 163/1000, 1.0433; grammar
  305/1000, 1.0435; B 305/1000, 1.0447.
Pre-registered survival test (B pooled < single pooled):
FAIL (1.0447 > 1.0433). Under heavier misspecification
full-budget probing concentrates the wrong program further;
the pooled final-seed gain does not generalize across law
families. This bounds, and does not retroactively change,
the final verdict (already FAIL on clause 2).

## Gates run by this worker

- cargo build example: exit 0, no warnings after removing
  an unreachable-pattern warning (incident: an intermediate
  edit removed the wrong wildcard arm, build exit 101,
  fixed before any run; no results affected).
- cargo fmt --check -p engine-complexity: exit 0.
- cargo test --release -p engine-complexity: exit 0,
  246 + 10 + 6 + 0 = 262 passed / 0 failed
  (research/loop-next3-tests-20261221.txt).
- Proof-map: new example classified empirical-only (lean []),
  card generated; gate before exit 1 (mapped 85 actual 86,
  unmapped exactly the new file), after exit 0: segments 86,
  direct 6 / partial 42 / empirical 28 / interface 10,
  116,039 lines, 3,118 functions, 710 tests, large 26.
  proof-map/README counts refreshed from gate output.
- Lean touched only in duplicate review below:
  ConditionalIdentification + Master standalone compile
  (Lean 4.36.0) exit 0 each, sorryAx 0 in both logs;
  lean/count.sh exit 0 (56 files, 2710 theorems, 57260
  lines, 2412 print-axioms lines, tables match).
  Full lean/build.sh sweep NOT rerun (only one statement
  strengthened in one file + Master recompiled against it);
  stated, not hidden.

## Lean duplicate review (queue item 2, done after item 1)

check_organization.py before: exit 1, extra copies 110 vs
baseline 106, full re-proof groups 68 vs 66. Identification
by recomputation: removing the five 2026-12-21 Lean files
(BayesSelect, InferKernel, ConditionalIdentification,
RowMerge, Master) from the count gives exactly 106/66, so
the +4/+2 came from four duplicate groups touching those
files, enumerated exactly:
1. BayesSelect.refute_greedy_not_batch_optimal vs
   InferKernel.refute_pair_greedy_not_batch_optimal — same
   Nat statement (10>9 ∧ 10+0<9+9), both full `decide`.
   JUSTIFIED, kept: standalone files with no imports by
   design; each file's named refutation (greedy vs pair-
   greedy horizon blindness) must stand alone. Removing one
   would delete a named refutation and break INDEX counts
   to satisfy a text counter.
2. CondIdn.necessity_shortcut_bound vs
   necessity_memorization_bound — identical statement
   (¬ShortcutMemBound x 0 0), witnesses s=10 vs m=10.
   REMOVED as duplicate by strengthening the memorization
   statement to isolate its half (shortcut half exact:
   -0≤x.s≤0 ∧ ¬(-0≤x.m≤0)); proof unchanged in structure,
   compiles exit 0, zero sorryAx, Master recompiles exit 0.
   This is a stronger theorem, not a deletion.
3./4. InferKernel.le_maxScore / maxScore_le_of_forall_le vs
   RowMerge copies — textually identical statements but
   over namespace-distinct definitions (InferKernel.maxScore
   vs RowMerge.maxScore), standalone no-import files.
   JUSTIFIED as checker false positives, kept: RowMerge
   proofs use its own maxScore; deleting breaks them.
After: extra copies 109 vs baseline 106, full groups 67 vs
66, check_organization still exit 1. Baseline NOT raised.
Remaining +3/+1 are the justified items 1, 3, 4 above; a
future checker improvement (namespace-qualify definitions
in statement hashing) would remove 3/4 from the count
honestly, and item 1 needs an explicit reviewed baseline
decision by Mohamed/coordinator, not a silent raise.

## Verdicts / limits / incidents / next queue

- REFUTED/FAIL: B vs kill criterion 1 clause 2 (1/4);
  A predictive law averaging; C predictive mixing;
  adversarial survival of B. Kill gate stays closed,
  infer_kernel disabled diagnostic-only, criteria 2-3 and
  v2 arm still untested.
- TESTED: splitmix64 seed mixing spreads first uniforms
  (ranges above vs 1.3e-8 before); full-budget predictive
  beats grammar-at-stop log-loss on 5/5 final laws and
  pooled single, but not per-law single; twins pooled best
  again (0.5285 final, 0.5285 tuning).
- PARTIAL: D hybrid promising at tuning only (excluded by
  frozen rule, never run on final seeds — claiming it works
  would be seed/rule grinding); check_organization exit 1
  with justified remainder; full Lean sweep not rerun;
  Copilot final review owed, no route, not faked.
- Limits: synthetic truths/laws only, no real-model claim,
  no headline ruler/task/scoring change, no model calls,
  publish parked 11/15 (18/573 missing), freeze snapshot
  untouched.
- Incidents: intermediate build exit 101 from a wrong
  wildcard-arm removal, fixed pre-run, disclosed above.
  No other incident; no seed grinding (bases fixed in
  pre-registration, each used once per mode).
- Next queue: (1) twin/hybrid-centred successor
  pre-registration (matched-exact recovery + per-law
  clause as primary, fresh seeds) or explicitly park
  infer_kernel robustness and move to external
  reproduction; (2) external-reproduction packet completion
  after publish + checker namespace-qualification for
  duplicate counting; (3) Copilot final review when a route
  exists; (4) publish completion only with Mohamed pressing
  approval cards: remaining 18/573, readback, CI, FACTS
  refresh. Never a competing publish.
