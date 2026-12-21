# Bayes-select wiring + calibration + kill gate — 2026-12-21

Local only, NOT published. These edits make
`research/publish-evidence-20261221.json` stale (expected; it
described the pre-wiring tree: check-only gate green, 549
files, remote seal 6a79f4a5c39b44439a3d06e6a0a8a184d8a57df2,
52 changed files unpublished). No model measurements or API
calls were run for this round.

## Verdict first

The selector is now WIRED into the diagnostic attack loop
behind an implemented kill gate, and it is DISABLED: the
predeclared kill conditions from `bayes-select-20261221.md`
were run and two of four empirical clauses FAILED. The loop
therefore keeps the fixed-offset probe order exactly.
Probabilities are NOT calibrated and must not be described
as calibrated. This is the gate working as designed, not a
wiring failure.

## What was wired (diagnostic-only separation)

- `crates/engine-complexity/src/bayes_select.rs`:
  `SelectionPurpose` (DiagnosticDiscovery / Headline /
  LockedConfirmation), `select_for_purpose` and
  `order_for_purpose` reject Headline and LockedConfirmation
  unconditionally (`ForbiddenPurpose`), reject diagnostic
  selection without passing kill-gate evidence
  (`SelectorKilled`), and reject a zero `Unknown` prior.
  Calibration harness (`prequential_calibration`,
  `base_rate_log_loss`), deterministic simulation harness
  (`simulate_template_matched`, `simulate_out_of_model`), and
  `KillGateEvidence::evaluate` implementing every predeclared
  clause as code (fail-closed on NaN / undersized evidence:
  sim trials < 300 or held-out n < 30 is a kill).
- `crates/engine-complexity/src/error_patterns.rs`:
  `adversary_next_round_bayes` builds hypotheses (no-weakness,
  form-execution, content-planning, one Weakness per systematic
  pattern, mandatory Unknown), replays non-provider
  observations (provider rows are never an outcome), and may
  only REORDER the fixed-offset targeted-probe plan — same
  probes, same seeds, same multiset. `adversary_next_round`
  now routes through it with no evidence, so current behaviour
  is byte-identical fixed-offset order. Headline ruler and
  locked confirmation (`pcas_lc`, prespecified fresh seeds)
  have no call path from the selector; adaptive discovery
  stays separate from standardized comparison. Selection
  probability is logged in the plan (1.0, deterministic argmax
  ordering) so adaptive-selection bias stays correctable.
- `tools/bayes_calibration_check.py` (+ test): held-out check
  on saved replies only.
- `lean/BayesSelect.lean`: 9 -> 13 theorems. New §7: kill gate
  is a conjunction (enabled implies held-out clause passed;
  enabled implies simulation bar passed), refutation that the
  measured 2026-12-21 evidence does not enable the gate, and
  purpose separation (headline/confirmation never allowed).
  Compiles standalone, exit 0, `#print axioms` for all 13:
  propext / Quot.sound / none — no `sorryAx`.

## Kill-condition results (exact counts)

Simulation is template-matched (true outcome distribution =
declared template row), which FAVOURS the selector; 5 true
types (no-weakness, form, content, weakness-alpha,
weakness-beta) x 400 trials = 2000 per budget, locate =
argmax = truth with posterior >= 0.5.

Clause 1 (simulation vs fixed rotation; bar >=15% fewer
probes to locate OR >=10pp accuracy): FAILED both budgets.
- Budget 20: DOBS 1946/2000 correct, fixed 1932/2000
  (+0.70pp); mean probes to locate (capped) reduction 10.21%.
- Budget 40: DOBS 1984/2000, fixed 1984/2000 (+0.00pp);
  probe reduction 11.60%.
- Per-type refutation inside the pass region: for
  content-planning the fixed rotation located FASTER than
  DOBS (budget 20: 5.162 vs 5.475 mean probes; budget 40:
  5.362 vs 5.610). Baseline beats the selector on that type.

Clause 2 (held-out log-loss vs base rate on saved replies):
FAILED decisively. Data: `runs/sol-all-branches-20261220.jsonl`,
325 rows = 108 scored wave-1 valid (9 branches x 12) + 109
provider-error rows excluded (never zero) + 108 unscored
duplicate replies. Outcome counts over 108: Strict 60,
FormOnly 3, ContentLow 8, ContentHigh 37, PatternMatch 0
(saved rows carry no pattern-match label — stated limit).
Stratified split train 54 / test 54 (first/last 6 per branch):
selector prequential test log-loss 1.578 vs base-rate 1.011,
gain -0.566 nats. One model, one battery, heterogeneous
branches under a single hypothesis set: this refutes the
templates as calibrated predictors for this use; it does not
prove no template set could calibrate. Sample is too small
and too narrow to calibrate on (n=108, 1 model, 0 observed
PatternMatch) — calibration would need per-branch/per-pattern
labelled outcomes across models, which do not exist on disk.

Clause 3 (Unknown rises under out-of-model weakness): MIXED.
- Other-heavy OOM [50,50,50,100,50,700] per-mille, 400 trials,
  budget 20: Unknown argmax 400/400, mean Unknown posterior
  0.9903 (prior 1/6) — passes.
- Refutation: form+pattern OOM [50,400,50,50,400,50]:
  Unknown argmax only 122/400, mean Unknown 0.2984 — named
  hypotheses absorb this out-of-model law. Unknown rise is
  NOT guaranteed for every OOM distribution.

Clause 4 (deviation-outcome ablation vs pass/fail-only):
PASSED decisively. Budget 20: deviation 1946/2000 vs
pass/fail 1587/2000 (+17.95pp). Budget 40: 1984/2000 vs
1713/2000 (+13.55pp). The deviation vector carries real
information; the weak part is probe ORDERING gain over an
already-strong fixed rotation, and template calibration.

Clause 5 (separation): PASSED by construction + tests —
headline/confirmation purposes rejected in code, selection
probability logged, confirmation never selected by selector,
enabled ordering is a permutation of the diagnostic plan.

## Further refutations run (all in tests)

- Adversarial prior (1e6 on no-weakness, true symmetry
  weakness): 3 PatternMatch outcomes do not overcome it;
  argmax stays wrong. Identification is prior-dependent.
- Zero Unknown prior: stays exactly 0 after updates and the
  wiring gate rejects it even with passing evidence.
- Distribution shift (10 PatternMatch, then 10 strict generic):
  posterior stays stale on the old weakness. No forgetting
  factor exists; a changing model breaks the static posterior.
- Misspecified likelihoods (Weakness/Unknown rows swapped):
  PatternMatch evidence crowns Unknown. EIG-optimal under
  wrong templates need not identify truth (Lean §6c already).
- Unknown dominance collapse: 30 Other outcomes concentrate
  Unknown > 0.9 and remaining EIG shrinks — correct behaviour
  for OOM, but it also means early Other-heavy noise can
  silence named-hypothesis discrimination.

## Gates

- bayes_select tests: 6/6 before -> 11/11 after (5 new:
  kill gate/separation, calibration harness, kill-condition
  simulation, Unknown OOM, adversarial refutations).
- error_patterns bayes plan test: 1/1 new (disabled by
  default = identical order; measured evidence killed;
  passing evidence = permutation only).
- Python calibration tests: 2/2.
- Lean BayesSelect: 13 theorems, exit 0, no sorryAx.
- cargo fmt --check: clean. cargo clippy -p engine-complexity
  --all-targets: clean (no warnings). Full workspace
  `cargo test --workspace`: 665 passed, 0 failed, 1 ignored
  (sum of per-suite `test result` lines in the run output;
  engine-complexity lib 222/222).

## What is NOT proven / not claimed

- Templates calibrated: REFUTED on the only saved held-out
  set available (gain -0.566 nats, n=54 test).
- Selector better than fixed-offset ordering: REFUTED at the
  predeclared bar in template-matched simulation (10.21% /
  11.60% probe reduction < 15%; accuracy +0.70pp / 0.00pp
  < 10pp), and fixed rotation is faster for content-planning.
- Unknown rise for arbitrary OOM laws: REFUTED (122/400).
- Rust<->Lean correspondence: tested, not proven.
- Anything about general capability: hH remains the named
  unproven premise; this is diagnostic probe ordering only.

## Next step (only if revisited)

Do not enable. A future attempt needs, in order: (1) labelled
per-pattern deviation outcomes saved across >=2 models so
templates can be fitted on train and judged on held-out
(clause 2 is currently unpassable with on-disk data);
(2) a candidate set where ordering actually matters (level /
intent variants with distinct likelihoods — current templates
ignore probe level, which is why fixed rotation is so strong);
(3) re-run all clauses at the same predeclared bars. Until
then the fixed-offset diagnostic order stands.
