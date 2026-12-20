# K6b empirical test — 2026-12-20

Local only. No upload, no model/provider calls. One new script
(`runs/k6b_eprocess_calibration_20261220.py`) plus this report.
**No code edited**: the test proved no defect in `pcas_lc.rs` (see §4).

## 0. Criterion, ambiguity, and choice (frozen before running)

Criterion as written (`k1-k7-status-matrix-20261220.md`, K6b row):
"Kill if e-process null calibration shows Type-I inflation under the
actual adaptive generation procedure." Original
(`syndrome-witness-prior-art-20261219.md` §6 K6): metric is
"e-process calibration under simulated null with the *actual* adaptive
generation procedure"; kill/downgrade if "null calibration shows
Type-I inflation under adaptivity". The matrix named K6b the cheapest
remaining locally testable untested clause, noting it "needs the
adaptive procedure specified exactly enough to simulate".

Ambiguity, recorded in the script header before any run:

1. `pcas_lc.rs` implements **no e-process, no alpha, no null, and no
   sequential/optional-stopping rule**. It implements fixed-horizon
   confirmation: exactly the locked budget, exactly the derived seeds,
   confirm iff observed rate ≥ predeclared threshold; its module doc
   states the rule is "deliberately non-statistical" and "claims no
   significance level". Grep for `anytime|e-process|e-value|sequential`
   over `rust/README.md`, `rust/ARCHITECTURE.md`, `rust/CHANGELOG.md`,
   `rust/ROADMAP.md`, `rust/docs/`, and `pcas_lc.rs`: **0 hits**.
2. No in-repo caller wires `pcas_lc` to `adaptive.rs`, `diagnostic`, or
   `error_patterns` (grep outside `pcas_lc.rs`: only a mirrored copy in
   the K6d adversarial test and module listings), so there is no single
   implemented "actual adaptive generation procedure" for confirmation
   to simulate literally.
3. The criterion names no null value, alpha, horizon, e-factor, or
   numeric inflation bound. If the null boundary were the threshold
   itself (pattern rate just below 80%), the fixed 16/20 rule confirms
   with exact probability **0.62964826** at p = 0.80 by construction
   (computed in-script) — it is an effect-size decision rule, not a
   test of p ≥ threshold. That reading kills trivially even under iid
   data and is not adaptivity-specific, so it is reported as a
   refutation/control, not as the K6b verdict.

Choice, frozen before running and not moved after seeing results —
split adjudication, never merged:

- **(a) K6b-literal:** is there an implemented e-process claim to
  calibrate? If none exists, verdict is **untestable** (not survived),
  and no anytime-valid claim may be made.
- **(b) K6b-conditional calibration:** simulate the canonical e-process
  a user would bolt on, plus the implemented fixed rule, under a stated
  separated null, under iid generation and under adaptive generation
  that preserves the conditional null (prior-art objection 4's
  condition for validity).
- **(c) K6b-adaptive-targeting:** simulate adaptive generation that
  breaks the conditional null — next task targeted/escalated after the
  pattern is absent, raising its conditional probability, as in
  error-pattern targeting / adversarial escalation. Inflation there
  kills that interpretation: an iid-built e-process or fixed threshold
  must not be run over adaptively targeted confirmation tasks.

## 1. Prespecified simulation (script header is the frozen record)

- Null H0: conditional pattern probability p_t ≤ p0 = 0.50 given the
  past; boundary p_t = 0.50 simulated (worst case). The null is
  separated from the 80% threshold exactly as an experimenter choosing
  budget/threshold for power against a stated null would have to
  declare — `pcas_lc` itself declares no null.
- Nominal alpha = 0.05. E-process: likelihood-ratio factors for design
  alternative q = 0.80 vs p0 = 0.50 — factor 1.6 if pattern present,
  0.4 if absent; E_0 = 1; reject iff E_t ≥ 20 at any t ≤ Nmax = 100
  (peeking/optional stopping allowed). The factor is a valid
  conditional e-value iff p_t ≤ 0.50, since
  E[factor | past] = 0.4 + 1.2·p_t ≤ 1.
- Implemented fixed rule (unit-test configuration): n = 20, confirm iff
  successes ≥ 16 (8000 bp), evaluated on the first 20 trials of the
  same stream (paired). Exact Type-I at p0 = 0.50:
  **6196/1048576 = 0.00590897**.
- Arms, **20,000 replications each**, prespecified stream seeds:
  - **A iid null:** p_t = 0.50; seed 20261220.
  - **B1 adaptive, conditional null kept:** level in 0..20 starts at
    10, pattern present → level−1, absent → level+1 (clamped);
    p_t = 0.50 at every level; seed 20261221.
  - **B2 adaptive targeting, conditional null broken:** p_0 = 0.50;
    p_t = 0.80 if the previous trial was absent (targeted/escalated
    next task), else 0.50; seed 20261222.
  - **D descriptive power control:** p_t = 0.80 iid; seed 20261223.
    No verdict; refutes "the procedure never rejects".
- Inflation decision, frozen: an arm shows Type-I inflation iff the
  lower bound of the Wilson 95% CI for its rejection rate exceeds the
  nominal rate (0.05 for the e-process; 0.00590897 exact for the fixed
  rule).
- Controls: mean unstopped E_20/E_100 in arm A (expectation exactly 1
  at p_t = p0); exact fixed-rule confirm probability at p = 0.80.

## 2. Results (exact counts)

Run once, exactly as prespecified
(`python3 runs/k6b_eprocess_calibration_20261220.py`, exit 0).

| Arm | E-process rejects (nominal 0.05) | Fixed 16/20 confirms (nominal 0.00590897) |
|---|---|---|
| A iid null (seed 20261220) | **777/20000 = 3.885%**, Wilson 95% [3.6259%, 4.1618%] — not inflated | **113/20000 = 0.565%**, [0.4702%, 0.6788%] — not inflated |
| B1 adaptive, cond-null kept (seed 20261221) | **762/20000 = 3.810%**, [3.5534%, 4.0843%] — not inflated | **130/20000 = 0.650%**, [0.5477%, 0.7712%] — not inflated |
| B2 adaptive targeting (seed 20261222) | **3292/20000 = 16.460%**, [15.9525%, 16.9804%] — **inflated** (3.29× nominal) | **445/20000 = 2.225%**, [2.0296%, 2.4388%] — **inflated** (3.77× exact nominal) |
| D power p=0.80 (seed 20261223, descriptive) | 19985/20000 = 99.925%, median reject t = 13 | 12557/20000 = 62.785% (exact at p=0.80: 62.964826%) |

Controls/refutations:

- Mean unstopped E_20: arm A **1.039215**, arm B1 **1.015567**
  (expectation exactly 1) — consistent with valid conditional
  e-values. Mean E_100 (A: 0.006479; B1: 0.017021) is **not** a usable
  control: E_100 is extremely heavy-tailed (per-factor second moment
  1.36, so Var(E_100) is astronomically large), and a 20,000-replication
  sample mean sits far below the true mean 1 because the rare huge
  values are essentially never sampled. Reported, not hidden; no
  conclusion drawn from it.
- Arm D refutes "never rejects": at p = 0.80 the e-process rejected in
  19985/20000 by t ≤ 100, and the fixed rule's 12557/20000 matches its
  exact 62.964826% confirm probability at p = 0.80 within sampling
  noise. That same exact number is the boundary refutation of §0.3:
  read as a test of "rate ≥ 80%", the fixed rule confirms 62.96% of
  the time when the true rate is exactly 80% — it carries no alpha,
  as its own doc states.
- Adaptivity actually engaged in B1/B2: level visited the full
  [0, 20] range; B1's rejection counts (762 e-process, 130 fixed) are
  statistically indistinguishable from iid arm A (777, 113), as Ville /
  conditional-validity theory predicts when p_t ≤ p0 given the past.
- B2 inflation is not a small-sample artifact: Wilson lower bounds
  (15.95% e-process, 2.03% fixed) exceed nominals (5%, 0.59%) by wide
  margins at n = 20,000 per arm.

## 3. Verdict (strictly per the frozen split)

- **K6b-literal: UNTESTABLE.** There is no implemented e-process, alpha,
  null, or sequential rule in `pcas_lc.rs` or the docs (0 grep hits),
  and no caller wiring confirmation to an adaptive procedure. An
  unimplemented claim cannot survive calibration; equally, nothing
  implemented was shown inflated. **No anytime-valid / sequential
  claim may be stated for PCAS-LC** until an e-process with a declared
  null and conditional e-values actually exists in code. This matches
  prior-art objection 4's own fork: the implementation chose
  fixed-horizon confirmation with prespecified n and no peeking
  (exact budget and exact derived seed set are enforced), which is the
  sanctioned alternative to conditional e-values.
- **K6b-conditional calibration: SURVIVED this clause.** Under the
  stated separated null (p_t ≤ 0.50), neither iid generation
  (777/20000 = 3.885% vs nominal 5%) nor adaptive generation preserving
  the conditional null (762/20000 = 3.810%) inflated e-process Type-I;
  the implemented fixed rule likewise matched its exact nominal in
  both arms (113/20000 and 130/20000 vs exact 0.590897%). Adaptivity
  per se does not break calibration; breaking the conditional null
  does. Scope: one null, one design alternative (q = 0.80), one
  horizon (100), one adaptive policy, simulated Bernoulli outcomes —
  not real tasks or models.
- **K6b-adaptive-targeting: KILLED.** When the next confirmation task
  is targeted/escalated based on interim outcomes so that the
  conditional pattern probability rises to 0.80 after an absent trial,
  e-process Type-I inflated to 3292/20000 = 16.460% against nominal
  5%, and the fixed rule to 445/20000 = 2.225% against exact nominal
  0.590897%. Therefore: confirmation tasks must be drawn from the
  prespecified (bound-context) distribution, not adaptively targeted
  at the pattern using interim confirmation outcomes; discovery-style
  escalation/targeting and confirmation must stay separate, or genuine
  conditional e-values for the adaptive design must be constructed.
  The bound lock (`LockContext` v2) and exact derived seeds constrain
  seed/context substitution, but they do not by themselves prove the
  generator did not adapt per-trial task choice within the declared
  context — that remains an operator/protocol obligation, now with a
  measured price for violating it (≈3.3–3.8× Type-I at this targeting
  strength).

Net K6 status change: K6b moves from "untested" to
**untestable-literal / survived-conditional / killed-under-targeting**.
It does not resurrect any sequential claim, and K6a (replication/
shrinkage) remains untested; K6d-literal remains killed (pre-lock
grinding not prevented); K6c remains survived.

## 4. Code decision

No defect in `pcas_lc.rs` was proven: the module already declares the
threshold rule non-statistical with no significance level, enforces
exact budget and exact derived seeds (no optional stopping), and makes
no e-process/anytime claim anywhere in code or docs. The B2 inflation
occurs only under a use the protocol's prespecified-distribution
requirement excludes. Adding an e-process API would be a new feature
and a new claim, not a minimal fix, so **no code was edited**;
valid-input behavior and fingerprints are trivially unchanged and all
prior scores remain comparable. Recommended wording for the docs owner
(not edited here): wherever locked confirmation is described, state
that it is fixed-horizon only, carries no alpha/anytime validity, and
confirmation tasks must not be adaptively targeted from interim
outcomes (K6b B2: 16.460% vs 5% nominal).

## 5. Verification and limits

- `cargo test -p engine-complexity pcas_lc`: **13 passed, 0 failed**
  (197 filtered out in the library binary; 0 in each adversarial
  binary under this filter).
- Full `cargo test -p engine-complexity`: **226 passed, 0 failed,
  0 ignored** (210 library + 10 diversity adversarial + 6 shortcut-gate
  adversarial + 0 doc-tests), exit 0.
- Simulation is Bernoulli-level: it calibrates decision rules, not task
  generation or model behavior. The B2 targeting strength (p_t: 0.50 →
  0.80 after an absent trial) is a stated model of targeting, not a
  measured property of `diagnostic`/`error_patterns`; a weaker or
  stronger targeting rule would inflate less or more. One null
  (0.50), one q (0.80), one alpha (0.05), one horizon (100), 20,000
  replications per arm, seeds 20261220–20261223 prespecified in the
  script header before running.
- Nothing uploaded; no model/provider calls.
