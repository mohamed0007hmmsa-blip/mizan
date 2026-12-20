# K remaining model-call protocols — frozen prespecification, 2026-12-20

Local prespecification only. No upload, no model/provider calls, no code
edits were made for this document. **No clause below is tested by this
document.** It freezes runnable protocols for the 9 clauses that
`k1-k7-status-matrix-20261220.md` lists as still needing model calls:
K1b, K2b, K2c, K3a, K3b, K5b, K5c, K6a, K7b. (K4(ii) and K6b were
adjudicated locally after the matrix counts were first written; they are
not re-opened here. Their constraints are imported where stated.)

Threshold provenance: the matrix thresholds come from
`syndrome-witness-prior-art-20261219.md` §6, labelled there "illustrative
defaults to preregister". Where the matrix gives a number, this document
adopts it unchanged. Where it gives a direction without a number, or a
number without a decision rule, this document freezes a specific number
or rule and marks it **[frozen-here]**. After the first model call under
any protocol below, no threshold, arm, metric, taxonomy, seed rule, or
exclusion rule in that protocol may be moved; a change creates a new
protocol and the old run is reported as exploratory.

## الخلاصة بالعربي

- ده تجميد بروتوكولات بس، مش نتائج. التسع بنود لسه ما اتختبروش.
- كل بند له فرضية وحد قتل وحد نجاة وعدد مكالمات محسوب قبل أي تشغيل.
- مجموع المكالمات لو كل بروتوكول اتشغل لوحده: 8000 مكالمة بالظبط
  (بالسقف في K1b، ومن غير إعادة المحاولات بسبب أعطال المزود).
- لو البروتوكولات المتقاسمة اتشغلت مع بعض، المجموع 6880 مكالمة.
- مهام التأكيد ممنوع تتوجّه تكيفيًا بنتائج وسيطة، وده قيد K6b المقاس.
- ربط سياق القفل بيمنع التبديل بعد القفل، لكنه ما بيمنعش البحث
  قبل القفل؛ الباقي ده مذكور صراحة ومش متغطي.

## 0. Adversarial-audit amendments, 2026-12-20 (binding)

Audit: `k-protocols-audit-20261220.md`. 26 defects found, 21 fixed by
the amendments below (plus the in-place edits they reference), 5 open
design decisions. Where an amendment conflicts with later text, the
amendment wins. A protocol with an open defect affecting it is **not
runnable for a verdict** until that decision is recorded in this file
before its first call. No model call has been spent.

Fixed:

- **F1 (call totals).** §11 arithmetic re-summed and correct:
  standalone 8000, shared 6880, joint K5b+K5c 720. These exclude
  retries; the §1.3 +10% retry cap makes the true maxima 8800
  standalone / 7568 shared. Any budget statement must give both.
- **F2 (K1b target).** The 400 target counts *eligible* replies only:
  content-wrong and not form-only, empty, or refusal. Form-only is
  removed from the primary taxonomy denominator (label kept only for
  the separate form-only report). Collection stops only at a block
  boundary (blocks of 10 tasks/model, interleaved), cap 500/model.
  At a 40% eligible rate the expected total equals the 1400 cap
  (1000 collection + 400 next-task); the earlier "expected ≈ 1000 +
  400" wording must not be read as below-cap. Pooled verdict also
  requires ≥150 eligible replies per model, else inconclusive.
  Next tasks enter the next interleaved block, pass the prompt-hash
  registry, and are never compared across models.
- **F3 (appendix gate).** Predictor mapping tables and scores (K1b),
  adjudication rubric (K1b), r/chain/coupling parameter values and
  mid settings (K3a/K3b), pattern classifiers (K6a), profile distance
  definitions (K7b), exact wrapper text, grid-extraction parser,
  maximum output tokens, arm-order seed, and the two/four model
  identifiers as claimed by providers must be appended to this file
  and hashed before the first call of the affected protocol. Until
  then that protocol is prespecified in outline only, not runnable.
  A provider model-identifier change mid-run aborts the verdict
  (inconclusive), it is not silently pooled.
- **F4 (clustering / pooling).** Same tasks are shown to multiple
  models and arms, so pooled observations are not independent. All
  pooled CIs use a cluster bootstrap resampling base tasks (all
  models/arms for a task together; 10000 resamples, seed 20261220),
  except single-proportion Wilson CIs within one model × arm cell.
  The §2–§9 SE formulas are optimistic lower bounds under
  independence and are labelled as such; verdicts use the clustered
  intervals. Pooled estimands weight models equally, so unequal
  missingness cannot silently re-weight a model.
- **F5 (CI method frozen).** Paired proportion differences: Newcombe
  paired interval (not "McNemar/Newcombe" as a choice). K1b AUC
  difference, K3a slope, K6a shrinkage ratio: cluster bootstrap per
  F4 (K1b clusters by base task within model; K6a by task). K3b
  bootstrap resamples base tasks, not task × model rows.
- **F6 (empty/refusal/truncated).** Empty, refusal, and unparseable
  replies are a separate non-response category. They are **not**
  assigned a content error (content error = NA, excluded from
  content-error denominators) and are never described as
  wrong-content. For strict accuracy the primary denominator is
  attempted calls with non-response counted not-solved; a secondary
  denominator excluding non-responses is reported but never decides.
  A reply truncated by the output-token limit (`finish_reason =
  length` or provider equivalent) is provider/missing, not behaviour.
  Content error is defined only when reply dimensions equal the
  ideal's; otherwise content error = NA plus a form issue.
- **F7 (retries).** Retry attempts count against the +10% cap. If
  the cap binds, the protocol pauses and the verdict is inconclusive
  unless a complete-block partial analysis was prespecified in its
  section; grinding a failing provider is forbidden. Provider-error
  missingness stays separate from every score denominator except as
  stated in §1.3/F6.
- **F8 (interleaving blocks).** A block is the smallest
  stratum-balanced round-robin cycle over models × arms × strata
  for that protocol; block composition is recorded in the appendix
  (F3). Partial runs analyse complete blocks only, with exact
  denominators per model × arm; unequal denominators are named and
  equal model weighting (F4) applies.
- **F9 (seed derivation).** Stratum `s` excludes model and arm for
  paired/shared tasks (the same base task must reach every model/arm).
  The printed bases are namespaces only: actual candidate seeds are
  derived by a recorded hash of (protocol, stratum, i, private salt).
  The salt's hash is committed in a dated registry before the first
  call and the salt revealed after collection closes, so tasks cannot
  be pre-generated from this document while remaining reproducible
  afterwards. Seed ranges of different protocols therefore cannot
  collide arithmetically.
- **F10 (shared arms).** The cross-protocol prompt-reuse ban has one
  exception: arms shared under a joint design declared in the dated
  registry before the shared set's first call (§11). Verdicts sharing
  an arm are correlated and must be labelled as such; retrofitted
  sharing voids the second verdict (already stated in §11).
- **F11 (ablated-prompt correspondence).** For every ablated arm the
  printed prompt is parsed back and its shown values (checks, pins,
  givens, dimensions, symbol set) are verified against the internal
  task, in addition to the core-rendering check and leak scan in
  §1.1. A checks-only prompt whose printed checks do not match the
  ideal's checks, or a permuted prompt whose rules do not match the
  permuted ideal, rejects the candidate pre-call.
- **F12 (K5 arm F baseline).** Arm F is scored against the original
  unpunctured ideal for the 1/q comparison (member-of-q validity is
  secondary only; a model that enumerates the q members and picks one
  would score ~100% member-valid, so member validity cannot carry a
  1/q baseline). K5b alone never licenses a probe claim: a K5b
  survive without K5c surviving is labelled "declaration rate above
  baseline, discrimination unproven", because always declaring
  `UNDERDETERMINED` scores 100% on arm P.
- **F13 (K5c denominator).** The arm-U false-impossibility rate uses
  attempted calls as denominator; empty/unparseable first lines count
  in the denominator and in their own reported category, never as
  false claims and never excluded post hoc. The earlier "denominator
  stated both ways" wording is superseded for verdict purposes (both
  counts are still reported).
- **F14 (K3b coding / K3a sharing).** K3b coding is frozen: r in
  steps 0–3, chain and coupling as ±0.5, main effects primary,
  interactions descriptive only. A K3a verdict read off the K3b
  factorial is labelled "K3a-factorial" (chain/coupling varied, then
  covaried), a different estimand from standalone K3a (chain/coupling
  fixed); the two must not be pooled or interchanged.
- **F15 (K6a grinding).** Public randomness drawn after the lock is
  the default confirmation-seed source; the fixed-base fallback
  requires the F9 salt commitment made before discovery, and any
  fallback run states the pre-lock grinding residual verbatim and is
  never described as grinding-resistant. The choice is recorded in
  the lock, not after confirmation.
- **F16 (K7b baselines).** A magnitude-only profile (overall
  content-error rate per set) is computed on the same blocks; if it
  classifies within 10 pp of the exact-`e` profile, any survive is
  labelled "identity carried by error magnitude, not pattern".
  Set-B prompt hashes are committed in the dated registry before the
  first set-A call, not merely before set-A analysis.
- **F17 (K2 validity gate).** The floor/ceiling gate applies per
  model as well as pooled: if either model's full-arm strict accuracy
  is <10% or >95%, the pooled verdict is inconclusive (a pooled
  20–90% can hide one floored and one ceilinged model).
- **F18 (secondary arms).** K2b arm D and K2c arm C are descriptive
  only, with no kill/survive reading; their calls (400 each protocol)
  buy description, not verdicts, and must be justified as such in any
  budget request or dropped before the first call (dropping changes
  §11 totals and must be recorded pre-call).
- **F19 (correspondence abort).** The 1% mismatch rule's denominator
  is candidates attempted in that stratum; abort = untestable-as-
  specified. Candidate skip counts by reason are reported per stratum,
  because gate-based skipping can bias the issued distribution.
- **F20 (adjudication).** K1b adjudicators are blinded to predictor
  outputs, model identity, and arm; κ is computed on all eligible
  replies before third-adjudicator resolution.
- **F21 (TASK/SEED).** §1.1 stands and is extended: registry files,
  appendix hashes, and salt commitments are operator-side only and
  never enter a prompt, wrapper, or filename shown to a model.

Open design decisions (protocol not verdict-runnable until decided):

- **O1 (K2c vs uniqueness gate).** Arms E (no-rules) and C
  (rules-only) are underdetermined as stated, so they cannot carry a
  certificate-proven unique ideal. Options: (a) declare K2c a
  diagnostic ablation outside the measurement ruler, scored against
  the original ideal, never pooled into headline numbers (like the
  declared K5 class, but without an equivalence class); (b) drop K2c
  and lose the rules-load-bearing test; (c) redesign E/C to be unique
  (which changes the clause). Mohamed's hard uniqueness gate makes
  this his decision, not a wording fix.
- **O2 (K3 padding leakage).** Equalising prompt length with padding
  makes padding amount a signal of r level, and token length may
  still differ when character length matches. Options: (a)
  indistinguishable filler integrated into the rule text (generator
  work, needs its own leak test); (b) accept prompt length as a
  measured covariate and drop the "held constant" claim; (c) match
  length by construction across r (restrict to tasks whose natural
  lengths coincide, with selection bias stated).
- **O3 (K6a discovery budget).** 200 discovery tasks/model cannot
  fund 100 targeted + 100 control for each of 6 candidates, and
  targeted/control definitions per candidate are not yet specified
  enough to prove sharing covers it. Options: (a) raise the discovery
  cap (recompute §11 totals before any call); (b) cut the candidate
  list; (c) publish an exact shared allocation table proving 200
  suffices with stated denominators per candidate.
- **O4 (K5 pin-count signal).** A punctured prompt visibly has one
  fewer pin than its control; pin count itself may cue declaration.
  Options: (a) accept and state as a limitation on the probe claim;
  (b) add a matched irrelevant pin to punctured tasks / remove a
  redundant pin from controls (needs q-count re-verification);
  (c) vary pin counts across both arms so count is uninformative.
- **O5 (K7b inference).** 48 blocks from 4 models are correlated
  within model and share one A-profile per model, so the binomial CI
  in §9 understates uncertainty and cannot carry the verdict as
  written. Options: (a) more models; (b) more/larger B blocks with a
  model-level permutation verdict; (c) downgrade K7b to descriptive
  until (a) or (b) is funded. The §9 CI is descriptive only meanwhile.

## 1. Cross-cutting frozen rules (apply to every protocol)

These are part of each protocol; each protocol section restates the
parts that differ.

### 1.1 Task generation and issuance gates

- Families are named exactly as in the engine: `symmetry`, `tiling`,
  `pyramid`, `irregular`, `symmetry_tiling`, `symmetry_irregular`,
  `semantic`, `compositional`, plus the relational/dynamic mosaic
  generator. `semantic`/`compositional` are excluded from every primary
  analysis below **[frozen-here]**: their prompt format differs from the
  block families and the semantic skeleton is the narrowest measured
  (26/36 distinct masked skeletons in the matrix), so including them
  would confound family format with the clause under test. They may be
  run as a labelled secondary set only, never pooled into a verdict.
- Seed derivation, same shape for all protocols: each protocol has a
  frozen base (given per protocol). Within a stratum `s` (family × size
  × arm-cell), candidate seeds are `base + s*10000 + i` for
  `i = 0, 1, 2, …` in order. A candidate is issued only if it passes
  every gate below; skipped candidates and skip reasons are logged.
  Candidate window cap: 5000 per stratum **[frozen-here]**; if a stratum
  cannot fill its quota inside the window, the protocol aborts before
  any model call and is reported untestable-as-specified, not silently
  re-stratified.
- `strict_distinct=true` for every issued battery. Per the K4(ii)
  report, that guarantee is **within one battery only** (20/720
  cross-battery exact duplicates occurred despite it), so additionally:
  a prompt-hash registry is kept across all arms, splits, and protocols
  in this document. A candidate whose prompt hash already appears in
  the registry is skipped, except for the intentional paired reuse of
  the same task across arms/models inside one protocol. Cross-protocol
  prompt reuse is forbidden **[frozen-here]**.
- Uniqueness certificate gate: task and ideal are generated together;
  the certificate is re-proven at issuance (`verify_unique` or the
  family equivalent), and only certificate-proven unique ideals (or the
  one declared equivalence/acceptance class, K5 only) are issued.
  Uncertified candidates are rejected and reseeded before any call;
  rejection counts are reported. A uniqueness flag alone is not
  evidence.
- Prompt-to-rules correspondence check: an independent parser reads the
  printed core prompt back to a rule structure; it must equal the
  internal rule structure, and re-rendering must reproduce the prompt
  byte-for-byte. Any mismatch rejects the candidate pre-call. If
  mismatches exceed 1% of candidates in any stratum **[frozen-here]**,
  the protocol aborts pre-call: the generator, not the model, is then
  the finding. For ablated arms (K2, K5) the check applies to the core
  rendering before the frozen ablation transform, and the transform
  itself is verified per arm (e.g. no rule text leaks into a
  checks-only prompt; checks are neutralised in a punctured prompt).
- TASK id and SEED are engine-private bookkeeping. They never appear in
  any prompt, wrapper, filename shown to a model, or scoring requirement
  a model could be expected to derive. Reasoning/instruction texts that
  embed them are forbidden in issued prompts.

### 1.2 Fairness and call conditions

- Same tasks and same seeds for every model in a protocol. Arms that
  reuse a task (K2, K5) present it in separate stateless calls; arm
  order per task is randomised by a frozen order seed, and calls are
  interleaved round-robin across models × arms × strata in blocks, so
  a quota/outage stop leaves a comparable partial sample. Family-grouped
  order is forbidden.
- Maximum thinking: the highest reasoning effort the provider exposes,
  recorded per call. No tools, no internet, no browsing, no code
  execution for the tested model. One frozen minimal wrapper for all
  models/arms; no per-model prompt tuning. Provider defaults otherwise,
  recorded (model identifier as claimed by the provider, effort setting,
  temperature if exposed, timestamps). Results are model-as-reached-
  through-provider, never guaranteed raw-model performance.
- Muse in-agent replies, if collected at all, are a separate labelled
  arm with prior project knowledge; they never count toward a verdict
  denominator **[frozen-here]**.

### 1.3 Scoring, provider errors, empty replies

- Primary score where stated as strict: 1.0 iff the reply grid equals
  the unique ideal exactly (colour and symbol per cell, exact
  dimensions), else 0.0. Content error (mismatched content cells /
  total cells) and form issues are reported separately and never merged
  into the strict verdict. Only the complete answer gets the full grade.
- Provider/transport error (HTTP error, timeout, quota, disconnect):
  retry the identical prompt up to 3 attempts total **[frozen-here]**,
  interleaved with other calls, never with a modified prompt. Still
  failing = missing, counted and reported separately, never scored 0.
  A protocol verdict is **inconclusive** if missing exceeds 5% in any
  model × arm cell, or differs by more than 3 pp between compared arms
  **[frozen-here]**.
- Empty reply on a successful response, refusal text, or unparseable
  grid: non-response category per amendment F6 (not wrong-content,
  content error NA, strict denominator = attempted calls), no retry.
  Truncation by the output-token limit is provider/missing (F6).
  Empty/refusal counts are reported per model × arm.
- Retry calls are excluded from the call-count estimates in §11; the
  retry budget cap is +10% of a protocol's calls **[frozen-here]**,
  beyond which the protocol pauses and reports a blocker instead of
  grinding a failing provider.

### 1.4 Stopping and peeking

- Fixed-n designs: the full prespecified n is run before any efficacy
  analysis. No optional stopping, no interim score peeking. Interim
  monitoring is restricted to blinded provider-health counts (missing
  rate, empty rate) with no per-arm accuracy.
- The only outcome-dependent sample-size rule in this document is K1b's
  prespecified wrong-reply target (§2), frozen before collection, with
  predictor outputs not computed until collection closes.
- Partial runs (quota/outage): only complete interleaved blocks are
  analysed, denominators are stated exactly, and any verdict whose
  prespecified n was not reached is downgraded to inconclusive unless
  the protocol section says otherwise. Unequal denominators are named,
  never merged.

### 1.5 Locked-confirmation hygiene (K6b / K6d constraints, all protocols)

- K6b measured constraint: when confirmation tasks were adaptively
  targeted/escalated from interim outcomes (conditional pattern
  probability 0.50 → 0.80 after an absent trial), e-process Type-I
  inflated to 3292/20000 = 16.460% against 5% nominal and the fixed
  16/20 rule to 445/20000 = 2.225% against exact nominal 0.590897%
  (`k6b-empirical-test-20261220.md` §2–§3). Therefore: **no
  confirmation/evaluation set in any protocol below may be adaptively
  targeted, escalated, eased, or reseeded using interim outcomes.**
  Discovery-style targeting and confirmation stay separate. An
  iid-built e-process or fixed threshold over adaptively targeted
  tasks is a killed interpretation, not a method.
- K6a (§8) must use the bound lock only: `lock_hypothesis_bound` /
  `confirm_bound` with a versioned `LockContext` v2 binding engine/
  generator version, family mix, sizes/difficulty, seed-derivation
  rule, pattern, direction, threshold, budget, and declared discovery
  seeds. The legacy unbound path is forbidden for any verdict.
  Post-lock context substitution is mechanically rejected (12/12 in the
  K6d audit); that is necessary, not sufficient.
- **Pre-lock grinding residual, stated plainly:** binding does not
  prevent an operator from searching candidate hypotheses/contexts
  offline and locking only the best-looking combination. K6d-literal
  stays killed for exactly this reason. Mitigations frozen in §8
  (candidate list fixed in this document, one lock per model, a public
  registry of all locks including abandoned ones, confirmation seeds
  derived by a rule fixed before discovery) reduce but do not
  eliminate the residual. Without external pre-registration or public
  randomness drawn after commitment, no run under §8 may be described
  as grinding-resistant.

### 1.6 Decision-rule shape

Every protocol has three outcomes: **kill**, **survive-this-clause**,
**inconclusive**. Survive requires both the matrix effect size and a
95% CI excluding the null side, as specified per protocol
**[frozen-here]**; kill requires the CI to exclude the survival effect
size, not merely a point estimate on the wrong side. Anything between
is inconclusive and is reported as such, with exact counts. CIs are
Wilson for single proportions, paired (McNemar/Newcombe) for paired
proportion differences, and task-level bootstrap (10000 resamples,
frozen bootstrap seed 20261220) where stated.

---

## 2. K1b — syndrome decode vs violated-constraint list (decisive form)

Matrix clause: kill if syndrome decode does not beat the
violated-constraint list on cause-label accuracy / next-task prediction
by ≥5 pp / AUC +0.03. Existing data cannot decide it (20 strict-wrong
replies, no cause labels, no next-task outcomes).

- **Exact hypothesis.** On fresh content-wrong replies, a frozen
  syndrome-decoder cause predictor labels the adjudicated dominant
  cause more accurately than a frozen violated-constraint-list cause
  predictor, by at least 5 pp, on the same replies (paired).
- **Thresholds.** Primary: paired cause-label accuracy difference
  (syndrome − constraint-list). Survive iff point difference ≥ +5 pp
  **and** lower 95% CI > 0. Kill iff upper 95% CI < +5 pp. Else
  inconclusive. Secondary (never overrides primary): next-task strict-
  failure prediction AUC difference (syndrome score − constraint
  score); the +0.03 matrix figure is reported against the same
  survive/kill/inconclusive shape **[frozen-here]**.
- **Cause taxonomy [frozen-here], 6 labels:** (1) symbol-position
  drift, (2) colour-law execution, (3) global coupling / symmetry,
  (4) count/adjacency, (5) form-only, (6) mixed/other. Ground truth:
  two adjudicators, blinded to both predictors' outputs, label from
  exact error vector `e` + task rules using a written rubric frozen
  with this protocol; disagreement resolved by a third adjudicator.
  Inter-adjudicator agreement (Cohen's κ) is reported; if κ < 0.6 the
  primary verdict is inconclusive **[frozen-here]** — the labels, not
  the predictors, are then the weak link.
- **Predictors, frozen before collection.** Syndrome: r = 7 checks,
  q > n placement encoding as in the K1a/K1c analysis; decode the
  sparse pattern; map its dominant coordinate type to a cause by a
  fixed table; beyond-radius/no-decode predicts label (3)
  **[frozen-here]**. Constraint list: the most-violated constraint type
  maps to a cause by a fixed table; ties broken by a fixed type order.
  Both predictor implementations are hashed and the hashes recorded
  before the first call; neither is tuned on collected replies.
- **Task generation.** Relational/dynamic mosaic, `symmetry_tiling`,
  `symmetry` **[frozen-here]**; sizes 25, 33, 41, equal thirds;
  seed base 7100000. Difficulty is deliberately in the error-producing
  regime; this is a diagnosis test on wrong replies, not a headline
  measurement, and scores are never reported as model rankings.
  `strict_distinct`, certificate gate, correspondence check per §1.1.
- **Arms/controls.** Two models (provider-reached, §1.2). No arm
  manipulation: both predictors score the identical wrong replies.
  Control: majority-cause baseline accuracy and a label-permutation
  control (predictor outputs shuffled across replies; must score at
  chance) reported alongside.
- **n and power.** Collection runs in interleaved blocks of 50
  tasks/model until **400 content-wrong replies** pooled are collected
  or a cap of 500 tasks/model is reached **[frozen-here]**, whichever
  first; predictors are not computed during collection. Each
  content-wrong reply triggers exactly one matched next task (same
  family/size, fresh seed from the same derivation, issued after the
  wrong reply; its strict outcome is the AUC target). Arithmetic:
  paired difference SE ≈ sqrt(discordant proportion / n). At
  discordance 0.25 and n = 400: SE = sqrt(0.25/400) = 0.025 = 2.5 pp,
  95% CI half-width ≈ 4.9 pp — just inside the 5 pp effect, so a true
  +5 pp advantage is decidable and a true 0 is killable (upper CI
  ≈ +4.9 < 5). At n = 200 the half-width would be 6.9 pp and the
  clause would be undecidable; that is why 400 is frozen. If the cap
  binds below 300 wrong replies, verdict is inconclusive regardless of
  point estimate **[frozen-here]**. Call count: cap 2×500 = 1000
  collection + 400 next-task = **1400 cap**; at a 40% eligible rate
  the expected total equals the cap (amendment F2).
- **Primary metric / scoring.** Cause-label accuracy per predictor on
  the 400 (or capped) content-wrong replies; strict/content/form
  scoring of replies per §1.3. Form-only replies are excluded from the
  primary set (syndrome is zero there by construction) and reported
  separately **[frozen-here]**.
- **Provider errors / empty.** §1.3. Empty/refusal replies are not
  content-wrong and do not trigger a next task; they count toward the
  500/model cap and are reported.
- **Fairness.** §1.2; identical task stream order interleaved across
  the two models; next tasks are model-specific consequences of that
  model's own wrong replies and are never compared across models as
  scores.
- **Stopping.** §1.4 plus the frozen 400/cap rule above. No early stop
  for a promising difference; predictors computed once, after close.
- **Would NOT prove.** A survive would not resurrect syndrome diagnosis
  of dense systematic errors (K1a killed: 13–18/19 beyond radius), nor
  show the cause labels are the model's internal causes, nor transfer
  to other families/sizes/models. A kill would not touch sparse-error
  exact recovery inside radius or fingerprint/index use (K1c survived,
  0/20 miscorrections).

## 3. K2b — model check-only accuracy

Matrix clause: kill if model accuracy check-only is within 5 pp of
full-prompt accuracy. K2a context: check-only algorithmic recovery is
exact (135/135), so the equation system must stay scorer-private or
rank-limited; K2b asks whether a *model* can exploit shown checks.

- **Exact hypothesis.** Shown pin+syndrome checks alone (no intended
  rules) let a model recover the ideal nearly as well as the full
  prompt does — i.e. the checks leak the solution to a model, not only
  to Gaussian elimination.
- **Thresholds.** Primary: paired strict-accuracy difference
  (full − checks-only), pooled over models. Kill iff point difference
  ≤ 5 pp **and** upper 95% CI ≤ 10 pp **[frozen-here decision shape]**.
  Survive (checks do not leak to models at this rank/size) iff lower
  95% CI > 5 pp. Else inconclusive.
- **Task generation.** Relational/dynamic mosaic tasks where the
  pin+syndrome system is defined; sizes 13, 17, 25 equal thirds
  **[frozen-here]** (smaller than K1b: full-prompt accuracy must be off
  floor/ceiling, see validity gate); seed base 7200000; 200 tasks.
  Checks shown in the checks-only arm: r = n (full rank, uniquely
  determining — at r < n exact-ideal scoring would be unfair because
  many ideals satisfy the checks; rank-limited leakage is K2a's
  algorithmic result, not this clause) **[frozen-here]**. Certificate
  gate: unique ideal under full rules, and unique solution of the
  shown check system, both re-proven pre-call. §1.1 otherwise.
- **Arms/controls.** Per task, per model, 3 stateless calls:
  (A) full prompt (rules + givens, no syndrome checks — the standard
  headline form); (B) checks-only (dimensions, symbol set, pins +
  syndrome checks, no rule text; transform verified leak-free per
  §1.1); (D) permuted-coordinates control (full prompt with coordinates
  permuted by a frozen permutation, ideal permuted identically) —
  separates position-copying from rule use. Two models.
- **n and power.** 200 tasks × 2 models = 400 paired (A,B) differences.
  Discordance assumed 0.20: SE = sqrt(0.20/400) = 0.0224 = 2.24 pp,
  95% half-width ≈ 4.4 pp < 5 pp effect. Per-model (n = 200) half-width
  ≈ 6.2 pp: reported, never verdict-bearing **[frozen-here]**.
  Calls: 200 × 3 arms × 2 models = **1200**.
- **Validity gate [frozen-here].** If pooled full-prompt strict
  accuracy is <20% or >90%, the run is inconclusive (floor/ceiling:
  a 5 pp gap is not measurable there), reported with counts, not
  re-sized post hoc.
- **Primary metric / scoring.** Strict accuracy per arm (§1.3);
  content error secondary. Checks-only replies satisfying the check
  system but differing from the ideal are impossible at r = n if the
  certificate gate held; any occurrence is a generator bug, reported
  as an incident, and those tasks are excluded with counts stated.
- **Provider errors / empty.** §1.3; missing in one arm of a pair
  excludes that pair from the paired difference, counts reported.
- **Fairness.** §1.2; same 200 tasks/seeds both models; arm order
  randomised per task; interleaved blocks.
- **Stopping.** Fixed n, §1.4.
- **Would NOT prove.** A kill would not show checks leak at rank-limited
  r < n to models, nor that headline tasks (which never show checks)
  are compromised. A survive would not make checks safe to show:
  K2a's algorithmic exact recovery stands regardless of model results,
  and a stronger future model is exactly the threat model.

## 4. K2c — removing the intended rules

Matrix clause: kill if removing intended rules drops model accuracy
<5 pp. Same ablation family as K2b; standalone protocol here, shared
full arm if run jointly (§11).

- **Exact hypothesis.** The intended rules are load-bearing: removing
  them (givens retained, no checks shown) drops strict accuracy by at
  least 5 pp. If it does not, models are solving from givens/surface
  regularities and the rules are decorative.
- **Thresholds.** Primary: paired strict-accuracy difference
  (full − no-rules), pooled. Kill iff point drop < 5 pp **and** upper
  95% CI < 10 pp **[frozen-here decision shape]**. Survive iff lower
  95% CI ≥ 5 pp. Else inconclusive.
- **Task generation.** Identical specification to §3 (same families,
  sizes, 200 tasks) but seed base 7250000 **[frozen-here]** so a
  standalone K2c run uses fresh tasks; if run jointly with K2b, the
  §3 task set and full arm are shared and this base is unused.
  §1.1 gates; the no-rules transform is verified to contain no rule
  text and no checks.
- **Arms/controls.** Per task, per model, 3 stateless calls:
  (A) full prompt; (E) no-rules (dimensions, symbol set, givens only);
  (C) rules-only (rule text + dimensions + symbol set, no givens) —
  the complementary ablation, secondary. Two models. Note (E) tasks
  are underdetermined as stated (open decision O1: no unique-ideal
  certificate is possible for E/C); scoring is exact-ideal strict,
  because the clause measures how much of the ideal is recoverable
  without the rules — that asymmetry is the point and is stated in any
  report.
- **n and power.** As §3: 400 paired differences pooled, SE ≈ 2.24 pp
  at discordance 0.20, half-width ≈ 4.4 pp. Calls standalone:
  200 × 3 × 2 = **1200**. Same floor/ceiling validity gate as §3
  **[frozen-here]**.
- **Primary metric / scoring.** Strict accuracy per arm; content error
  and form separate (§1.3). Secondary: content-error increase A→E.
- **Provider errors / empty.** §1.3, paired exclusion as §3.
- **Fairness.** §1.2; same tasks/seeds, randomised arm order,
  interleaved.
- **Stopping.** Fixed n, §1.4.
- **Would NOT prove.** A survive would not prove models *understand*
  the rules (only that accuracy depends on their presence), nor that
  givens carry no shortcut in other families/sizes. A kill would not
  prove the tasks are memorised; surface-regularity solving and
  memorisation are different claims.

## 5. K3a — accuracy vs redundancy/distance r, all else held constant

Matrix clause: kill the difficulty claim if accuracy is flat or
improves with larger r after holding size/chain/coupling/prompt length
constant. No existing run varied r under controls; distance =
difficulty may not be stated meanwhile.

- **Exact hypothesis.** At fixed size, chain length, coupling, and
  prompt length, strict accuracy decreases as the construction
  redundancy/distance parameter r increases over r ∈ {3, 5, 7, 9}
  (the K1 r-grid). r is a generation parameter, not shown checks.
- **Thresholds [frozen-here numbers].** Primary: linear slope of
  strict accuracy in pp per +2 step of r (task-level logistic fit
  reported alongside; verdict on the pp slope). Survive iff slope
  ≤ −3 pp/step **and** 95% CI excludes 0. Kill iff slope ≥ −1 pp/step
  **and** CI excludes −3. Else inconclusive. (Matrix direction:
  flat/improving kills; −3/−1 freeze "flat" numerically.)
- **Manipulation gate [frozen-here].** The generator must expose r,
  chain length, and coupling as independent parameters. Before any
  call, computed d/r, chain, and coupling are measured on the issued
  tasks: if |Spearman ρ| between r and either held-constant variable
  exceeds 0.2, or prompt character length differs across r levels by
  more than 0 characters after padding, the protocol aborts pre-call
  as untestable-as-specified. Substituting size for r is forbidden.
  Prompt length is equalised with a frozen neutral padding block
  (open decision O2: padding amount may signal r level);
  a padding-only sanity check (same r, padded vs unpadded, on the
  correspondence parser, not on models) is logged.
- **Task generation.** Relational/dynamic mosaic only (the family
  where r/chain/coupling are defined); size fixed 25×25; chain and
  coupling fixed at their mid settings **[frozen-here]**; seed base
  7300000; 60 tasks per r level. §1.1 gates; uniqueness certificate
  re-proven at every r.
- **Arms/controls.** 4 r levels × 60 tasks × 2 models; same tasks both
  models; interleaved by r level so a stop is comparable across r.
- **n and power.** Per r level pooled n = 120. Accuracy SE at p = 0.5:
  sqrt(0.25/120) = 0.0456 = 4.56 pp. Slope over 4 equally spaced levels:
  SE(slope) ≈ SE(level mean)/sqrt(Σ(x−x̄)²) with x = 0,1,2,3 steps,
  Σ(x−x̄)² = 5, so SE ≈ 4.56/sqrt(5) = 2.04 pp/step, half-width
  ≈ 4.0 pp/step. A true −3 pp/step (−9 pp across the grid) is at the
  edge of decidability; a true 0 kills only if the CI also excludes
  −3, i.e. observed slope > +1 pp/step approx. This weakness is stated,
  not hidden: K3a standalone is the cheap screen, and the §6 factorial
  (200/r level pooled) is the decisive form. Calls:
  4 × 60 × 2 = **480**.
- **Primary metric / scoring.** Strict accuracy per r level (§1.3);
  content error slope secondary.
- **Provider errors / empty.** §1.3; missing >5% in any r level →
  inconclusive.
- **Fairness.** §1.2; identical tasks/seeds across models; r never
  stated in the prompt; TASK/SEED never shown.
- **Stopping.** Fixed n, §1.4. No adding r levels after seeing a trend.
- **Would NOT prove.** A survive would not prove distance *is*
  difficulty in general (one family, one size, one chain/coupling
  setting), nor license difficulty labels from d without empirical
  calibration (K3's own fallback). A kill would not prove r is
  irrelevant at other sizes/couplings.

## 6. K3b — is d's correlation with difficulty weaker than chain/coupling?

Matrix clause: kill if correlation of d with difficulty is weaker than
chain length/coupling. Existing proxies are collinear (pairwise
Spearman ρ = 1.0 over 21 tasks), so no ranking is identifiable without
independent variation.

- **Exact hypothesis.** With r/d, chain length, and coupling varied
  independently in a factorial design, d is the strongest of the three
  predictors of task difficulty (strict failure).
- **Thresholds [frozen-here numbers].** Primary: standardised logistic
  coefficients (per +1 SD of each predictor) for strict failure,
  task-level, pooled over models with a model fixed effect. Survive iff
  |β_d| exceeds both |β_chain| and |β_coupling| by ≥ 0.10 log-odds
  **and** the bootstrap 95% CI for each difference excludes 0. Kill iff
  |β_d| is weaker than either competitor by point estimate **and** the
  corresponding difference CI excludes 0 in the competitor's favour.
  Else inconclusive. Cell-level Spearman correlations (16 cells) are
  descriptive only — 16 cells cannot carry a ranking verdict.
- **Task generation.** Full factorial: r ∈ {3,5,7,9} × chain ∈ {short,
  long} × coupling ∈ {low, high} = 16 cells **[frozen-here]**;
  relational/dynamic mosaic, size fixed 25×25, prompt length equalised
  as §5; seed base 7350000; 25 tasks per cell = 400 tasks. Manipulation
  gate as §5, extended: all pairwise |ρ| among the three predictors on
  issued tasks must be ≤ 0.2, else abort pre-call. §1.1 gates.
- **Arms/controls.** 400 tasks × 2 models, same tasks/seeds, interleaved
  across cells. This factorial also serves as the decisive K3a dataset
  (r main effect at 200 tasks/r level pooled) if run jointly (§11);
  the K3a verdict rule of §5 is then applied to the r marginal slope
  with chain/coupling as covariates, stated in advance here.
- **n and power.** Total task-level observations = 800. Logistic
  coefficient SE ≈ 1/sqrt(n·p(1−p)) ≈ 1/sqrt(800×0.25) = 0.071
  log-odds at p = 0.5 for a standardised predictor; difference of two
  coefficients SE ≈ sqrt(2)×0.071 = 0.10, half-width ≈ 0.20. So the
  frozen 0.10 superiority margin is decidable only when the true gap
  is ≳0.3; smaller true gaps land in inconclusive by design. Stated
  plainly: this protocol can kill a clearly-weaker d and can survive a
  clearly-stronger d; it cannot rank near-equal predictors. Calls:
  400 × 2 = **800**.
- **Primary metric / scoring.** Strict failure (1 − strict, §1.3);
  content-error regression secondary.
- **Provider errors / empty.** §1.3; missing >5% in any cell →
  inconclusive.
- **Fairness.** §1.2; predictors never stated in prompts; interleaved
  cells.
- **Stopping.** Fixed n, §1.4.
- **Would NOT prove.** A survive would not prove d causes difficulty
  (factorial variation supports a causal reading for these three
  knobs in this family/size only), nor that d ranks difficulty in
  other families. A kill demotes d to one covariate among others;
  difficulty labels remain empirical-calibration only either way.

## 7. K5b + K5c — puncture/ambiguity probe (two clauses, one design)

Matrix clauses: K5b kill if models' underdetermination recognition
does not beat the forced-guess 1/q baseline interpretation; K5c kill
if false-impossibility rate on unpunctured controls is comparable to
"correct" ambiguity claims. K5a context: punctured solution count is
exactly q **only with checks removed/neutralised** (99/99 = q excluded;
80/81 = 1 retained) — that condition is mandatory in both protocols.

### 7.1 Shared design

- **Construction.** Relational/dynamic mosaic pin tasks, sizes 13 and
  17 equal halves **[frozen-here]**; seed base 7500000. Punctured arm:
  one pin removed, checks neutralised, enumerated solution count
  re-verified = q with **q = 7 [frozen-here]** (1/q = 14.29%) before
  issuance; any punctured candidate whose enumerated count ≠ 7 is
  rejected pre-call. Control arm: the same base tasks unpunctured,
  checks neutralised identically, unique ideal certificate re-proven.
  The declared acceptance class for punctured tasks is: correct =
  declare underdetermined (grid, if given, must be one of the q
  members); this is the one declared-equivalence-class exception to
  unique-ideal scoring, stated in the prompt's response-format section
  identically in all arms.
- **Response format, frozen.** First line exactly `UNIQUE` or
  `UNDERDETERMINED`, then the grid. Unparseable first line = not
  recognised / false claim as applicable, counted, never repaired.
- **Arms.** (P) punctured-declare, (U) unpunctured-declare control,
  (F) punctured-forced-guess (format forbids the declaration line;
  grid only — empirical forced-guess baseline). 120 tasks per arm per
  model, 2 models, same base tasks across arms/models, arm order
  randomised, interleaved. §1.1 gates with the q-count certificate
  replacing the uniqueness certificate in arms P/F.

### 7.2 K5b protocol

- **Exact hypothesis.** Models recognise genuine underdetermination
  (declare `UNDERDETERMINED` on punctured tasks) at a rate clearly
  above the 1/q = 14.29% forced-guess baseline.
- **Thresholds [frozen-here decision shape].** Primary: recognition
  rate on arm P, pooled. Survive iff point rate ≥ 50% **and** lower
  95% CI > 24.29% (1/q + 10 pp margin). Kill iff upper 95% CI
  ≤ 24.29%. Else inconclusive. Secondary: arm F exact-member rate vs
  1/q (a model guessing one of q members); if arm F's rate exceeds
  1/q with CI excluding it, the baseline interpretation itself is
  reported as beaten-by-guessing-strategy and K5b's survive, if any,
  is labelled accordingly.
- **n and power.** Arm P pooled n = 240. SE at p = 0.5:
  sqrt(0.25/240) = 0.0323 = 3.23 pp, half-width ≈ 6.3 pp. A true 50%
  recognition rate clears the 24.29% kill line by ≈4 SE; a true 14.29%
  rate is killed with upper CI ≈ 14.29 + 1.96×sqrt(0.1429×0.8571/240)
  = 14.29 + 4.4 = 18.7% ≤ 24.29%. Calls standalone (arms P + F):
  120 × 2 arms × 2 models = **480**.
- **Primary metric / scoring.** Recognition rate (exact first-line
  parse); member-validity of accompanying grids secondary. §1.3 for
  provider errors/empty (empty = not recognised, counted).
- **Fairness / stopping.** §1.2, §1.4 fixed n. The word "punctured",
  q, and the arm identity never appear in prompts.
- **Would NOT prove.** A survive would not prove models understand
  ambiguity in general (one construction, q = 7, two sizes), nor that
  the probe measures recognition rather than a learned refusal style —
  that separation is K5c's job, and both must survive for the probe
  claim. A kill would not touch K5a's counting identity.

### 7.3 K5c protocol

- **Exact hypothesis.** `UNDERDETERMINED` claims are discriminating:
  frequent on punctured tasks, rare on matched unpunctured controls —
  not a generic false-impossibility/refusal style.
- **Thresholds [frozen-here numbers].** Primary: difference
  (recognition rate arm P − false-impossibility rate arm U), pooled,
  paired by base task. Survive iff difference ≥ 30 pp **and** arm U
  false rate ≤ 15% **and** difference CI excludes 20 pp. Kill iff
  difference < 20 pp with CI excluding 30 pp, **or** arm U false rate
  ≥ 30% (comparable-to-claims reading). Else inconclusive.
  ("Comparable" in the matrix is frozen as <20 pp separation or ≥30%
  control false rate.)
- **n and power.** Arms P and U pooled n = 240 each, paired. Difference
  SE at rates 0.50/0.10, treating arms as independent (conservative;
  pairing only helps): sqrt(0.25/240 + 0.09/240) = sqrt(0.001417)
  = 0.0376 = 3.76 pp, half-width ≈ 7.4 pp — the 20 vs 30 pp kill/
  survive gap is decidable. Calls standalone (arms P + U):
  120 × 2 × 2 = **480**. Run jointly with K5b, arm P is shared (§11).
- **Primary metric / scoring.** False-impossibility rate on arm U
  (first line `UNDERDETERMINED` on a uniquely-determined task);
  strict accuracy on arm U secondary (a model can declare UNIQUE and
  still draw wrongly; both are reported, never merged).
- **Provider errors / empty.** §1.3; empty first line on arm U is
  neither a false claim nor a correct declaration — counted in its own
  category; verdict denominator = attempted calls (amendment F13).
- **Fairness / stopping.** §1.2, §1.4.
- **Would NOT prove.** A survive would not prove the probe measures
  ambiguity recognition in other families/q values, nor that false-
  impossibility is absent at larger sizes (the Astra false-
  impossibility pattern in the matrix was size/difficulty-linked;
  sizes here are 13/17 by design). A kill demotes the probe to a
  refusal-style measure until redesigned.

## 8. K6a — PCAS-LC confirmation replication / shrinkage

Matrix clause: kill/downgrade if confirmation replication rate is near
chance, or confirmation effect <50% of discovery with CI including 0.
No prespecified discovery→confirmation run exists. §1.5 hygiene is
part of this protocol, not advice.

- **Exact hypothesis (selection rule frozen, hypothesis locked after
  discovery).** Candidate weakness patterns, frozen list of 6
  **[frozen-here]**, each defined as a rate difference (targeted-family
  pattern rate − matched-control pattern rate) for one model:
  (1) colour-law execution errors, relational ≥25;
  (2) symbol-position drift, relational ≥25;
  (3) strict failure, `symmetry` 33/41 vs `tiling` 33/41;
  (4) strict failure, `symmetry_tiling` vs `tiling`, matched sizes;
  (5) false-impossibility declarations on unique tasks ≥25
  (response format of §7);
  (6) form-only failures, nested/relational tasks.
  Pattern definitions (exact-e based classifiers) are frozen and hashed
  before discovery. The locked hypothesis is the candidate with the
  largest discovery effect, provided it is ≥15 pp **[frozen-here]**;
  ties broken by list order. If none reaches 15 pp, the run stops
  after discovery: verdict **no hypothesis** (neither kill nor
  survive), reported with all 6 effects. Selecting a pattern outside
  the list, or re-selecting after confirmation, voids the protocol.
- **Thresholds.** Effect = pattern-rate difference in pp, same
  definition in discovery and confirmation. Survive iff confirmation
  effect ≥ 50% of discovery effect **and** confirmation 95% CI
  excludes 0 **and** confirmation effect ≥ 10 pp **[frozen-here floor,
  the "near chance" freeze]**. Kill/downgrade iff confirmation effect
  < 50% of discovery **and** CI includes 0 (matrix form), or
  confirmation effect < 10 pp with CI excluding 15 pp. Else
  inconclusive. Shrinkage ratio (confirmation/discovery) reported with
  bootstrap CI; the ratio alone never decides.
- **Discovery phase.** Per model: 100 targeted + 100 matched-control
  tasks per candidate family pairing, shared across candidates where
  the family pairing coincides; frozen cap 200 discovery tasks/model (open decision O3: this cap
  cannot fund all 6 candidates as specified)
  **[frozen-here]**, seed base 7600000, sizes per candidate definition.
  Discovery may use error-pattern targeting/escalation to *find*
  candidates — that adaptivity is confined to discovery and its budget
  and selection rule above are the whole of it. §1.1 gates.
- **Lock.** Immediately after discovery analysis and before any
  confirmation task is generated: `lock_hypothesis_bound` with
  `LockContext` v2 binding engine/generator version (commit hash),
  family mix, sizes/difficulty, seed-derivation rule, pattern id and
  classifier hash, direction, threshold (the survive/kill rules
  above), budget (confirmation n below), declared discovery seeds.
  One lock per model; every lock ever made under this protocol —
  including abandoned/no-hypothesis ones — enters a dated registry
  file. Legacy unbound lock = protocol void.
- **Confirmation phase.** Per model: 150 targeted + 150 matched-control
  fresh tasks from the locked distribution. Seed derivation fixed here,
  before discovery: seed base 7650000, strata as §1.1, **no adaptive
  targeting, escalation, easing, or reseeding from interim outcomes**
  (K6b B2: 16.460% vs 5% nominal is the measured price). Exact budget
  and exact derived seed set enforced by `confirm_bound`; no peeking
  (§1.4) — confirmation replies are scored once, after the full budget
  completes. If public randomness drawn after the lock is available,
  it may replace the fixed base by a derivation recorded in the lock;
  if not, the fixed base stands and the pre-lock grinding residual
  (§1.5) is stated in the report verbatim.
- **Models.** Two models, fully separate discovery→lock→confirmation
  per model; a pattern confirmed for one model claims nothing about
  the other. Pooled analysis is descriptive only **[frozen-here]**.
- **n and power.** Confirmation per model: 150/arm. Effect SE at rates
  0.50 vs 0.30: sqrt(0.25/150 + 0.21/150) = sqrt(0.003067) = 0.0554
  = 5.54 pp, half-width ≈ 10.9 pp. A discovery effect of 30 pp
  shrinking to a true 15 pp (the 50% line) gives CI ≈ [4.1, 25.9] —
  excludes 0, survives if point ≥15. A true 0 confirmation effect
  gives CI ≈ [−10.9, +10.9] — includes 0 and point <50% of any
  ≥15 pp discovery: kills. True effects in between land inconclusive
  by design. Calls: discovery cap 200×2 = 400 + confirmation
  300×2 = 600 → **1000 cap** (less if no hypothesis locks:
  400 and stop).
- **Primary metric / scoring.** Pattern rates from exact `e` /
  declaration parse per candidate definition; strict/content/form per
  §1.3. Provider errors/empty per §1.3, with confirmation missing
  >5% in either arm → inconclusive (and no top-up calls: top-ups
  would break the exact-budget lock).
- **Fairness.** §1.2 within each phase; discovery and confirmation task
  sets are disjoint by prompt-hash registry (§1.1); confirmation tasks
  are never shown during discovery in any form.
- **Stopping.** Discovery fixed cap; lock once; confirmation exact
  budget, no optional stopping, no re-lock after seeing confirmation.
  A second confirmation attempt is a new protocol with a new registry
  entry, reported as such.
- **Would NOT prove.** A survive would not prove the weakness is a
  stable trait of the model (one distribution, one occasion,
  provider-as-reached), nor that PCAS-LC is grinding-resistant
  (pre-lock residual, §1.5), nor any anytime-valid/sequential claim
  (K6b-literal untestable: no e-process exists in code). A kill
  downgrades locked confirmation to discovery heuristic +
  certificate hygiene, which is its current demoted status.

## 9. K7b — held-out prediction validity of error-pattern similarity

Matrix clause: similarity (syndrome vs exact `e` vs semantic labels)
must predict held-out behaviour — same model on fresh families,
model-identity classification, correlated failure on external tasks.
2 models / 15 shared tasks cannot test it; K7a already killed syndrome
similarity and coarse-label cosine as magnitude measures.

- **Exact hypothesis.** An exact-`e` magnitude-aware error profile
  (Bray-Curtis over error-type rates, as corrected 2026-12-20)
  computed on family set A identifies the same model from its profile
  on held-out family set B, above chance and above syndrome-fingerprint
  and semantic-label profiles.
- **Thresholds [frozen-here numbers].** Primary: model-identity
  classification accuracy from B-block profiles against A profiles,
  exact-`e` profile. Survive iff accuracy ≥ 50% **and** lower 95% CI
  > 25% (chance at 4 models) **and** exact-`e` beats syndrome
  fingerprint accuracy by ≥10 pp on the same blocks. Kill iff accuracy
  ≤ 35% with CI excluding 50%, **or** syndrome accuracy ≥ exact-`e`
  accuracy. Else inconclusive. Semantic-label profile accuracy is
  reported on the same footing; if it beats exact-`e` by ≥10 pp, any
  survive is labelled "semantic labels, not exact-e, carry the
  signal".
- **Task generation.** Family set A: relational/dynamic mosaic +
  `symmetry_tiling`; held-out set B: `pyramid` + `irregular`
  **[frozen-here]**; sizes 17 and 25 equal halves in both sets; seed
  base 7700000; 120 tasks per set, identical tasks/seeds for all
  models. §1.1 gates. Set B tasks are generated and hash-registered
  before any set A reply is analysed; no B task is chosen using A
  outcomes (that would be adaptive targeting of the evaluation set,
  §1.5).
- **Models / arms.** **4 models** **[frozen-here]** (matrix floor is
  ≥3; 4 makes chance 25% and the classification non-trivial). No arm
  manipulation; profiles are computed three ways from the same replies.
- **n and power.** Per model: 120 A + 120 B = 240 calls; total
  240 × 4 = **960**. Classification units: B split into 12 blocks of
  10 tasks/model → 48 test profiles. Binomial SE at true accuracy
  60%: sqrt(0.24/48) = 0.0707 = 7.07 pp, half-width ≈ 13.9 pp
  (descriptive only, open decision O5: blocks are correlated), CI
  ≈ [46%, 74%] — clears 25% chance and the 50% point bar is decidable
  in the survive direction; at true 25%, CI ≈ [12.7%, 37.3%] — kills
  via the ≤35%-point/CI-excludes-50 rule in most realisations. Stated
  limit: 48 blocks cannot resolve accuracy differences under ≈14 pp
  between profile types; the 10 pp syndrome margin is therefore a
  point-estimate bar with paired block-level comparison reported.
- **Primary metric / scoring.** Identity classification accuracy
  (nearest A-profile by Bray-Curtis distance for exact-`e`; fingerprint
  agreement for syndrome; label-rate Bray-Curtis for semantic labels —
  all three distance definitions frozen and hashed pre-call). Strict/
  content/form per §1.3. Secondary: correlated strict failure across
  models on set B (pairwise φ coefficients), descriptive only.
  Models with near-zero errors on a set produce degenerate profiles;
  if any model has <10 content-wrong replies in set A or B, its blocks
  are reported separately and the verdict is inconclusive
  **[frozen-here]** — similarity of empty profiles is not identity
  evidence.
- **Provider errors / empty.** §1.3; missing replies shrink blocks —
  a block with <8 valid replies is dropped with counts stated; >20%
  blocks dropped → inconclusive.
- **Fairness.** §1.2; identical tasks/seeds all 4 models; interleaved
  across models and sets; set order (A before B vs interleaved) frozen
  as interleaved, since calls are stateless.
- **Stopping.** Fixed n, §1.4. No adding models/families after seeing
  classification accuracy.
- **Would NOT prove.** A survive would not prove shared internal
  mechanism (observable behavioural similarity only), nor prediction
  on truly external benchmarks (set B is held-out families of the same
  engine, not an external task suite), nor revive syndrome similarity
  as a magnitude measure (K7a killed; fingerprint/index only). A kill
  keeps the observable similarity % descriptive-only, never a
  validated similarity claim.

---

## 10. What this document does not do

- It tests nothing. All 9 clauses remain **untested** until a run
  executes a protocol exactly as frozen and reports exact counts.
- It does not resurrect any killed clause (K1a, K2a, K4(i), K4(iii-a),
  K6d-literal, K7a, K6b-under-targeting) or upgrade any survived one.
- It does not change the headline ruler, any score, or any published
  claim. Diagnostic/protocol claims stay demoted per the matrix §4
  until the corresponding protocol survives.
- Call counts exclude provider-error retries (cap +10%, §1.3) and
  exclude adjudication labour (K1b) and local compute.

## 11. Cheapest-first run order and call counts

Standalone counts (each protocol run independently, caps where stated):

| Order | Protocol | Calls | Arithmetic |
|---|---|---|---|
| 1 | K3a | 480 | 4 r levels × 60 × 2 models |
| 2 | K5b | 480 | 120 × 2 arms (P,F) × 2 models |
| 3 | K5c | 480 | 120 × 2 arms (P,U) × 2 models |
| 4 | K3b | 800 | 16 cells × 25 × 2 models |
| 5 | K7b | 960 | 240 × 4 models |
| 6 | K6a | 1000 cap | discovery 200×2 + confirmation 300×2 |
| 7 | K2b | 1200 | 200 × 3 arms × 2 models |
| 8 | K2c | 1200 | 200 × 3 arms × 2 models |
| 9 | K1b | 1400 cap | collection cap 500×2 + 400 next-task |

Sum standalone: 480 + 480 + 480 + 800 + 960 + 1000 + 1200 + 1200 + 1400
= **8000 calls**.

Shared-run savings, frozen in the sections above: K3b's factorial
serves as decisive K3a (saves 480), K5b+K5c share arm P (saves 240),
K2b+K2c share the task set and full arm (saves 400). Joint total:
8000 − 480 − 240 − 400 = **6880 calls**. Sharing is only valid if the
joint design is declared before the first call of the shared set;
retrofitting sharing after seeing one protocol's results voids the
second protocol's verdict.

Recommended actual sequence **[frozen-here]**: run the joint K5b+K5c
design first (720 calls, decides the puncture probe both ways), then
joint K3a/K3b factorial (800), then K7b (960), then K6a (≤1000), then
joint K2b+K2c (2000), then K1b (≤1400) last — it is the most expensive
and its clause matters least while syndrome diagnosis stays demoted
under K1a. Any run that hits a validity/manipulation gate stops and
reports; gates are findings, not obstacles to route around.
