# K matrix K4(ii)/K6b update — 2026-12-20

Local only, unuploaded. No upload, no model/provider calls, no code
edits. Owned files only: `k1-k7-status-matrix-20261220.md` and
`k-status-matrix-post-fixes-20261220.md` edited, plus this report.
Nothing else edited.

Source reports (both re-read in full before writing; every number
below copied from them, none invented):
`k4ii-empirical-test-20261220.md`,
`k6b-empirical-test-20261220.md`.

## الخلاصة بالعربي

- قبل التحديث: 6 مقتول / 4 ناجي / 11 غير مختبر، من 21 بند.
  K4 كانت 3 من 4، وK6 كانت 2 من 4.
- بعد التحديث على مستوى البنود: 6 مقتول صراحة / 5 ناجي صراحة /
  9 غير مختبر / 1 حكم منقسم، المجموع 21.
  الحكم المنقسم هو K6b، ومش محطوط في أي خانة من التلاتة.
- لو فكينا K6b لتلات حتت: المجموع 23 حكم فرعي:
  7 مقتول / 6 ناجي / 9 غير مختبر / 1 غير قابل للاختبار حرفيًا.
- K4 بقت 4 من 4 بنود محسومة، بس ادعاء التنوع العام لسه مقتول
  بـK4(i) وK4(iii-a). K6 بقت 3 من 4 متعالجة، وواحد من التلاتة
  هو حكم K6b المنقسم، وK6a لسه غير مختبر.
- K4(ii) نجا في الاختبار ده بدليل ضعيف، مش إثبات تنوع.
  K6b: حرفيًا غير قابل للاختبار لأنه ما فيش e-process في الكود
  أصلًا، ونجا بشروطه، واتقتل تحت الاستهداف التكيفي.
- ما فيش ادعاء مقتول رجع للحياة. ما اترفعش حاجة، وما اتعدلش كود.

## Counts before / after (exact)

Before (post-fix matrix): 21 clauses = 6 killed (K1a, K2a, K4(i),
K4(iii-a), K6d literal, K7a) / 4 survived-this-clause (K1c,
K4(iii-b), K5a, K6c) / 11 untested (K1b, K2b, K2c, K3a, K3b,
K4(ii), K5b, K5c, K6a, K6b, K7b). Tallies: K1 2/3, K2 1/3, K3 0/2,
K4 3/4, K5 1/3, K6 2/4, K7 1/2; no K fully adjudicated.

After, clause level (K6b split stated explicitly, not flattened):
21 clauses = **6 killed outright** (same six) / **5 survived
outright** (K1c, K4(ii) survived-that-test weakly, K4(iii-b), K5a,
K6c) / **9 untested** (K1b, K2b, K2c, K3a, K3b, K5b, K5c, K6a, K7b)
/ **1 split verdict** (K6b). Sum: 6 + 5 + 9 + 1 = 21.

After, expanded sub-verdict level (K6b counted as its 3 parts):
23 units = 7 killed (6 outright + K6b-under-adaptive-targeting) /
6 survived (5 outright + K6b-conditional) / 9 untested /
1 untestable (K6b-literal). Sum: 7 + 6 + 9 + 1 = 23.

Tallies after: K1 2/3, K2 1/3, K3 0/2, **K4 4/4**, K5 1/3,
**K6 3/4 addressed** (K6b split, K6c survived, K6d killed-literal;
K6a untested — not cleanly 3/4 tested, since one of the three is a
split verdict), K7 1/2. K4 is now fully adjudicated at clause
level; every other K remains not fully adjudicated. K4's general
diversity/non-stereotypy claim stays killed by K4(i) and
K4(iii-a) regardless.

Verdict changes, exactly two: K4(ii) untested → survived-that-test
(weak); K6b untested → untestable-literal / survived-conditional /
killed-under-adaptive-targeting. No other verdict changed; no
killed claim resurrected.

## Evidence folded in (exact counts from the two source reports)

K4(ii) (`k4ii-empirical-test-20261220.md`):

- Prespecified: ceiling = strict exact-task accuracy ≥90%, modest
  = ≤1280 training tasks (budgets 160/400/800/1280), kill requires
  BOTH ≥90% in-distribution AND ≥20 pp strict transfer gap at the
  same budget. 6 block-format families, 3 folds, sizes 13/17/25,
  ~200k-parameter embedding-bag MLP specialist.
- Pooled strict: in-distribution 0/700, held-out 0/720, strict gap
  0.0 pp — at every one of the 4 budgets. Neither kill condition
  fired; sample complexity to 90% strict not reached ≤1280.
- Train strict 0/160, 0/400, 0/800, 0/1280 in every fold: the
  specialist never solved even a training task exactly, so the
  survival is weak evidence and not diversity proof. A stronger
  specialist / larger budget / more epochs remains an open test.
- Secondary cell accuracy (never part of the verdict):
  in-distribution 123795/255340 = 48.4824% (160) →
  164127/255340 = 64.2778% (1280); held-out 86209/259920 =
  33.1675% → 116115/259920 = 44.6734%; descriptive cell gap
  20.63 pp at 800, 19.60 pp at 1280, not retrofitted.
- `strict_distinct` scope: all 18 pools internally distinct
  (0 collisions), yet 20/720 in-distribution test prompts duplicated
  the train pool across batteries (10 + 10, all tiling) and were
  removed before scoring (denominator 700). Within-battery
  guarantee only; does not prevent cross-battery duplication,
  enlarge the task space, or block template learning. Tiling
  13/single/+ exhausted strict-distinct at slot 112 of 320; tiling
  train pool skipped 503 seeds, held pool skipped 68.
- `cargo test -p engine-complexity diversity`: 17 passed, 0 failed
  (quoted from the source report; not re-run here). No code edited
  by that test.

K6b (`k6b-empirical-test-20261220.md`):

- Literal: `pcas_lc.rs` implements no e-process, no alpha, no null,
  no sequential/optional-stopping rule — fixed-horizon confirmation
  only; grep for `anytime|e-process|e-value|sequential` over
  README/ARCHITECTURE/CHANGELOG/ROADMAP/docs/`pcas_lc.rs`: 0 hits;
  no in-repo caller wires `pcas_lc` to `adaptive.rs`/`diagnostic`/
  `error_patterns`. Verdict: **untestable-literal**, not survived.
  No anytime-valid/sequential claim may be stated for PCAS-LC.
- Conditional: 20000 replications per arm, null p_t ≤ 0.50, nominal
  alpha 0.05, e-process reject iff E_t ≥ 20 at any t ≤ 100; fixed
  rule n = 20, confirm iff ≥16 (exact Type-I at p0 = 0.50:
  6196/1048576 = 0.00590897). Arm A iid: e-process 777/20000 =
  3.885% vs 5%, fixed 113/20000 = 0.565% vs exact 0.590897% —
  neither inflated. Arm B1 adaptive, conditional null kept:
  e-process 762/20000 = 3.810%, fixed 130/20000 = 0.650% — neither
  inflated. Verdict: **survived-conditional**, scoped to one null,
  one q = 0.80, one horizon (100), one adaptive policy, simulated
  Bernoulli outcomes.
- Adaptive targeting: arm B2, conditional probability 0.80 after an
  absent trial: e-process 3292/20000 = 16.460% vs nominal 5%
  (3.29×), fixed 445/20000 = 2.225% vs exact 0.590897% (3.77×) —
  both inflated. Verdict: **killed-under-adaptive-targeting**;
  confirmation tasks must come from the prespecified distribution,
  not be targeted from interim outcomes.
- Power control arm D (p = 0.80 iid, descriptive): e-process
  19985/20000 = 99.925%, fixed 12557/20000 = 62.785% (exact at
  p = 0.80: 62.964826%).
- `cargo test -p engine-complexity pcas_lc`: 13 passed, 0 failed;
  full `cargo test -p engine-complexity`: 226 passed, 0 failed,
  0 ignored (quoted from the source report; not re-run here).
  No code edited by that test.

## Edits

19 edits total — 10 in the matrix, 9 in the post-fixes report —
plus this new report (1 file created).

In `k1-k7-status-matrix-20261220.md` (10):

1. Header: K4(ii)/K6b update note naming the two source reports,
   verdicts in one line each, no killed claim resurrected.
2. §0 counts: 6/4/11 → 6 killed outright / 5 survived outright /
   9 untested / 1 split (K6b) = 21, plus expanded 7/6/9/1 = 23;
   K4 3/4 → 4/4, K6 2/4 → 3/4 addressed (split stated);
   historical counts kept and labelled.
3. K4(ii) row: "not run / untested" replaced with the prespecified
   criterion, 0/700 vs 0/720 at all 4 budgets, cell secondaries,
   `strict_distinct` within-battery scope (20/720 cross-battery
   duplicates), verdict survived-that-test, weak, not diversity
   proof.
4. K6b row: "not run / untested" replaced with the frozen split
   adjudication, 0-grep-hit literal finding, arm counts
   (777, 762, 3292 e-process; 113, 130, 445 fixed; all /20000),
   verdict untestable-literal / survived-conditional /
   killed-under-adaptive-targeting, no anytime claim.
5. §3 intro: installed docs wording now also behind on K4(ii)/K6b,
   not only K6d/K4(iii).
6. §3 locked-confirmation bullet: former K6a/K6b-untested wording
   labelled historical/as-found; current K6a untested, K6b split
   with counts, no anytime-valid claim.
7. §3 DIVERSITY bullet: qualification also predates K4(ii) test;
   weak survival + `strict_distinct` scope noted, no diversity
   claim restored.
8. §4 item 5 (diversity): "K4(ii) untested" replaced with
   survived-that-test weakly (0/700 vs 0/720, budgets 160–1280),
   stronger-specialist stereotypy still unknown,
   `strict_distinct` within-battery only (20/720).
9. §4 item 7 (PCAS-LC): "K6a/K6b untested" replaced with K6a
   untested + K6b split (16.460% vs 5% under targeting); no
   anytime claim; no adaptive targeting of confirmation tasks.
10. §5 cheapest next test: K6b and K4(ii) marked done with
    verdicts; former cheapest-remaining wording labelled
    historical; no cleanly locally testable untested clause
    remains (9 untested: K1b weakly local only, the other 8 need
    model calls).

In `k-status-matrix-post-fixes-20261220.md` (9): that file is the
record of the earlier post-fixes update, so its then-counts are
labelled historical rather than rewritten:

1. Banner at top: historical record, superseded in part; then-counts
   and then-untested K4(ii)/K6b labelled historical; current
   6/5/9/1-split = 21 and 7/6/9/1 = 23, K4 4/4, K6 3/4 addressed.
2. Counts heading labelled historical/superseded.
3. Counts bullet: closing historical/superseded label added.
4. Edit item 9 description: then K6a/K6b untested labelled
   historical, K6b now split.
5. Edit item 13 description: same labelling.
6. Edit item 14 description: then-remaining cheapest local untested
   K6b/K4(ii) labelled historical, both since run.
7. Docs-qualifications item 2 description: then K6a/K6b untested
   labelled historical, K6b now split.
8. Limits bullet: 11/21-untested / no-K-fully-adjudicated labelled
   historical; current 9/21 untested + 1/21 split, K4 4/4,
   K6 3/4 addressed.
9. Its own grep-verification paragraph: "current 6/4/11" relabelled
   then-current/historical, superseded per banner.

## Verification (grep)

Grep over both owned files for K4(ii)/K6b combined with
`untested|not run|cheapest|remaining|unknown`, plus the stale
phrases `K6a/K6b untested`, `11/21`, `K4 3/4`, `K6 2/4`,
`cheapest remaining`. Every remaining hit is explicitly labelled
in place as former / then / historical / as-found / superseded, or
is a current true statement (K6a remains untested; 9 untested
clauses; K6b-literal untestable). No unqualified stale
"K4(ii) untested" or "K6b untested" phrase remains in either owned
file. No tests were run by this task (docs only); test counts
quoted (17 passed 0 failed; 13 passed 0 failed; 226 passed
0 failed 0 ignored) are from the two source reports.

## Limits

- Docs-only consolidation: no code, generator, scorer or criterion
  changed here; no measurement re-run; no model/provider calls.
- K4(ii) survival is weak (specialist strict 0 everywhere including
  training; floor effect) and is not diversity proof; K4(i) and
  K4(iii-a) kills stand; general diversity claim stays killed.
- K6b-literal is untestable because no e-process exists in code —
  that is not a survival, and no anytime-valid/sequential claim may
  be stated. K6b-conditional survival is simulation-scoped (one
  null, one q, horizon 100, Bernoulli outcomes).
  K6b-under-adaptive-targeting is killed (16.460% vs 5%).
- K6a, K1b, K2b, K2c, K3a, K3b, K5b, K5c, K7b (9/21) remain
  untested; K6d-literal and all other killed verdicts stand.
- README/CHANGELOG/ARCHITECTURE/ROADMAP and DIVERSITY.md wording
  is now further behind this matrix (K4(ii)/K6b not reflected);
  refreshing them is their owners' work, not done here (not owned).
- All local and unuploaded; published copy unchanged until Mohamed
  orders an upload and it is read back.
