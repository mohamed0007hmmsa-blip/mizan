# K1–K7 kill-criteria status matrix — 2026-12-20

Local consolidation only. No upload, no model/provider calls, no code edits.
Prespecified criteria: `rust/research/syndrome-witness-prior-art-20261219.md`
§6 (lines 420–500; thresholds there are "illustrative defaults to
preregister", so every verdict below is against those defaults, not against
a separately preregistered protocol). Evidence reports consolidated:
`k1-k7-dynamic-attack-20261220.md`, `k2-k6-local-20261220.md`,
`k4-k5-local-20261220.md`, `k4i-surface-classifier-20261220.md`,
`k3-distance-difficulty-20261220.md`, plus a grep for `\bK[1-7]\b` over
`rust/research/`, `rust/README.md`, `rust/CHANGELOG.md`,
`rust/ARCHITECTURE.md`, `rust/ROADMAP.md`, `rust/docs/` (other hits:
`dual-cycle-witness-20261219.md`, `stale-claim-sweep-20261220.md`,
`docs-claims-audit-20261220.md` — see §4–§5).
Post-fix update (same day, local/unuploaded): three later reports
supersede the K6d, K4(iii) and C2 statements below —
`k6-lock-context-binding-20261220.md`,
`semantic-exact-duplication-20261220.md`,
`diversity-dual-k-namespace-fix-20261220.md`. Every post-fix number
below is re-read from those three reports; no verdict is changed
beyond what they support, and killed stays killed where they say so.
K4(ii)/K6b update (same day, local/unuploaded): two further reports
supersede the former K4(ii)-untested and K6b-untested statements —
`k4ii-empirical-test-20261220.md` (K4(ii) survived-that-test, weak
evidence, not diversity proof) and `k6b-empirical-test-20261220.md`
(K6b split verdict: untestable-literal / survived-conditional /
killed-under-adaptive-targeting; no e-process exists in code).
Every number for those two clauses below is re-read from those
reports; see `k-matrix-k4ii-k6b-update-20261220.md`. No killed
claim is resurrected by either result.

## 0. Counts

21 clauses total (K4(iii) and K7 split into the sub-clauses the evidence
reports actually adjudicated; K6 replication/shrinkage counted as 1 clause
as written). K6b's verdict is split three ways, so the clause-level
counts do **not** collapse into killed/survived/untested alone; the
split is stated explicitly and counted as its own bucket:

- **Killed outright: 6/21** — K1a, K2a, K4(i), K4(iii-a), K6d (literal;
  post-fix, see K6d row), K7a.
- **Survived-this-clause outright: 5/21** — K1c, K4(ii) (survived-that-
  test, weak evidence — see K4(ii) row), K4(iii-b), K5a, K6c.
- **Untested: 9/21** — K1b, K2b, K2c, K3a, K3b, K5b, K5c, K6a, K7b.
- **Split verdict: 1/21** — K6b = untestable-literal /
  survived-conditional / killed-under-adaptive-targeting. It is in
  none of the three buckets above; flattening it into any one of them
  would misstate the result.

Clause-level sum: 6 + 5 + 9 + 1 split = 21. Expanded to sub-verdicts
(K6b counted as its 3 parts, so 23 adjudication units): 7 killed
(6 outright + K6b-under-targeting) / 6 survived (5 outright +
K6b-conditional) / 9 untested / 1 untestable (K6b-literal) = 23.

Clause-tested tallies: K1 2/3, K2 1/3, K3 0/2, **K4 4/4** (K4(i)
killed, K4(ii) survived-that-test weakly, K4(iii-a) killed,
K4(iii-b) survived — fully adjudicated at clause level, with the
diversity claim still killed by K4(i)/K4(iii-a)), K5 1/3,
**K6 3/4 addressed** (K6b split as above, K6c survived, K6d
killed-literal; K6a still untested — so K6 is not cleanly 3/4
tested, one of the three is a split verdict), K7 1/2. Every other
K criterion remains not fully adjudicated. (Historical counts:
pre-post-fix 5 killed / 4 survived / 12 untested, K6 1/4; post-fix
6 / 4 / 11, K4 3/4, K6 2/4 — both superseded by the counts above.
The K6d untested → killed-literal change was per the K6d audit as
reported in `k6-lock-context-binding-20261220.md` §4; the K4(ii)
untested → survived-that-test and K6b untested → split-verdict
changes are per the two reports named in the header.)

## 1. Matrix

### K1 — syndrome vs violated-constraint list vs exact diff

| Clause | Prespecified threshold | Evidence (exact counts) | Verdict |
|---|---|---|---|
| K1a beyond radius | Kill/downgrade if >50% of real errors have weight > ⌊r/2⌋ | `k1-k7-dynamic-attack`: 19 pooled content-wrong replies (Muse in-agent 15, DeepSeek 4; 36 valid, 20 strict-wrong, 1 form-only). Beyond radius: r=3: 18/19=94.7%; r=5: 15/19=78.9%; r=7: 14/19=73.7%; r=9: 13/19=68.4%. Muse alone 15/15, 13/15, 13/15, 12/15; DeepSeek alone triggers only at r=3 (3/4). Wilson 95% at r=9 [46.0%, 84.6%] includes 50% | **killed** (signal fired on this sample; biased escalating-attack sample, small n — not a precise population rate) |
| K1b beats constraint list | Kill if syndrome decode does not beat violated-constraint list on cause-label accuracy / next-task prediction by ≥5 pp / AUC +0.03 | No cause labels and no next-task outcomes were ever collected; report states this clause explicitly untested | **untested** — partially local: adjudicated cause labels could be built over the existing 20 strict-wrong replies, but n=20 across 2 models/1 family cannot carry a 5 pp / +0.03 AUC decision; a decisive test needs fresh wrong replies with prespecified cause labels + next-task outcomes (model calls) |
| K1c miscorrection | Kill if syndrome confidently decodes to a wrong sparse pattern in >10% of wrong replies | 0/20 strict-wrong miscorrections at every r ∈ {3,5,7,9}, under both encodings (placement q=100003, binary q=67); in-radius exact recovery 1/20, 4/20, 5/20, 6/20; decoder validated on 588 checks | **survived-this-clause** — scoped: q>n forced by construction; safety does not transfer to a small-q blocking regime, which was not simulated |

Surviving K1 claim, exactly: exact recovery of sparse errors inside radius
plus compact fingerprint/index. Diagnosis of dense systematic errors is dead
on this evidence.

### K2 — shortcut solver success

| Clause | Prespecified threshold | Evidence | Verdict |
|---|---|---|---|
| K2a algorithmic check-only recovery | Kill/downgrade if check-only algorithmic recovery is exact (then checks must be hidden or rank-limited by design) | `k2-k6-local`: pin+syndrome system solved exactly by plain Gaussian elimination in 135/135 instances (50+25+15+25+20 across 5 configs); pinning alone 135/135 (triangular by design); syndrome checks alone 0/50, 0/25, 0/15 at r<n (nullity 6/14/26), but 45/45 exact once r≥n (25/25 at n=r=8, 20/20 at n=r=16). Rank-limited truncation enumerated: solution counts 16807, 2401, 343, 49, 7, 1 = 7^(5−r′) | **killed** — as K2 itself anticipated: the equation system must stay scorer-private or rank-limited. Current leakage scan: "syndrome" in 4 files, all inside `engine-complexity`; 0 occurrences in CLI dispatch and in prompt generation. Hazard stands: `Puzzle` is documented "the part that may be presented" while carrying `a,b,checks` |
| K2b model check-only accuracy | Kill if model accuracy check-only is within 5 pp of full-prompt accuracy | Not run | **untested** — needs model calls (same tasks, full vs checks-only vs rules-only vs permuted-coordinates) |
| K2c removing rules | Kill if removing intended rules drops model accuracy <5 pp | Not run | **untested** — same model-call ablation as K2b |

### K3 — distance vs difficulty

| Clause | Prespecified threshold | Evidence | Verdict |
|---|---|---|---|
| K3a flat/improving accuracy with larger r | Kill difficulty claim if accuracy is flat or improves with larger r after holding size/chain/coupling/prompt length constant | `k3-distance-difficulty`: field inventory over 11 task/result files found 0 files with any r/d/redundancy/minimum-distance/chain-length/coupling field; no existing run varied r under controls | **untested** — needs new tasks varying r at fixed size/chain/coupling/prompt length + model calls. Not locally testable on existing data |
| K3b correlation ranking | Kill if correlation of d with difficulty is weaker than chain length/coupling | d does not exist in the data; proxies are collinear: level/size/symbols/rule-count pairwise Spearman ρ=1.0 over 21 dynamic-attack tasks, weakest pair among 7 predictors \|ρ\|=0.923278, so no ranking is identifiable. Descriptive only: DeepSeek level-vs-content-error ρ=0.566426 (n=21), Muse in-agent ρ=0.606915 (n=15) | **untested** — same controlled r-varying model run as K3a, with chain length/coupling varied independently of r |

Per K3's own fallback: difficulty labels come from empirical calibration
only. No distance=difficulty claim may be stated.

### K4 — stereotypy

| Clause | Prespecified threshold | Evidence | Verdict |
|---|---|---|---|
| K4(i) surface classifier | Kill/downgrade diversity claim if family AUC ≥0.9 from surface features | `k4i-surface-classifier`: 240 battery tasks, 8 families, 44 surface features, stratified 5-fold CV. Macro one-vs-rest AUC 0.999907; all 8/8 families ≥0.999524 (min symmetry_tiling, max 1.0 in 5/8); accuracy 239/240=99.5833% vs majority baseline 37/240=15.4167% | **killed** — scoped: families have deliberately different prompt formats, so this proves surface format identifies family, not that within-family tasks/reasoning repeat. Whether format separability should count against "diversity" is a claim-wording decision, but as K4(i) is written it fires under both macro and any-family readings |
| K4(ii) specialist + transfer gap | Kill if a small specialist reaches ceiling (e.g. 90%) with modest samples and transfer gap to matched nonlinear/held-out-family tasks is large (e.g. ≥20 pp) | `k4ii-empirical-test-20261220.md`: prespecified ceiling = strict exact-task accuracy ≥90%, modest = ≤1280 training tasks (budgets 160/400/800/1280), kill requires BOTH ≥90% in-distribution AND ≥20 pp strict transfer gap at the same budget; 6 block-format families, 3 folds (2 families held out per fold, every family held out once), sizes 13/17/25, ~200k-parameter embedding-bag MLP specialist, cross-split exact duplicates removed before scoring (20/720 in-distribution test prompts duplicated the train pool across batteries, all tiling; denominator 700). Pooled strict: in-distribution 0/700 and held-out 0/720 at **every** budget (160, 400, 800, 1280); strict gap 0.0 pp at every budget; sample complexity to 90% strict not reached ≤1280. Train strict also 0/160, 0/400, 0/800, 0/1280 in every fold. Secondary cell accuracy (never part of the verdict): in-distribution 123795/255340 = 48.4824% (160) → 164127/255340 = 64.2778% (1280); held-out 86209/259920 = 33.1675% → 116115/259920 = 44.6734%; descriptive cell gap 20.63 pp at 800, 19.60 pp at 1280 — not retrofitted into the verdict. `strict_distinct`: all 18 pools internally distinct (0 collisions), yet the 20 cross-battery duplicates above still occurred, so it guarantees within-battery distinctness only — it does not prevent train/test duplication across batteries, enlarge the task space, or block template learning. Finite-space pressure: tiling 13/single/+ exhausted strict-distinct at slot 112 of 320; tiling train pool skipped 503 seeds, held pool skipped 68. `cargo test -p engine-complexity diversity`: 17 passed, 0 failed; no code edited | **survived-that-test — weak evidence, not diversity proof** — scoped exactly to this specialist, these 6 families, this profile and the ≤1280 cap: neither kill condition fired because the specialist never reached exact-solution competence at all (0 strict everywhere, including training), so "did not reach ceiling" may say more about this embedding-bag MLP and the budget cap than about task stereotypy. A stronger specialist, larger budget or more epochs is a different, still-open K4(ii) test. The strict 0/700 vs 0/720 gap is a floor effect, uninformative about transfer at this competence level. K4(i) and K4(iii-a) kills stand unchanged; no general diversity/non-stereotypy claim is restored |
| K4(iii-a) exact duplication | Kill if duplication rate exceeds prespecified bound (report prespecified: exact prompt-duplicate pairs >0) | `k4-k5-local`: 240 tasks, 28680 pairs, 60 exact prompt-duplicate pairs, 220 distinct prompts, 219 distinct ideals; all 60 pairs inside semantic (36 tasks, 16 distinct prompts, 15 distinct ideals, 60/630 within-family pairs); other 7 families 0 exact-duplicate pairs in 204 tasks. Historical: `k4-k5-local` root cause read from source: semantic battery branch switches on `seed % 3`, glyph fixed to «ي», word always PROOF, size/content do not enter. Post-fix (`semantic-exact-duplication-20261220.md`): before the placement fix, fresh seed_start 900241 had exact-duplicate pairs 1/28680 (seeds 900279 and 900435, both «ن» 17×17 `+`) and seed_start 900001 had 0/28680; expected exact-duplicate pairs per 240-task sample ≈0.377. After the seed-placement fix in `semantic.rs` only: 900241 exact 0/28680 (was 1), 900001 exact 0/28680 (unchanged), expected ≈0.00651 pairs per 240, ~58× lower; distinct semantic prompts per (size, symbol) at 17: 19901 → 1292454. `cargo test -p engine-text`: 83 passed, 0 failed (3 new) | **killed — stays killed, partially fixed** — historical kill scoped to the semantic family in battery mode with collisions allowed, on binary sha256 `572ed20b…`. The placement fix reduces exact duplication ~58× in expectation but does **not** make it impossible (finite space; same content at same origin still possible, e.g. 1/99 for «ن» at 17×17 given the same content draw), so the >0 kill rule can still fire on a future sample at expected rate ~0.00651 pairs per 240 instead of ~0.377. Guaranteeing zero needs battery-level `strict_distinct` or larger glyph/word pools, not done. Semantic ruler changed: placement is now part of the task, so semantic scores before/after are not the same ruler and not comparable seed-for-seed. See C1 (resolved/superseded) |
| K4(iii-b) near duplication | Kill if near-duplicate pairs (token-set Jaccard ≥0.90) >5% of all pairs | Historical: 1290/28680 pairs = 4.4979%, below 5%; descriptively 201/240 tasks (83.75%) have a nearest neighbour ≥0.90; within identical (family,size,content,symbol) 191/252 pairs (75.79%). Post-fix (`semantic-exact-duplication-20261220.md`): fresh seed_start 900241 near pairs 1187/28680 = 4.1388% (was 1206/28680 = 4.2050% before the fix); seed_start 900001 near 1156/28680 = 4.0307% (was 1186/28680 = 4.1353%); both below the 5% bound | **survived-this-clause** — one surface metric, inflated by shared template boilerplate; near-duplication barely moved (4.2050% → 4.1388% fresh) because placement changes only the stated coordinates; survival here is not diversity proof, and the semantic skeleton narrowness is not addressed by the placement fix |

### K5 — puncture/ambiguity probe

| Clause | Prespecified threshold | Evidence | Verdict |
|---|---|---|---|
| K5a enumeration count | Kill if enumerated solution count ≠ q on >0 punctured instances without a stated condition | `k4-k5-local`: 18 instances, 99 single-pin punctures, 15,603,198 assignments enumerated; checks excluded: 99/99 counts exactly q, nullity 1 in 99/99, 0 mismatches. Checks retained (descriptive): 80/81 count 1 at r≥1, 1/81 count q — checks recover the punctured pin, as §3.4 warned | **survived-this-clause** — textbook rank-nullity, adds no novelty; the q-fold claim holds only with checks removed/neutralised, and that condition must be stated wherever the probe is described. Mirror implementation, not a call into compiled Rust |
| K5b underdetermination recognition | Kill if models' recognition does not beat the forced-guess 1/q baseline interpretation | Not run | **untested** — needs model calls under a declared acceptance class (any-member / enumerate / declare-underdetermined), checks neutralised per K5a |
| K5c false-impossibility controls | Kill if false-impossibility rate on unpunctured controls is comparable to "correct" ambiguity claims | Not run | **untested** — same model run as K5b, with unpunctured controls |

### K6 — PCAS-LC confirmation replication

| Clause | Prespecified threshold | Evidence | Verdict |
|---|---|---|---|
| K6a replication/shrinkage | Kill/downgrade if confirmation replication rate is near chance, or confirmation effect <50% of discovery with CI including 0 | No prespecified discovery→confirmation run exists in any report | **untested** — needs prespecified weakness hypothesis, discovery budget, confirmation distribution/n/threshold fixed before discovery, then model calls on both sets |
| K6b sequential calibration | Kill if e-process null calibration shows Type-I inflation under the actual adaptive generation procedure | `k6b-empirical-test-20261220.md`, split adjudication frozen before running, never merged. **Literal:** `pcas_lc.rs` implements no e-process, no alpha, no null and no sequential/optional-stopping rule — fixed-horizon confirmation only (exactly the locked budget, exactly the derived seeds, confirm iff rate ≥ predeclared threshold; module doc: "deliberately non-statistical", "claims no significance level"); grep for `anytime\|e-process\|e-value\|sequential` over README/ARCHITECTURE/CHANGELOG/ROADMAP/docs/`pcas_lc.rs`: 0 hits; no in-repo caller wires `pcas_lc` to `adaptive.rs`/`diagnostic`/`error_patterns`. **Conditional calibration:** prespecified simulation, 20000 replications per arm, null p_t ≤ p0 = 0.50, nominal alpha 0.05, e-process factors 1.6/0.4 (q = 0.80 vs p0 = 0.50), reject iff E_t ≥ 20 at any t ≤ 100; implemented fixed rule n = 20, confirm iff ≥16 (exact Type-I at p0 = 0.50: 6196/1048576 = 0.00590897). Arm A iid null: e-process 777/20000 = 3.885% vs nominal 5% (not inflated), fixed 113/20000 = 0.565% vs exact 0.590897% (not inflated). Arm B1 adaptive with conditional null kept: e-process 762/20000 = 3.810%, fixed 130/20000 = 0.650% (neither inflated). **Adaptive targeting:** arm B2, conditional probability raised to 0.80 after an absent trial (targeted/escalated next task): e-process 3292/20000 = 16.460% vs nominal 5% (inflated, 3.29×), fixed 445/20000 = 2.225% vs exact 0.590897% (inflated, 3.77×). Power control arm D (p = 0.80 iid, descriptive): e-process 19985/20000 = 99.925%, fixed 12557/20000 = 62.785% (exact at p = 0.80: 62.964826% — the fixed rule carries no alpha as a test of "rate ≥ 80%"). `cargo test -p engine-complexity pcas_lc`: 13 passed, 0 failed; full package 226 passed, 0 failed, 0 ignored; no code edited | **split verdict — untestable-literal / survived-conditional / killed-under-adaptive-targeting** — (a) literal: there is no implemented e-process claim to calibrate, so K6b-literal is **untestable**, not survived; **no anytime-valid/sequential claim may be stated for PCAS-LC** until an e-process with a declared null and conditional e-values exists in code. (b) conditional: under the stated separated null, neither iid nor conditional-null-preserving adaptive generation inflated Type-I for the canonical e-process or the fixed rule — adaptivity per se does not break calibration; scope is one null, one q, one horizon (100), one adaptive policy, simulated Bernoulli outcomes, not real tasks/models. (c) targeting: **killed** for that interpretation — confirmation tasks must be drawn from the prespecified distribution, not adaptively targeted from interim confirmation outcomes; discovery escalation/targeting and confirmation must stay separate, or genuine conditional e-values must be constructed. The `LockContext` v2 bound lock constrains seed/context substitution but does not by itself prove the generator did not adapt per-trial task choice within the declared context. K6a remains untested; K6c survived and K6d-literal killed stand unchanged; no sequential claim is resurrected |
| K6c certificate fuzzing | Kill if any invalid certificate is accepted (must be rejected 100%) | `k2-k6-local`: syndrome `verify_unique` mirror fuzz: 0 accepted-invalid of 470 ground-truth-invalid mutations (480 mutations, 30/30 valid controls accepted); real CLI core-task checker: 0/84 invalid-by-construction mutations accepted, 10/10 valid controls accepted. Seed change accepted 10/10 and rule-order swap 10/10 — certificate binds rules+ideal, not SEED/TASK; scope note, not invalid acceptance | **survived-this-clause** — mirror half is weaker (mirror checker and ground truth are the same statement; a Rust-checker bug would not be caught); CLI half used a prebuilt binary that may lag source |
| K6d commitment grinding | Kill if an operator can grind seeds/plans undetectably within the stated protocol | Post-fix (`k6-lock-context-binding-20261220.md`): the K6d audit found the lock bound only pattern description, threshold, direction, budget and declared discovery seeds — no engine/generator version, family mix, size/difficulty, or seed-derivation rule (family composition grindable: symmetry share 0.20–0.85 vs median 0.50 over 200 candidate locks). Partial fix in `pcas_lc.rs` only: versioned `LockContext` v2 binding (`lock_hypothesis_bound`/`confirm_bound`, legacy path labeled legacy/unbound); 12/12 context substitutions rejected as `ContextMismatch` under the bound lock (12/12 invisible under legacy), 2/2 version substitutions rejected at lock and confirm, 20/20 malformed contexts rejected at lock and confirm; `pcas_lc` tests 13/13 (10 pre-existing + 3 new), `cargo test -p engine-complexity` 223 passed, 0 failed, 0 ignored. No in-repo caller outside `pcas_lc.rs` was migrated | **killed (literal) — stays killed, partially fixed** — post-lock context substitution is now mechanically rejected, but **pre-lock grinding is still not prevented**: without public randomness after commitment, external pre-registration, or a prior-lock registry, an operator can still search candidate hypotheses and contexts offline and lock only the best-looking combination, undetectably. The report states explicitly: "The K6d-literal kill therefore stands"; binding does not resurrect a grinding-resistant locked-confirmation claim, does not prove the declared context strings truthfully describe the actual generator, and the fingerprint is not a cryptographic commitment |

### K7 — cross-model error-pattern similarity validity

| Clause | Prespecified threshold | Evidence | Verdict |
|---|---|---|---|
| K7a syndrome similarity vs exact e | Kill syndrome-similarity claim if it does not beat chance or loses to exact error vector e; then syndrome is demoted to index/hash | `k1-k7-dynamic-attack`, 15 shared tasks, 360 coordinates: exact-e cosine 0.0463, Jaccard 0.0043 (Muse 233 error coordinates, DeepSeek 2, overlap 1; strict 0/15 vs 14/15). Syndrome fingerprint agreement 0/105 components under both evaluation-point choices — saturates at 0, no magnitude, basis-dependent. Extra (not a prespecified K7 clause, same report): coarse (position,form) label cosine 0.9701, non-exclusive 0.9806 — killed as a magnitude/similarity measure | **killed** — syndrome similarity demoted to fingerprint/index; all similarity analysis uses exact e / magnitude-aware rates |
| K7b held-out prediction | Similarity (syndrome vs exact e vs semantic labels) must predict held-out behaviour: same model on fresh families, model-identity classification, correlated failure on external tasks | Report states explicitly: 2 models and 15 shared tasks cannot test this | **untested** — needs ≥3 models (identity classification is meaningless at 2) with matched tasks across ≥2 family sets, one held out; model calls required. No positive similarity-validity claim survives until then |

## 2. Contradictions and tensions between reports

- **C1 — K4(iii-a) kill vs K4(i) sample (material).** Same profile,
  same seed_start 900001, same count 240, same `--allow-collisions`:
  `k4-k5-local` (binary sha256 `572ed20b…`) got 220 distinct prompts,
  60 duplicate pairs, engine collisions 21; `k4i-surface-classifier`
  (binary sha256 `a2690f1a…`) got 240 distinct prompts, 0 collisions.
  Both cannot describe the same binary. The K4(i) report discloses this
  and its deduplication check was therefore vacuous.
  **Resolved/superseded post-fix:** K4(iii) was re-run on the current
  binary and then partially fixed. Evidence re-read from the three
  post-fix reports: current-binary rerun exact-duplicate pairs
  0/28680 on the original 240-task sample and 1/28680 on the
  prespecified fresh-seed 240-task sample (one semantic pair), near
  1186/28680 = 4.1353% (original) and 1206/28680 = 4.2050% (fresh),
  semantic skeleton-B distinct 26/36 (original) and 21/36 (fresh)
  (`diversity-dual-k-namespace-fix-20261220.md` §1). The semantic
  placement fix then gave exact 0/28680 on both samples (900241 was
  1/28680, 900001 was 0/28680), near 1187/28680 = 4.1388% fresh and
  1156/28680 = 4.0307% original, expected exact pairs ~0.377 →
  ~0.00651 per 240 (~58× lower, not impossible)
  (`semantic-exact-duplication-20261220.md`). So K4(iii-a)'s kill is
  proven historically (60 pairs older binary; 1/28680 fresh
  pre-placement-fix) and **stays killed**; the current samples show
  0 exact pairs but exact duplication is not eliminated in general.
  Note K4(i)'s skeleton analysis still finds semantic weakest:
  26/36 distinct digit+symbol-masked skeletons (72.22%), largest
  group 9/36 — "duplicates reduced" does not close the
  semantic-diversity question, and the semantic ruler changed
  (placement now part of the task; before/after scores not
  comparable seed-for-seed).
- **C2 — K-label namespace collision: RESOLVED post-fix.**
  `dual-cycle-witness-20261219.md` formerly defined a *different*
  K1–K7 list at lines 128–138 (exact prior art; greedy/statistical
  leak; margin/gap prediction; cycle-regret profile vs Hamming+gap;
  multilayer collapse; presentation-layer hiding; cross-family
  deviation-profile transfer). Per
  `diversity-dual-k-namespace-fix-20261220.md` §2: 7 label
  occurrences renamed, exactly 1 each of K1, K2, K3, K4, K5, K6, K7
  → DC-K1 … DC-K7, now at lines 140–150; a historical rename note at
  lines 128–138 states rename only, criteria and wording unchanged,
  none of DC-K1 through DC-K7 adjudicated, not counted in the
  syndrome-witness list's 21 clauses, local and unuploaded.
  Verification in that report: bare K1–K7 lines remain only at lines
  129, 131, 136, all inside the rename note; bare K outside the note
  = 0 lines; DC-K counts DC-K1 3, DC-K2 1, DC-K3 1, DC-K4 1, DC-K5 1,
  DC-K6 1, DC-K7 3. None of those 7 dual-cycle clauses has a verdict
  in any later report (the file's own empirical notes — Hungarian
  recovers witness 200/200, greedy 0/200 — touch its DC-K2/DC-K6
  territory but adjudicate nothing); renaming creates no verdicts.
  They are **not** counted in the 21 above. Bare "K3"/"K6" now
  unambiguously means the syndrome-witness list in that file; cite
  the dual-cycle list only as DC-K1 … DC-K7 (lines 140–150).
- **C3 — K1 pooled vs per-model.** Pooled kill (13–18/19 beyond radius)
  is driven by Muse in-agent replies (12–15/15 beyond radius); DeepSeek
  triggers only at r=3 (3/4). Reports state this correctly, but any
  summary quoting only the pooled fraction overstates uniformity across
  models. README's demotion paragraph does state the pooled denominator
  and caveats; keep it that way.
- **C4 — K4(i) kill vs within-family skeletons.** K4(i) fires at AUC
  0.999907 while skeleton-B distinct ratios are 1.0 in 6/8 families,
  34/37 pyramid, 26/36 semantic. Not a numerical contradiction — the
  clause as written measures format separability, the skeletons measure
  within-family repetition — but citing K4(i)'s kill as "tasks are
  stereotyped" without the scope note would contradict the same
  report's skeleton evidence.
- **C5 — Threshold provenance.** §6 thresholds are labelled illustrative
  defaults; K4(iii)'s exact-duplicate bound (>0) and near-duplicate
  bound (5%) were prespecified in the script header, not in §6 (which
  says only "exceeds prespecified bound"). Verdicts are therefore
  against defaults chosen before each run, which is honest, but they
  are not one preregistered protocol across all 21 clauses.

## 3. Claims in README/docs/research that overstate K status

Listed only; nothing edited. Grep result first: outside `rust/research/`,
the only K mentions in user-facing docs are K1/K7 (`rust/README.md:241`,
`rust/README.md:662`, `rust/README.md:667`, `rust/README.md:674`,
`rust/ARCHITECTURE.md:209`, `rust/CHANGELOG.md:26–32`). **K2, K3, K4, K5,
K6 appear 0 times in README/CHANGELOG/ARCHITECTURE/ROADMAP/docs** — so
the K2 exact-recovery hazard, both K4 kills, and K6's then-untested
clauses were invisible to a docs reader. (As-found state: the docs
qualifications in `docs-k-status-qualifications-20261220.md` then
added K2–K6 status to the owned docs at the pre-post-fix 5/4/12
counts; post-fix, K6d is killed-literal and K4(iii) is partially
fixed, and since then K4(ii) survived-that-test weakly and K6b got
its split verdict (untestable-literal / survived-conditional /
killed-under-adaptive-targeting; no e-process exists in code), so
that wording in README/CHANGELOG/ARCHITECTURE/ROADMAP is again
behind this matrix until its owners update it — not edited
here. DIVERSITY.md and the dual-cycle file were fixed by their
owner; see the two bullets below.)

- `rust/README.md:651–653` — "The same deviation profile drives relative
  scoring, two-model pattern comparison, single-model consistency, and
  targeted generation/escalation." Stated without the K1a/K7a demotion
  scope in the same paragraph (demotion follows at line 662, covering
  syndrome decoding/similarity only). Two-model comparison via deviation
  profile is exactly what K7a killed for syndrome and K7b leaves
  untested for every similarity variant.
- `rust/README.md:241` and `rust/ARCHITECTURE.md:212` and
  `rust/CHANGELOG.md:37–42` — "deviation witness + locked confirmation",
  "locked-hypothesis confirmation (disjoint confirmation seeds)",
  "syndrome-coded witness generation with locked confirmation …
  deviation profiles for relative scoring, model comparison, consistency
  and targeted generation." As found, no caveat that K6a/K6b/K6d were
  untested (3/4 clauses); "locked confirmation" read as a validated
  protocol, while the evidence supported only K6c (0/470 mirror +
  0/84 CLI invalid certificates accepted). Current status (the
  K6a/K6b-untested wording above is historical, as-found): K6a still
  untested; K6b split — untestable-literal (no e-process, alpha,
  null or sequential rule exists in `pcas_lc.rs` or the docs, 0 grep
  hits), survived-conditional (iid 777/20000 = 3.885% and
  conditional-null-preserving adaptive 762/20000 = 3.810% vs nominal
  5%), killed-under-adaptive-targeting (3292/20000 = 16.460% vs 5%
  nominal; fixed rule 445/20000 = 2.225% vs exact 0.590897%);
  K6d killed-literal with partial `LockContext`
  binding (12/12 context substitutions rejected; pre-lock grinding
  still not prevented), K6c survived — so locked confirmation is
  still not a validated weakness-confirmation protocol, and no
  anytime-valid/sequential claim may be stated for it. CHANGELOG's
  demotion bullet (lines 26–32) covers K1/K7 only.
- `rust/crates/engine-complexity/DIVERSITY.md` — formerly line 112,
  "now has measured, enforced diversity," against K4(i) killed
  (AUC 0.999907) and K4(iii-a) killed (60 duplicate pairs older
  binary, all semantic). **Fixed by its owner post-fix**
  (`diversity-dual-k-namespace-fix-20261220.md` §1): the sentence was
  replaced, now lines 111–129, with a scoped qualification keeping
  the stratified-batch facts (240/240 issued, 0 exact duplicates,
  206 structural fingerprints, 45 combinations, families 6/6, rule
  kinds 11/11, 0.90 pairwise-similarity ceiling enforced) and adding
  the K4(i) limit (macro AUC 0.999907, 239/240 correct), the K4(iii)
  current-binary figures then measured (exact 0/28680 original,
  1/28680 fresh; near 1186/28680 = 4.1353% original,
  1206/28680 = 4.2050% fresh, both below 5%; semantic skeleton-B
  distinct 26/36 original, 21/36 fresh), marked local/unuploaded.
  Note that qualification predates the semantic placement fix
  (exact 0/28680 both samples after; near 4.1388% fresh), so its
  K4(iii) numbers are now the pre-placement-fix measurement, not
  current. It also predates the K4(ii) test: K4(ii) survived-that-
  test weakly (strict 0/700 vs 0/720, budgets 160–1280) and
  `strict_distinct` proved within-battery only (20/720 cross-battery
  duplicates removed), neither of which restores a general
  diversity claim. The file's 0-duplicates stratified figure remains a
  different generation path from the battery semantic branch.
- `rust/README.md:817–828` — observable error-pattern similarity %
  (0.4 outcome + 0.3 Bray-Curtis + 0.3 Jaccard). Honestly labelled
  "weights are a declared reporting choice, not a measured quantity"
  (line 826), so not an overclaim as written; flagged because K7b
  (held-out prediction validity) is untested, so the % must stay a
  descriptive reporting number and never be cited as validated
  similarity. Same for the "general observable error-pattern law
  candidate" wording at lines 837–840 — "candidate" is doing the work;
  keep it.
- `rust/research/dual-cycle-witness-20261219.md` — the second list,
  formerly K1–K7 at lines 128–138, **renamed DC-K1 … DC-K7 at lines
  140–150** with the rename note at lines 128–138 (C2 resolved; see
  §2). Cite it only as DC-K1 … DC-K7; bare K1–K7 is the
  syndrome-witness list counted in §0.
- Correctly scoped, for the record: `rust/README.md:662–676` K1/K7
  demotion (exact pooled counts 18/19→13/19, 0 miscorrections,
  caveats stated), `rust/ARCHITECTURE.md:209` "(fingerprint/index after
  K1 demotion)", `rust/CHANGELOG.md:26–32`. `docs-claims-audit` item 8
  and `stale-claim-sweep` already record the K1/K7 demotion as applied;
  neither mentions K2/K4.

## 4. What must stay demoted given current K status

Headline ruler: unchanged by any K verdict (all K clauses are diagnostic/
protocol claims; no report touches headline scoring). The following
diagnostic/protocol claims must stay demoted or unstated:

1. **Syndrome decoding as error diagnosis** — demoted to sparse-error
   exact recovery inside radius + fingerprint/index (K1a killed 13–18/19
   beyond radius; K1c survival 0/20 miscorrections is safety, not
   diagnostic power). Exact error vector e is the diagnostic object;
   form reported separately (1/20 strict-wrong was form-only, syndrome
   zero).
2. **Syndrome similarity and coarse-label cosine as similarity** — dead
   (K7a; cosine 0.9701 vs exact 0.0463). Observable similarity % stays
   descriptive-only until K7b is tested with ≥3 models and held-out
   families.
3. **Checks/pinning system as presentable task material** — must stay
   scorer-private or rank-limited (K2a killed, 135/135 exact recovery;
   checks alone exact at r≥n, 45/45). The `Puzzle` "may be presented"
   documentation is a live hazard, not a feature, until K2b/K2c model
   ablations exist — and even then only in the ablated configuration.
4. **Distance = difficulty** — unstated (K3 0/2 tested). Difficulty
   labels from empirical calibration only.
5. **General diversity / non-stereotypy claim** — killed as worded
   (K4(i) AUC 0.999907; K4(iii-a) 60 exact-duplicate pairs in semantic
   on the older binary, 1/28680 fresh pre-placement-fix). Post-fix:
   exact 0/28680 on both measured samples after the semantic
   placement fix, expected exact pairs ~0.377 → ~0.00651 per 240
   (~58× lower, not impossible; >0 kill rule can still fire), near
   1187/28680 = 4.1388% fresh. At most: scoped claims per
   family/path with exact counts (7/8 families 0 exact duplicates in
   204 tasks on that binary; skeleton-B distinct 1.0 in 6/8 families
   on the newer one; semantic skeleton-B distinct 26/36 original,
   21/36 fresh), and semantic diversity explicitly open (C1
   resolved as a measurement contradiction, not as a diversity
   proof; semantic ruler changed by placement). K4(ii) has now been
   tested once and survived-that-test weakly (strict 0/700
   in-distribution and 0/720 held-out at every budget 160–1280;
   the specialist never solved even a training task exactly), which
   is not diversity proof: trainability/transfer stereotypy under a
   stronger specialist or larger budget remains unknown, not absent.
   `strict_distinct` is within-battery only (18/18 pools internally
   distinct, yet 20/720 cross-battery train/test duplicates had to
   be removed), so it must not be cited as preventing train/test
   duplication or template learning.
6. **Puncture probe as ambiguity measurement** — counting identity
   stands only with checks neutralised (99/99 = q excluded; 80/81 = 1
   retained); measurement validity (K5b/K5c) untested, so no claim
   that the probe measures ambiguity recognition vs refusal style.
7. **PCAS-LC / locked confirmation as validated weakness confirmation**
   — demoted to discovery heuristic + certificate hygiene (K6c survived
   0/470 + 0/84; K6a untested; K6b split — untestable-literal
   because no e-process/alpha/null/sequential rule exists in code,
   survived-conditional, killed-under-adaptive-targeting at
   3292/20000 = 16.460% vs 5% nominal; K6d killed-literal, partially
   fixed by `LockContext` v2 binding: 12/12 context substitutions,
   2/2 version substitutions and 20/20 malformed contexts rejected,
   but pre-lock grinding still not prevented and no in-repo caller
   migrated to the bound path). No anytime-valid/sequential claim
   may be stated, and confirmation tasks must not be adaptively
   targeted from interim outcomes. "Proof-carrying" must not lend
   the empirical weakness claim formal weight.
8. **Novelty** — unchanged from §5 of the prior-art note: combination/
   protocol only, components classical; K-status gives no support to
   any first/only/mechanism claim, and K1a/K7a actively weaken the
   diagnostic half of the combination claim.

## 5. Cheapest next local test

Done since this section was written (post-fix): the K4(iii)
current-binary re-run (exact 0/28680 original, 1/28680 fresh;
near 4.1353% original, 4.2050% fresh) and the semantic placement
fix (exact 0/28680 both samples; near 4.1388% fresh, 4.0307%
original; expected exact pairs ~0.00651 per 240, not impossible),
and the K6d commitment-grinding audit + partial `LockContext`
binding (K6d-literal kill stands; pre-lock grinding not prevented).
C1 and C2 are resolved as stated in §2; neither resolution
resurrects a killed claim.

Also done since (same day): K6b e-process calibration simulation
(split verdict — untestable-literal / survived-conditional /
killed-under-adaptive-targeting; no e-process exists in code) and
K4(ii) small-specialist training + transfer gap (survived-that-test,
weak evidence: strict 0/700 vs 0/720 at every budget 160–1280).
The former "cheapest remaining: K6b, then K4(ii)" wording is
historical and superseded by those two reports.

No cleanly locally testable untested clause remains: the 9 untested
clauses are K1b (only weakly local — n=20 existing wrong replies,
no cause labels, cannot carry a 5 pp / +0.03 AUC decision) and
K2b/K2c, K3a/K3b, K5b/K5c, K6a, K7b, which all require model calls
and are out of scope for a local iteration. Stronger-specialist
K4(ii) retests and a real conditional-e-value construction for K6b
would be new tests/features, not completions of the current ones.
Battery-level `strict_distinct`
enforcement or larger glyph/word pools (to make exact duplication
impossible rather than ~58× rarer) and caller migration to
`lock_hypothesis_bound`/`confirm_bound` are code changes for their
owners, not done here.
