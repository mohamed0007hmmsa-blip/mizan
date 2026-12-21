# K remaining 9 clauses — local adjudication attempt — 2026-12-21

Local only, NOT published. No model/provider calls (Sol wave 2
provider 503 = no-data, DeepSeek rate-limited; neither probed), no
upload, no bayes files touched, no Lean touched, no Rust code
edited. New files only: `tools/k_remaining_local_audit.py`,
`tools/test_k_remaining_local_audit.py`, and this note. The stale
`research/publish-evidence-20261221.json` was not refreshed.

## الخلاصة بالعربي

- التسع بنود غير المختبرة (K1b وK2b وK2c وK3a وK3b وK5b وK5c
  وK6a وK7b) ما فيش ولا واحد فيهم يقدر يتحسم محليًا بالبيانات
  المحفوظة، وده اتقاس بالأرقام مش اتقال كرأي.
- السبب واحد في الكل: كل بند محتاج أذرع أو نماذج أو نتائج مش
  موجودة أصلًا في المحفوظ. أذرع الاستئصال والتأكيد والثقب:
  صفر صف من 155 ملف نتائج محفوظ.
- أقرب حاجتين للاختبار المحلي اتفحصوا واترفضوا كحسم: K1b عنده
  29 رد غلط صالح بالكتير من 400 مطلوب، وK7b عنده 40 مهمة مشتركة
  بين 3 نماذج بس من عيلة واحدة ومن غير عيلات محجوبة.
- الحكم ما اتغيرش في ولا بند: 6 مقتول / 5 ناجي / 9 غير مختبر /
  1 منقسم، المجموع 21. المصفوفة ما اتعدلتش لأن ما فيش حكم اتغير.
- ما لقيناش ادعاء زايد في الوثائق الأربع يستاهل إصلاح: صفر سطر
  ادعاء من غير قيد، و25 سطر بيقولوا صراحة إن البنود غير مختبرة.
- أرخص خطوة جاية لسه K5b+K5c مع بعض بـ720 مكالمة، وبعدها
  K3a/K3b بـ800، والمجموع المشترك للكل 6880 مكالمة. دي مكالمات
  نموذج، مش شغل محلي، وفيه قرارات تصميم مفتوحة قبلها.

## Method and prespecification

Criteria were read verbatim from
`k1-k7-status-matrix-20261220.md` and
`k-matrix-k4ii-k6b-update-20261220.md`, and the frozen designs and
call counts from `k-remaining-model-protocols-20261220.md` §11
(standalone 8000 calls, joint 6880). Before the audit script was
run, its header froze the operationalisation: a clause may change
verdict from saved data alone only if the saved rows already realise
the frozen design (arms, models, n, held-out split); anything less
leaves the verdict **untested**, and code/doc greps are precondition
and overclaim checks that can never kill or save a clause by
themselves. Honesty note: the matrix §5 statement "no cleanly
locally testable untested clause remains" was already known, so this
round re-verifies that statement against current code and current
saved data (including Sol all-branches, which postdates parts of
the matrix) rather than discovering it blind. Bayes state was
re-verified by grep only: `SelectorKilled`/`ForbiddenPurpose` gates
exist in `bayes_select.rs`; the wiring note's measured disablement
(probe reduction 10.21%/11.60% < 15%, held-out log-loss 1.578 vs
base-rate 1.011) was not re-run and no bayes file was edited.

Audit scope, exact: 78 Rust files under `crates/`, 4 doc files
(README, ARCHITECTURE, CHANGELOG, ROADMAP), 155 saved `.jsonl`
files (`rust/runs/` + parent `runs/`), 31 saved `.json` files
(20 task-like by filename). Script output is deterministic
(two runs byte-identical).

## Per-clause verdicts (all unchanged: untested)

### K1b — syndrome vs violated-constraint list (≥5 pp / AUC +0.03)

Closest to local, still not adjudicable. Prior partial test
(`k1b-local-partial-20261220.md`): 20 strict-wrong replies, labels
19/20 one class, verdict flips −65 pp vs 0 pp on the unspecified
abstention rule, next-task half untouched. New saved data since:
Sol all-branches scored 108/325 rows (109 provider-error rows with
verdict null and 108 unscored duplicates excluded — never counted
as zero), strict 60/108, wrong 48/108; the relational-rules branch
(the only branch the existing cause taxonomy/parser covers) is
12 scored, strict 3/12, wrong 9/12. Upper-bound inventory if pooled
with the prior 20 (pooling itself is questionable: different
generator version and levels): 29 wrong replies vs the frozen
400 eligible wrong replies with ≥150 per model (per model here:
Muse in-agent 15, DeepSeek 5, Sol 9 — every model below the floor),
0 next-task outcomes, 0 adjudicated cause labels. Refutation of
local adjudicability: even a perfect syndrome predictor on 29
one-class-dominated replies cannot produce a ≥5 pp decision; the
margin is untestable at this n by construction, as before.

### K2b — model check-only accuracy (within 5 pp of full)

Untestable locally: 0/155 saved files contain any check-only arm
row (also rules-only 0, no-rules 0). Code precondition is now
cleaner than the matrix's hazard note: `Puzzle` fields are
`pub n/q/r` with `a`, `b`, `checks` private, no `Serialize`
derive, redacted `Debug`; `PresentedPuzzle` carries only
`n`/`q`/`r`. Syndrome is mentioned in 6/78 Rust files, all inside
engine-complexity plus one engine-cli doc line; no prompt-generation
file mentions it. Refutations/limits: `PresentedPuzzle` still
reveals `r`, so the check count and decoding radius are public
parameters (values are not); scorer-side `reconstruct`/`accepts`/
`syndrome`/`correct`/`puncture` remain public API for whoever holds
a `Puzzle`, so the split is an interface boundary, not a
cryptographic one — exactly as the crate doc states. K2a's kill
(135/135 exact algorithmic recovery) stands; nothing here tests
model behaviour, so K2b stays untested.

### K2c — removing intended rules (drop <5 pp)

Untestable locally: same 0/155 arm rows. Additionally blocked by
open decision O1 (`k-protocols-audit-20261220.md`): no-rules and
rules-only arms are underdetermined and cannot carry a unique-ideal
certificate, colliding with the hard uniqueness gate; whether K2c
runs as a declared diagnostic ablation outside the headline ruler
is Mohamed's decision, not a local fix. Verdict stays untested.

### K3a/K3b — distance vs difficulty (flat/improving; correlation rank)

Untestable locally: of 31 saved JSON files, key `r` appears in
3/31 (all three are K-analysis outputs, not task files) and
`d`, `redundancy`, `minimum_distance`, `chain_length`, `coupling`,
`distance` appear in 0/31. No saved run varied r under controls,
and no chain/coupling fields exist to rank against, so both the
flat/improving test and the correlation-ranking test have no
inputs. Docs state the demotion correctly: 0 unqualified
distance=difficulty lines in the 4 doc files (the 2 raw grep hits
are wrapped lines whose qualifier "no"/"must not be cited as"
sits on the neighbouring line — verified by reading context).
Open decision O2 (padding-length leakage of r) also stands.
Difficulty labels remain empirical-calibration only; both clauses
stay untested.

### K5b/K5c — puncture/ambiguity probe (1/q baseline; false-impossibility)

Untestable locally: `Puzzle::puncture` exists in code (K5a's
counting identity, already survived with checks neutralised:
99/99 = q excluded, 80/81 = 1 retained), but there is no model
acceptance class anywhere: `underdetermined` hits in crates 0/78
files, and saved rows labelled punctured/underdetermined 0/155
files, unpunctured-control arm rows 0/155. Without model replies
under a declared acceptance class there is nothing to compare
against 1/q, and no false-impossibility rate exists. Refutation
guard: K5b alone could never validate the probe anyway (an
always-declare-underdetermined model scores 100% on the punctured
arm; audit F12), and open decision O4 (visible pin-count cue)
stands. Both clauses stay untested; the probe must not be
described as measuring ambiguity recognition.

### K6a — confirmation replication/shrinkage (<50% with CI incl. 0)

Untestable locally: no prespecified discovery→confirmation run
exists in saved data (discovery-arm rows 0/155 files,
confirmation-arm rows 0/155), and there is still no in-repo caller
of the locked-confirmation API: references to
`lock_hypothesis`/`confirm_bound`/`LockedHypothesis` outside
`pcas_lc.rs` total 1 hit in 1 file, a doc comment in a
seed-grinding adversarial test mirroring the fingerprint — not a
caller. So there is no discovery effect, no confirmation effect,
and no shrinkage to compute. K6b's split verdict and K6d's literal
kill stand unchanged; locked confirmation remains a discovery
heuristic plus certificate hygiene (K6c only), unvalidated as
weakness confirmation. K6a stays untested.

### K7b — held-out prediction of error-pattern similarity

Second-closest to local, still not adjudicable. Two candidate
saved sets were measured exactly (valid = verdict present,
non-empty reply, no error):

- Final-rust battery, 4 models: valid scored Sol 22, DeepSeek 30,
  Astra 11, Gemini 5; common valid ids across all 4: **4**. Four
  shared tasks cannot carry identity classification or a held-out
  family split.
- Noise ladder, 3 models: valid scored Sol 40/40, DeepSeek 40/40,
  Muse in-agent 40/40; common ids **40/40**. Refutations: this is
  1 track (noise decoding), so there is no fresh/held-out family
  set to predict; Muse replies are in-agent (context-contaminated,
  not an isolated model); exact error vector e and semantic labels
  are not defined for this track the way the clause requires; and
  the frozen design is 240 tasks × 4 models (960 calls) with open
  decision O5 on inference. A post-hoc classifier on these 40
  would measure same-track outcome-pattern matching, not K7b, so
  none was run and no number from it is claimed.

Observable similarity % therefore stays descriptive-only, syndrome
similarity stays demoted to fingerprint/index (K7a killed), and
K7b stays untested.

## Doc overclaim check

4 doc files, 25 lines explicitly mention "untested" for these
clauses, 0 unqualified overclaim lines under the prespecified
patterns (locked-confirmation-proves, distance=difficulty,
validated similarity, ambiguity-probe-measures,
syndrome-diagnoses), judged on a 3-line window because doc lines
wrap. No doc edit was needed or made; the matrix §3 "docs behind
the matrix" statement is itself now behind the docs, which already
carry the 6/5/9/1 counts and per-clause untested labels.

## Incidents in this round (disclosed)

The audit script's first run had 3 bugs, all caught before any
number was used: (1) Sol scored rows counted verdict-null
provider/duplicate rows (217 instead of 108); (2) relational
branch name mismatch (`relational` vs `relational-rules`, giving
0 instead of 12); (3) single-line doc qualifier check produced
2 false-positive overclaim lines whose qualifiers were on adjacent
wrapped lines. All three were fixed in the script, the unit tests
re-run, and the corrected output re-generated deterministically.
`pytest` is not installed in this environment; tests were run with
`python3 -m unittest` instead (same test file).

## Updated matrix counts

No verdict changed, so `k1-k7-status-matrix-20261220.md` was not
edited (history preserved as-is). Counts remain, clause level:
**6 killed outright** (K1a, K2a, K4(i), K4(iii-a), K6d literal,
K7a) / **5 survived outright** (K1c, K4(ii) weakly, K4(iii-b),
K5a, K6c) / **9 untested** (K1b, K2b, K2c, K3a, K3b, K5b, K5c,
K6a, K7b) / **1 split** (K6b). Sum: 6 + 5 + 9 + 1 = 21.
Expanded sub-verdicts: 7 killed / 6 survived / 9 untested /
1 untestable = 23. No killed claim was resurrected.

## Gates

- `cargo fmt --check`: clean.
- `cargo clippy -p engine-complexity --all-targets`: clean, no
  warnings (no Rust crate was touched this round; engine-complexity
  is the audited crate).
- `cargo test --workspace`: exit 0, **665 passed / 0 failed /
  1 ignored** summed over 27 `test result` suites — identical to
  the bayes-wiring round's count, as expected with zero Rust edits.
- Python: `python3 -m unittest tools.test_k_remaining_local_audit`
  **5/5 passed** (pytest not installed; disclosed above).
- Audit script run twice, outputs byte-identical.
- Lean: not touched, not compiled.

## What would actually decide these (not local)

Frozen joint design, cheapest first (`k-remaining-model-protocols`
§11, audit amendments binding): K5b+K5c joint 720 calls, K3a/K3b
factorial 800, K7b 960, K6a ≤1000, K2b+K2c joint 2000, K1b ≤1400;
joint total 6880 calls (7568 with the +10% provider-retry cap).
Open design decisions O1 (K2c vs uniqueness gate), O2 (K3 padding
leakage), O3 (K6a discovery budget), O4 (K5 pin-count cue), O5
(K7b inference) must be recorded before the first call of the
affected protocol. None of that was run here: providers are down/
rate-limited and this round was local-only by instruction.

## Limits

Greps prove absence of labels/arms in saved files, not absence of
unlabelled data under other names; the arm patterns are the frozen
protocol names and obvious variants. Overlap counts use id
equality within a battery; cross-battery id collisions were not
pooled. This audit adjudicates testability and preconditions only;
it adds no evidence for or against any clause's underlying claim,
and hH remains the named unproven premise.
