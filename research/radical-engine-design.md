# Radical Engine Design — Round 3

Date: 2026-12-09. Status: implemented; full suite green (see the
manager's gate run, not this file, for the numbers). This document
describes the engine as it stands after Round 3: the 5+1 fixes,
the binary-verdict evaluation design, and the radical development
(mechanism-neutral, level-adaptive, shortcut-proof by
construction). Nothing here is a Lean claim — LEVEL 1 (proofs)
belongs to the proof side; the engine measures, it does not
prove.

## 0. What changed vs the rebuild (summary)

Rebuild baseline (Round 2): 135 tests, 5 failures + 1 error +
2 skipped on the stable build. Round 3 fixed all six (see §6),
made the verdict binary with closeness diagnostics and ranking,
added a difficulty ladder with per-model levels, and built a
shortcut audit with shortcut-removed variants into the engine.
New modules: `engine/levels.py`, `engine/shortcut_audit.py`.
Changed: `engine/blocks.py`, `engine/textgen.py`,
`engine/verify.py`, `engine/uniqueness.py` (floor criterion only),
`tests/test_blocks.py`, `tests/test_drawing.py`,
`tests/test_textgen.py`, `tests/test_rules.py`,
`tests/test_verify.py`. New tests: `tests/test_levels.py`,
`tests/test_shortcut_audit.py`.

Kept, unregressed: unique solutions (exhaustive check), minimum
task strength, leak-free prompts, READ format fix, test A/B
separation, no versions, no scorer, verification inside the
engine. The Mercury regression test passes unchanged.

## 1. Mechanism-neutral measurement

The engine scores ONLY the final drawing and its rule
compliance — never the generation process, never the
tokenization, never the thinking trace. Same task, same ruler,
for NTP, diffusion, MTP, MLM-U, any generator.

Confirmation (checked this round, not assumed): every scoring
entry point takes the final artifact only:

- `engine/verify.py: verify_drawing(task, drawing)`,
  `verify_answer(task, answer)`, `verify_read(task, model_text)`
- `engine/inference.py: verify_inference(item, model_answer)`

A grep of `engine/` for thinking traces, tokenization, or
generation-process inputs returns nothing (the only "token"
mentions are the answer text's own `colour=symbol` cells — the
drawing's content, not the model's process). Nothing was
removed, because nothing process-dependent existed. If a future
scorer ever takes a process input, it violates this section and
must be refused.

## 2. Level-adaptive: the ladder and the level

A mean score hides the ceiling: a weak model floored at 0 on
everything and a strong model ceilinged at 1.0 on everything
look identical in a mean. The engine now reports each model's
LEVEL as a first-class result (`engine/levels.py`).

* LADDER (`BAND_MAX_CELLS`, `difficulty_band`, `ladder_tasks`):
  ordered bands by grid size — band 0 up to 3x3, 1 up to 4x4, 2
  up to 5x5, 3 up to 6x6, 4 up to 7x7, 5 above that. Grid size
  is the band axis because planning horizon (how many cells
  must be placed consistently) is the primary difficulty axis
  and the only one monotone in solving cost. `ladder_tasks`
  scales rule count WITH the band (2/4/6/8/10/12 requested
  rules), so higher bands mean a longer horizon AND more
  interacting constraints; irregularity scales through the
  shape family. Rule count is deliberately NOT folded into the
  band number: any rule-count threshold would be arbitrary and
  would mis-band the dense small tasks the uniqueness loop
  produces (see §7, ambiguity 1).
* LEVEL (`level_report`, `level_from_bands`): the highest band
  in which the model solved at least one task (binary verdict
  1.0), plus solves-per-band. A model that solves nothing has
  level None — no measured ceiling yet, which means the ladder
  must go lower, not the score must go up. Levels assume one
  task set; levels from different task sets are not comparable.

## 3. Shortcut-proof by construction

The unconditional "score measures GI" is REFUTED in Lean. The
engine therefore makes the CONDITION checkable per run instead
of assumed (`engine/shortcut_audit.py`). The audit output IS
the checkable premise of the revised conditional claim: IF
tasks are fresh AND the shortcut gain is bounded by ε, THEN
the joint score pins L within ε. (Whether that conditional
holds is the proof side's work; the engine's job is to produce
the premise as measured numbers.)

### 3a. Fresh random tasks

The generator issues a fresh random task every time
(`engine/drawing.generate_task`; `seed=None` draws a fresh
seed). Nothing in the audit reuses a task. Limitation, stated
honestly: freshness holds for fresh seeds. A caller that
replays an explicit seed replays a task, and the engine cannot
stop it — measurement runs must use fresh seeds, and the audit
does not detect replay. Freshness is the generator's job; the
audit measures what shortcuts obtain on the task as issued.

### 3b. Global-planning rules

`has_global_planning_rule` / `global_planning_kinds` label
whether a task contains at least one rule no local shortcut
can satisfy. GLOBAL kinds: count, percentage, mixed,
equal_division, tiling, symmetry, construction — their
satisfaction cannot be decided from any single cell or local
neighbourhood. LOCAL kinds: position, exclusion,
adjacency_ban, adjacency_require. A task with no global rule
is shortcut-exposed by construction, and the audit says so.

### 3c. The shortcut audit (nine baselines, run per task)

`audit_task(task)` returns a `ShortcutAudit`: for each
baseline its verdict (0/1) and its closeness diagnostics
(rules satisfied, cells matching), plus `shortcut_gain` (the
best baseline's share of the rules) and `shortcut_solves`
(whether any baseline's verdict is 1.0 — the task itself is
then shortcut-solvable).

* GREEDY LOCAL (`greedy_local_drawing`): fills cells in
  row-major order, each cell taking the first value that keeps
  every LOCAL rule satisfied on the cells placed so far
  (position pins, exclusion rectangles, adjacency bans against
  placed cells, using the rule checker's own adjacency
  geometry so the baseline cannot drift from the checker).
  Global rules are never consulted. `adjacency_require` is
  not enforced during construction (non-monotone: a later
  neighbour can still satisfy it) and is judged by the real
  checker on the finished drawing. A POSITION PIN is placed
  unconditionally: a pin is a hard local constraint, and
  dropping it for a ban conflict would violate the baseline's
  own contract (Round 4 fix: seed 305 dropped the blue-B pin
  at (4,1) on a ban conflict and left the cell empty; after
  the fix the pin is placed and the BAN is the rule that
  fails, visibly, in the checker).
* MEMORIZED TEMPLATE (`template_drawing`): the most common
  shape of the task's shape family, centred, drawn in the
  task's first colour/symbol, without reading the rules.
  Irregular shapes have no memorized template; the fallback
  is the generic centred cross.
* LOCAL SEARCH (`local_search_drawing`, Round 4): the
  verification team's own local-search shortcuts, run
  verbatim as a baseline — S1 (rule-maximising greedy fill
  plus single-cell repair passes) and S2 (row-major beam
  search, width 4, by rules satisfied), best of the two by
  rules satisfied. This baseline READS the rules (it
  hill-climbs on rules satisfied) but plans only locally —
  one cell at a time, no whole-drawing plan, no backtracking
  beyond single-cell repair — and it never reads the ideal.
  It exists because the Round 3 audit UNDER-MEASURED
  shortcut capture: local search beat the two weak baselines
  in rules on 3/5 probed tasks (302: 8/9 vs 7/9; 307: 7/11
  vs 4/11; 311: 6/7 vs 3/7), so the audit now contains those
  strategies instead of being beaten by them. By
  construction the audit's gain is >= either strategy's rules
  on every task.
* LOOKAHEAD+REPAIR (`lookahead_repair_drawing`, Round 5):
  the verification team's 1-step-lookahead fill (top 3
  candidates by immediate rules satisfied, keep the one
  whose best next-cell continuation scores highest) plus
  single-cell repair passes. It exists because the Round 4
  audit UNDER-MEASURED shortcut capture again: lookahead+
  repair scored 17/19 rules on fresh seed 317 vs the audit's
  best 16/19, so the audit now contains that strategy too.
* BEAM-8 (`beam_search_drawing`, Round 5): row-major beam
  search of width 8 by rules satisfied — the wider beam of
  the same family as S2. It exists because red R26c proved
  beam-8 solves W4 ([NotHas 1, CountEq 4], n=5) in the Bool
  model while beam-4 misses it, and the engine's own beam-8
  also solves the verification team's W4 engine port
  (exclusion on (1,0) + count # == 4, 5x1) while the engine's
  beam-4 scores 1/2 there.
* BEAM-16 (`beam_search_drawing`, width 16, Round 7):
  row-major beam search of width 16 by rules satisfied — the
  wider beam of the same family as S2. It exists because the
  verification team's Round 6 fresh-seed sweep found seed 402
  (5x5 ring, 4 rules) where beam-16 scores 3/4 while the
  7-baseline audit best was 2/4: the audit under-measured a
  shortcut-solvable task on a fresh seed, so the audit now
  contains that width instead of being beaten by it.
* BEAM-20 (`beam_search_drawing`, width 20, Round 7):
  row-major beam search of width 20 by rules satisfied. It
  exists for the same seed-402 miss: beam-20 SOLVES seed 402
  (4/4) while the 7-baseline audit best was 2/4. The class
  boundary moves to widths <= 20 (see
  `engine/shortcut_audit.py`, "THE CLASS BOUNDARY, NAMED");
  the move is a width parameter, not a principle — red §R33
  proves no finite width set closes beam misses in principle.
* BEAM-4+REPAIR (`beam_repair_drawing`, Round 5): the S2
  beam-4 drawing repaired by single-cell repair passes (the
  verification team's X3 strategy), so the audit dominates
  the beam+repair combination, not just its parts.
* EXHAUSTIVE SEARCH (`exhaustive_search_drawing`, Round 5):
  width-free depth-first search over complete drawings in
  fixed candidate order, within a node budget of 3000
  complete drawings evaluated (early exit on a full
  solution). On tasks whose whole candidate tree fits the
  budget it finds the best drawing there is — it solves W4
  in 24 leaves. On large tasks the budget caps it and it
  returns the best drawing found within the budget, which is
  usually weak; the budget is the honest limit, recorded
  here, not hidden.
  The nine baselines measure nine different shortcut
  strengths; the gain is the best of the nine. By
  construction the audit's gain is >= every contained
  strategy's rules on every task.

`flag_model(result, audit)` is True iff the model's verdict
is no better than the best baseline's verdict AND its rules
satisfied are no better than the best baseline's — it did no
better than a strategy with no global planning and no rule
reading, so its score is flagged, not celebrated. A solve
(verdict 1.0) is never flagged unless a baseline also solves.

DEMONSTRATION (from the author's own run this round, not from
a summary — see `tests/test_shortcut_audit.py::TestAudit`):
on the Mercury WRITE 101 task (`task_5x5_cross_mercury`, 5x5
cross, 3 rules), the GREEDY LOCAL baseline satisfies 2/3
rules (the local position + exclusion rules) with verdict
0.0, and the MEMORIZED TEMPLATE (centred cross, first
colour/symbol) satisfies 1/3 rules with verdict 0.0, so
`shortcut_gain` = 2/3 ≈ 0.667. The audit catches exactly
this: a purely local strategy captures two-thirds of the rule
set without any global planning, while the verdict stays 0.
On the 3x3 cross fixture the gain is 0.0 (both baselines 0/2).
Mercury's own historical cross — a smarter template with the
right colour distribution — SOLVES the old task (verdict 1.0,
3/3 rules) and is correctly NOT flagged by `flag_model`,
because it beats the naive baselines; the lesson is that the
old task's rules were satisfiable by a memorized shape, which
is why the audit measures baselines per task instead of
assuming the task is shortcut-proof.

### 3d. Shortcut-removed variants

`relabel_task(task, seed)` returns the same task with its
symbol and colour labels shuffled (a deterministic derangement
from the seed), the same rules with relabelled values, and
the ideal drawing relabelled cell for cell — so the variant's
ideal still verifies 1.0 on the variant, and the structure
(positions, rule kinds, grid, uniqueness flag) is unchanged.
Description and prompt are regenerated, so every rule
sentence is restated with the new labels. (Rule ORDER is
canonicalized by the Task model, so the variant restates the
rules through their labels, not their order — see §7,
ambiguity 3.) `shortcut_removed_drop` reports
verdict(original) − verdict(variant): positive means the
model solved the original but not the variant — it relied on
surface labels, not structure. Measured this round on the
3x3 cross fixture: the relabelled ideal verifies 1.0 on the
variant, the original ideal scores 0.0 on the variant, drop
1.0.

## 4. Evaluation design (binary verdict + diagnostics + ranking)

`WriteResult.verdict` is the PRIMARY, BINARY verdict: 1.0 iff
the drawing IS a correct solution — every rule satisfied, and
on a UNIQUE task the drawing is the ideal itself; otherwise
0.0. On a NON-unique task any rule-satisfying drawing is a
correct solution (verdict 1.0 even when longer than the ideal).
`result` keeps its economy meaning (reference / actual size
among correct solutions); the two never disagree about
passing. Closeness diagnostics ride alongside and never ARE
the verdict: `rules_satisfied` / `rules_total` (primary),
`cells_matching` / `cells_total` (grid positions where the
drawing's cell equals the ideal's — both empty, or the same
colour and symbol), plus test A / test B percentages.
`rank_models` ranks FIRST by tasks solved (binary verdicts),
THEN by CONTENTFUL rules satisfied, THEN by cells matching;
closeness never overrides a solve. The tie-break counts
contentful rules, never raw rules: a rule counts as
contentfully satisfied only when it is satisfied AND the
drawing holds a witness cell for the rule's subject
(`engine/rules.py: rule_is_contentful` — count/percentage: a
cell of the target value; mixed: a cell of value1 or value2;
equal_division: a cell of a listed value; adjacency ban /
require: a first-side cell; position: the pinned cell filled;
symmetry / tiling / construction: any filled cell; exclusion:
always contentful when satisfied, because the kept-empty
rectangle IS the content). An empty drawing satisfies 20/22
rules on task 319 but only 5 contentfully, while the ideal
satisfies 13 contentfully — raw rules-satisfied would rank
doing nothing above doing something, so the raw count is
reported alongside for auditability and never ranks. A form
failure forces the verdict to 0.0 as well as the result.
READ economy is capped at 1.0: a shorter correct READ text
scores 1.0, never above it (Round 4 fix — a shorter correct
READ scored 1.089).

One consequence, applied deliberately: the difficulty floor
(`engine/uniqueness.py: difficulty_floor_ok`) now keys on the
VERDICT, not the economy score. A longer rule-satisfying
one-cell neighbour IS a solution (verdict 1.0) even when its
economy score is below 1.0, so it must fail the floor. The
generator's repair loop (add a discriminating rule, bounded
at 4 repairs) handles the newly-caught mutants; the suite
confirms generation still succeeds.

## 5. The 5+1 fixes (Round 3, before the radical work)

1. `Block.key` — ENGINE: the `@property` decorator had been
   lost (rebuild-1 had it); restored (`engine/blocks.py`).
   No caller used `key()` as a method.
2. `Drawing.rows_as_text` — ENGINE: now the canonical row
   format (comma-joined `colour=symbol` cells, `.` empty),
   the same format the READ prompt shows and the verifier
   parses; `read_prompt` now uses it instead of rebuilding
   the format inline (`engine/blocks.py`,
   `engine/textgen.py`).
3. `Drawing.is_symmetric` — SPLIT: the test's fixture
   drawing (middle row only) IS horizontally symmetric, so
   the test drawing was fixed (top-row pair added); the
   engine gained `"both"` (vertical AND horizontal), matching
   the rule vocabulary (`engine/blocks.py`,
   `tests/test_blocks.py`).
4. `round_trip_self_check` — TEST: the round trip passes
   (mismatches 0, verified by direct run); the test read a
   nonexistent `"failures"` key. Fixed to `"mismatches"`
   (`tests/test_drawing.py`).
5. `round_trip_check_many` — TEST: same cause, same fix
   (`tests/test_textgen.py`).
6. `test_infeasible_set_rejected` — TEST: raising
   `InfeasibleRuleSet` is the documented, load-bearing design
   (module + function + `FeasibilityReport` docstrings,
   generator catches it, archive tests asserted raises).
   Fixed to `assertRaises`, plus a `find_witness(...) is
   None` confirmation (`tests/test_rules.py`).

## 6. What is still unproven / not covered

* The CONDITIONAL claim itself (fresh tasks + bounded audit
  gain ⇒ joint score pins L) is the proof side's work. The
  engine supplies the premise as measured numbers; it does
  not prove the implication, and nothing here claims it.
* The audit measures NINE concrete shortcut strategies, not
  all possible shortcuts. A smarter shortcut (e.g. one that
  reads the rules AND plans globally, or a memorized
  template with the right colour distribution — Mercury's
  historical cross) can beat all nine baselines. The audit
  bounds the measured gain, not the gain of every conceivable
  strategy. Adding baselines is the way this bound tightens.
  (Round 4 added the third baseline — local search — because
  the Round 3 audit's two baselines were beaten in rules by
  local search on 3/5 probed tasks. Round 5 added four more
  — lookahead+repair, beam-8, beam-4+repair, exhaustive —
  because the Round 4 audit was beaten on seed 317 and
  missed W4.) The gain's named strategy class is restated
  exactly in §9: the gain is a LOWER BOUND on shortcut
  capture by the named class, never a complete bound — Lean
  proves no finite baseline set is complete.
* Freshness is not enforced against seed replay (§3a).
* The level band is grid size (§2); rule density and
  irregularity scale with the ladder but do not move the band
  number. A dense small task and a sparse task of the same
  grid size share a band.
* The greedy baseline's value order (filled-first) and the
  template's first-colour/first-symbol choice are
  conventions, documented in the code; a different convention
  would give different baseline numbers. The audit is
  comparable only under the same conventions.
* No live-model measurement has been run on this engine yet;
  the manager measures Mercury on the final engine.

## 8. Round 4 confirmations (2026-12-09)

Two definitions the Round 3 verification team flagged as
questions, confirmed here explicitly against Mohamed's words
(the manager's Round 4 direction; the code already implements
both readings, so nothing in the code changed for this section
— the definitions are recorded, not altered).

### 8a. Level under non-monotone solves: solves only band 3 → level 3

`level_from_bands` (`engine/levels.py`) reports the HIGHEST
band with >= 1 solve, so a model that solves only band 3
(failing bands 0, 1, 2) reports level 3. CONFIRMED as the
definition. Mohamed's words say the level is "the difficulty
at which it stops solving", which presumes monotone
performance — but performance is NOT monotone (Round 2:
Mercury solved the hardest item, WRITE 203 7x7 UNIQUE, while
failing easier ones, WRITE 201/202 5x5), and the fixed-sweep
ladder already concedes that: the ceiling is found by
probing, not assumed monotone. Under non-monotone solves
there is no single "difficulty at which it stops solving",
so the level is read as the highest difficulty the model
REACHES (solves at least one task in), with the full
solves-per-band table reported alongside so the non-monotone
pattern is visible, never hidden. A model that solves nothing
has level None — no measured ceiling yet. Test:
`tests/test_levels.py::TestLevelFromBands::test_non_monotone_level_is_highest_solved_band`.

### 8b. Verdict on a NON-unique task: any rule-satisfying drawing IS a correct solution

Mohamed's binary design says "1.0 iff the drawing IS the
unique solution", presuming unique tasks. CONFIRMED reading:
on a NON-unique task any rule-satisfying drawing is a correct
solution, so its verdict is 1.0 — even when it is longer than
the ideal (its economy `result` is below 1.0, but its verdict
stays 1.0). The design's "unique solution" language is read
as "the (unique) correct solution when the task is certified
unique": on a task issued as UNIQUE a rule-satisfying drawing
that is not the ideal scores 0.0 (the uniqueness guard — if
one appears, the uniqueness claim is broken, and scoring it
1.0 would hide the bug). The verdict must not pretend a
non-unique task has one solution, and the engine must still
certify uniqueness where it claims it (via `task_is_unique`).
This is the same reading as the experiments team's band-E
choice (all-rules-satisfied, labelled NOT certified-unique).
Test: `research/proof-verification/probe_verdict.py` V1 (and
`engine/verify.py: verify_drawing`).

## 9. Ambiguities decided (recorded also in research/loop-log.md)

1. Band by grid area, not rule count — area is the primary
   planning-horizon axis and the only one monotone in solving
   cost; rule-count thresholds would be arbitrary.
2. `shortcut_gain` is the best baseline's RULES-satisfied
   share, not its verdict — verdicts are almost always 0, so
   a verdict-based gain would be 0 everywhere and measure
   nothing; the rule share measures partial capture.
3. The shortcut-removed variant restates rules through
   LABELS, not rule order — the Task model canonicalizes rule
   order, so order cannot differ between original and
   variant.
4. The difficulty floor keys on the binary VERDICT, not the
   economy score — a longer rule-satisfying neighbour is a
   solution under the binary design and must fail the floor.
5. `result` (economy) is kept alongside the binary `verdict`
   rather than replaced by it — existing tests lock in the
   economy meaning; the verdict is the primary pass/fail and
   the two never disagree about passing.

## 10. Round 5 — held-out measurement + audit restatement (2026-12-09)

### 10a. Held-out measurement: premise X as a measured number

New module `engine/held_out.py`. Round 4's restated pin
needed the checkable premise X, but the engine performed NO
held-out measurement at all, so X was unmeasurable in any
run. The engine now measures it for real.

AGREED DEFINITIONS (engine side, to match Lean
`AuditConditional` §§7–9 as written in Round 4 — the proof
blue team owns the Lean side; this is the engine's record
of the agreement, not a Lean claim):

* TASK SCHEMA: (shape family, set of rule kinds, symbol
  alphabet, colour alphabet). Two schemas are DISJOINT when
  the shape families differ, the rule-kind sets are disjoint,
  the symbol alphabets are disjoint AND the colour alphabets
  are disjoint.
* HELD-OUT FAMILY: a family of tasks every one of which is
  schema-disjoint from every issued task. Disjointness is
  CHECKED on the actual issued tasks
  (`families_schema_disjoint`), never assumed from the
  generation request.
* ISSUED FAMILY (default): 3x3 cross, count/percentage
  rules, red/blue, `-`/`*`, constrained mode.
  HELD-OUT FAMILY (default): 5x5 solid rectangle,
  tiling/equal-division rules, green/yellow, `#`/`+`,
  constrained mode. (Unconstrained mode would add letters
  A–D to the symbol alphabet and break alphabet disjointness.)
* SOLVER SCORE σ(task): the binary verdict (1.0 solved /
  0.0) of the solver's drawing under the ONE verifier.
* ISSUED TOTAL: Σ verdicts over the issued family (Lean
  `acFamScore σ F`). HELD-OUT TOTAL: Σ verdicts over the
  held-out family (Lean `acMeasuredL`) -- a MEASURED total,
  not a latent level: whether it equals a latent L is the
  explicit named premise hH (manager's binding Round 5
  decision), never a definition. MEASURED SPEC:
  issued total − held-out total (Lean `acMeasuredSpec`).
* AUDIT GAIN TOTAL g: the SUM of the per-task audit gains
  (`shortcut_gain`, each in [0,1]) over the issued family —
  in family-total units, like the spec (a sum over the
  family, not the max).
* PREMISE X (measured Boolean): `0 <= measured_spec <=
  audit_gain_total` (Lean `acCheckX`). When X is False the
  pin does not hold and the measurement SAYS so.

COORDINATION NOTE FOR THE PROOF SIDE: Lean's Bridge models
the engine gain per task (max over baselines); the family
g used by X here is the SUM over the issued family, which
is the form that bounds a summed spec (each task's spec ≤
its own audit gain, summed). If the Bridge is re-checked
against the engine, it must be checked against this summed
form. And hH — the identification of the held-out total
with a latent L in the additive bundle model — is NOT
proved by the engine and is not claimed here: the
definitional reading is REJECTED (manager's binding Round 5
decision — it redefines the goalpost; hH stays an explicit
named premise and the transfer question stays empirical).
The engine supplies the measured totals and X, the proof side
owns hH as a named premise. What the engine DOES supply, which
Round 4 lacked, is X measured in a real run. (Round 8
correction: this paragraph previously stated the rejected
definitional reading as if it stood; that was a defect
against the binding decision, now removed — see
`engine/held_out.py` and
`tests/test_held_out.py::TestDefinitionalReadingRejected`.)

MEASURED (this round, `tests/test_held_out.py`, 16 tests):
an ideal solver scores 2/2 issued, 2/2 held-out, spec 0, X
holds; an empty solver scores 0/0, spec 0, X holds; a
memorized-schema solver (returns the first issued task's
ideal whenever the schema matches, empty otherwise) scores
issued 1/2, held-out 0/2, spec 1.0 — the measurement
exposes the gap (held 0 < issued 1) instead of hiding it.
X holds for that solver in this run because the audit-gain
total on these issued tasks is ≈1.67, wider than the spec
1.0: X holding does NOT mean "no memorization" — it means
the spec is within the measured shortcut-capture bound, and
these issued tasks are heavily shortcut-capturable, so the
pin is loose. The detection of memorization is the
held-out total itself and the spec value, reported
alongside X, never X alone. A solver failure on a task is
recorded in `errors` and scores 0.0 there — never faked.

### 10b. Two measured construction findings

1. VACUOUS HELD-OUT (found while building): the first
   held-out specification tried (symmetry/tiling) was
   vacuously satisfiable — the EMPTY drawing satisfies
   symmetry and tiling, so a solver that drew nothing scored
   2/2 held-out. The landed specification (tiling /
   equal-division) is non-vacuous: the empty drawing fails
   equal division (measured: empty verdict 0.0 on all 8
   sweep candidates), so doing nothing scores 0 held-out,
   as it does issued. Test:
   `test_held_out_family_is_not_vacuously_solvable`.
2. SCHEMA-DISJOINTNESS vs UNIQUENESS-CERTIFICATION
   CONFLICT (measured sweep, seeds 41–46): with
   `unique_loop=True` the uniqueness loop's discriminators
   range over all rule kinds, so issued count/percentage
   tasks gained adjacency_ban, position, exclusion, symmetry,
   tiling, and held-out symmetry/tiling tasks gained count,
   exclusion, equal_division — NO disjoint pair was
   achievable. The builder therefore defaults to
   `unique_loop=False` (measurement families, method
   `"not-checked"`); the held-out total is a verdict-sum
   over tasks whose uniqueness was not certified, which is
   exactly what the Lean family score sums (a per-task
   score, with no uniqueness premise). A caller may pass
   `unique_loop=True` and the build raises honestly if
   disjointness cannot be achieved within the attempt
   budget. The generator also cannot build `mixed` rules in
   the configurations tried (all `mixed` requests raised
   RuntimeError within 100 attempts) — a generator
   limitation, not fixed here.

### 10c. Audit: seed-317 miss closed, W4 closed, gain restated

* SEED 317 (Round 4 refutation 2): lookahead+repair is now
  a baseline (`lookahead_repair_drawing`). Verified on the
  in-process task instance: the audit's lookahead rules
  equal the independently re-implemented X2 strategy's
  rules, and the audit gain is >= X2's share. (Absolute
  17/19 is NOT asserted in tests — see §10d.)
* W4 (red R26b/R26c): beam-8 (`beam_search_drawing`,
  width 8), beam-4+repair (`beam_repair_drawing`), and
  exhaustive search (`exhaustive_search_drawing`, node
  budget 3000) are now baselines. Verified on the
  verification team's engine port (exclusion on (1,0) +
  count # == 4, 5x1): greedy 2/2 verdict 1.0, template 0/2,
  local-search 1/2, lookahead+repair 1/2, beam-4 1/2,
  beam-4+repair 1/2, beam-8 2/2 verdict 1.0, exhaustive 2/2
  verdict 1.0 — audit gain 1.0, shortcut-solvable. Two
  honest qualifications: (a) the greedy ALSO solves that
  port (it fills unexcluded cells with the first value,
  completing the count), so the Bool-model miss does not
  transfer to the engine as a rules-share miss in the first
  place — the exhaustive baseline provides the
  greedy-independent closure; (b) the audit gain dominates
  beam-8 on the whole 30-task exclusion+count family
  (exclusion cell 0–4 × count 0–5), not just W4 — test
  `test_beam8_never_beats_audit_on_exclusion_count_family`.
* GAIN RESTATED (the named strategy class): `shortcut_gain`
  is the best baseline's rules share over EXACTLY nine
  baseline drawings — greedy-local, memorized-template,
  local-search (S1 repair + beam-4), lookahead+repair,
  beam-8, beam-16, beam-20, beam-4+repair, exhaustive-with-budget-3000
  (`BASELINE_NAMES` in the module). It is a LOWER BOUND on
  shortcut capture by that class, never a complete bound: a
  strategy outside the class (wider beam, deeper lookahead,
  repair seeded elsewhere, exhaustive beyond the budget,
  global planning, ideal reading) can in principle beat it
  — Lean proves no finite baseline set is complete. A miss
  inside the class is an audit bug; a miss outside it is a
  miss the audit does not claim to cover. Test:
  `test_gain_is_exactly_the_named_class` asserts the gain
  equals the max over exactly those nine drawings.

### 10d. Generator nondeterminism (incident, disclosed)

`generate_task(seed=317, width=5, height=5)` was observed
to issue 18 rules in one process and 19 rules in others
(same task id, 3 vs 4 adjacency_ban rules, 7 vs 8 count
rules) — the fixed seed does NOT reproduce the same task
across processes. The cause was not isolated this round
(hash-seed runs 0/1 both gave 19; the 18-rule run may be
timing-dependent). Consequence, handled: NO test in this
round asserts absolute seed-317 numbers (17/19); the
seed-317 test asserts relational properties on the one
in-process instance (audit gain >= lookahead+repair on that
instance). The verification team's absolute 17/19 numbers
carry the same exposure. Fixing generator determinism is
out of scope for this round and is flagged for the manager:
any absolute per-seed expectation in the suite is
process-fragile until the generator is deterministic.

### 10e. Round 6 — one aggregation, R29 boundary, deterministic generator (2026-12-09)

1. ONE AGGREGATION (verification §H2 closed on the engine
   side). The engine's X and the Bridge's keystone used
   different gain aggregations: engine sum-of-maxes vs Bridge
   max-of-sums. The ONE aggregation for the whole project is
   SUM-OF-MAXES, now defined once in
   `engine/shortcut_audit.py` and referenced everywhere else:
   per-task gain = MAX over the nine baselines of the rules
   share in [0,1] (`baseline_rule_shares` /
   `ShortcutAudit.shortcut_gain`); family gain = SUM over
   tasks of the per-task gains (`family_audit_gain`).
   `engine/held_out.py` (`measure_held_out`) calls
   `family_audit_gain` and computes no aggregation of its own.
   Max-of-sums is used nowhere in the engine. The witness was
   reproduced on real engine tasks before the fix: W4 port
   (greedy 2/2, template 0/2) + count task (greedy 0/2,
   template 2/2) give per-baseline shares greedy (1,0),
   template (0,1) -- sum-of-maxes 2, max-of-sums 1, so a
   measured spec of 3/2 passes the engine's X and fails a
   max-of-sums keystone. Test:
   `tests/test_shortcut_audit.py::TestGainAggregation`.
   COORDINATION NOTE FOR THE PROOF SIDE: the Bridge must be
   checked against this summed form; its keystone hX must use
   the family gain as defined here, not max-of-sums.
   MANAGER'S DECISION (Round 5 gate, recorded in MEMORY.md):
   the definitional reading (L := held-out total) is
   REJECTED -- it redefines the goalpost. hH stays an explicit
   named premise and the transfer question stays empirical.
   The engine's job is unchanged by that decision: it measures
   held-out totals, spec, the summed audit gain, and X in real
   runs; what the held-out total IS (a latent L or a measured
   quantity) is the proof side's premise, now named hH, not
   defined away by the engine.
2. R29 MISSES (red §R29, reproduced in the engine, then
   closed or bounded). Engine ports of all five witnesses
   (Bool -> 1 colour / 1 symbol '#', Has = position pin,
   NotHas = exclusion, CountEq = count # == k):
   * R29a CLOSED: lookahead+repair SOLVES the port (2/2) while
     every Round 4 baseline scores 1/2 -- the miss mechanism
     reproduces exactly, and the audit contains lookahead+repair
     now, so gain 1.0.
   * R29b CLOSED (as a gain miss): lookahead+repair ITSELF
     misses the port (0/1) while brute force solves -- the
     mechanism reproduces (beam-1/beam-2 also miss 0/1) -- but
     the audit's other baselines solve it, gain 1.0.
   * R29c CLOSED: every non-exhaustive baseline scores 1/2 on
     the port -- red's union audit (which lacked exhaustive)
     misses -- but the landed exhaustive baseline solves it
     2/2, gain 1.0.
   * R29d CLOSED (as a gain miss): beam-8 misses W8 (1/2)
     while beam-16 (outside the class) solves it -- the
     mechanism reproduces -- but greedy AND exhaustive solve
     the port, gain 1.0.
   * R29e CLOSED (as a gain miss): beam width is NON-MONOTONE
     in the engine -- beam-1 SOLVES the port (2/2) while
     beam-2 MISSES it (1/2) -- but the gain is the max over the
     baselines the audit contains, all of which solve it, so
     gain 1.0. The gain is monotone in the baseline SET even
     though beam width is not.
   Tests: `tests/test_shortcut_audit.py::TestR29Ports`.
   THE BOUNDARY THAT REMAINS (named, not hidden): the count-12
   task (13x1, count # == 12 + position (12,0)) -- every
   landed baseline caps at 1/2, audit gain 0.5, while brute
   force solves 2/2. The count rule gives no gradient until
   exactly 12 cells are filled, and the first solving leaf in
   the exhaustive DFS order is leaf 4095, past the 3000-node
   budget. This miss is OUTSIDE the named strategy class:
   beam widths above 20, lookahead deeper than 1 step, and
   exhaustive beyond 3000 nodes are outside it, and
   whole-drawing count planning is outside it BY DESIGN (a
   baseline that planned counts globally would be a global
   planner, and the audit measures what no-global-planning
   strategies capture). The gain's class boundary is now
   stated exactly in `engine/shortcut_audit.py` (module
   docstring, "THE CLASS BOUNDARY, NAMED") and here: a miss
   inside the class is an audit bug; a miss outside it -- like
   count-12 -- is a miss the audit does not claim to cover.
   NAMED OUTSIDE-CLASS WITNESS, ROUND 8 (verification's
   Round 7 sweep, seed 400, 5x5 ring, 6 rules): audit best
   4/6 (gain 2/3) while beam-32 scores 5/6, and beam-64 also
   scores 5/6 -- doubling the width again does not close it
   either. The boundary stays at widths <= 20: no beam width
   is added for seed 400, because the proved limitation says
   the next width always has its own witness, and chasing
   widths is the same boundary moved, not removed (seed 402
   moved it 8 -> 20; seed 400 would move it 20 -> 32).
   Test: `tests/test_shortcut_audit.py::TestSeed400OutsideClass`.
   Test: `tests/test_shortcut_audit.py::TestCount12Witness`.
3. GENERATOR DETERMINISM (incident, cause ISOLATED and
   fixed). The cause was the WALL-CLOCK budgets in
   `engine/uniqueness.py`: `count_solutions` cut the search
   when `time.monotonic() - t0 > time_budget_s`, and
   `enforce_uniqueness` ended the loop when the loop wall
   time exceeded `loop_time_budget_s`. Measured before the
   fix: seed 317 issued 5 rules with ~zero time budgets and
   19 rules with huge ones (same seed). The fix: node budgets
   bound the search and the loop; the `time_budget_s` /
   `loop_time_budget_s` parameters are still accepted (call
   compatibility) but NEVER cut a search or end the loop, and
   the `seconds` fields in reports still measure elapsed wall
   time as reporting only. Measured after the fix: tiny and
   huge budgets both issue the identical 19-rule task
   (28.3s / 29.3s), and cross-process fingerprints match.
   Regression tests:
   `tests/test_drawing.py::TestGeneratorDeterminismRound6`
   (seed 317 twice + absolute 19 rules; tiny vs huge vs
   default budgets identical; seed sweep 300-302 twice
   each). The Round 5 §10d caveat is lifted: absolute
   per-seed expectations are deterministic again (the
   seed-317 test now asserts 19 rules).

### 10f. Round 8 — definitional docstring removed, seed-400 named limit, fluctuation restated (2026-12-09)

1. DEFINITIONAL READING REMOVED (Round 7 refutation 1,
   manager-confirmed). `engine/held_out.py:146` stated the
   rejected definitional reading as if it stood, which
   CONTRADICTED the manager's binding Round 5 decision
   (definitional reading REJECTED -- it redefines the
   goalpost). The engine doc now states hH as an EXPLICIT
   NAMED PREMISE, consistent with Lean (`Bridge.lean`,
   `AuditConditional.lean`) and with this document's §10a
   and §10e, which are corrected the same way (the
   same identification in other words in §10a is removed
   too).
   The whole engine + this document were grepped for other
   reintroductions: the only affirmative instances were
   `engine/held_out.py:146` and `:61` and this document's
   §10a; the remaining mentions of the definitional reading
   are records OF the rejection (Lean headers, §10e's
   "MANAGER'S DECISION" paragraph, the loop log's history),
   not reintroductions, and are kept as the record.
   Regression test:
   `tests/test_held_out.py::TestDefinitionalReadingRejected`
   fails if the affirmative reading reappears in any engine
   docstring/comment or in this document's affirmative prose.
2. SEED-400 NAMED LIMIT (Round 7 outside-class miss).
   Verification's sweep: seed 400 (5x5 ring, 6 rules), audit
   best 4/6, beam-32 5/6 -- reproduced in-process this
   round (beam-64 also 5/6). DECISION: record as the NAMED
   LIMIT, do NOT add beam-32. Adding a width moves the
   boundary (8 -> 20 for seed 402; 20 -> 32 for seed 400)
   without removing it -- Lean proves every width has a
   witness (red §R33) -- and beam-64 already shows doubling
   the width does not close this seed either. The boundary
   (widths <= 20) is stated in `engine/shortcut_audit.py`
   ("THE CLASS BOUNDARY, NAMED") and in §10e above, with
   seed 400 as the second named outside-class witness after
   count-12. Test:
   `tests/test_shortcut_audit.py::TestSeed400OutsideClass`.
3. FLUCTUATION RESTATED: VARIANCE, NOT LUCK (Round 7
   refutations R37n/R37o). No Lean interface theorem
   connects the engine's repeated-exam output to
   `fl_mean_luck_bound`, and none landed on the proof side
   during this round, so the engine side restates the
   measurement's meaning in code: `luck_bound` is the
   Chebyshev formula evaluated at σ² = the measured
   per-exam variance -- a VARIANCE statistic. The engine has
   no luck list and does not discharge `hInd`; a constant
   scorer reads a bound of 0.0 while `hInd` is FALSE for a
   constant-100 scorer (R37n). A zero bound states zero
   variance, not zero luck. Field names and units are kept
   exactly as the Lean mapping needs them (n, per-exam
   totals, delta in held-out-total units), so that if the
   proof side proves an interface theorem -- or proves
   `hInd` cannot be discharged from engine output -- this
   output already supplies, or already fails to supply,
   exactly what the theorem's premises need. See
   `engine/held_out.py` (module docstring, repeated-exams
   section, `repeated_exam_stats`,
   `RepeatedHeldOutMeasurement`, `measure_held_out_repeated`)
   and `tests/test_held_out.py::TestFluctuationMeaning`.
4. NINE BASELINES (Round 7 staleness). This document said
   "seven baselines" in §3c (heading + text), §6, §10c
   (named class + test description) and §10e (aggregation)
   -- the engine has had NINE baselines since Round 7
   (greedy, template, local_search, lookahead, beam8,
   beam16, beam20, beam_repair, exhaustive). Every stale
   count is fixed; §3c now lists beam-16 and beam-20 as
   bullets (they were missing from the list); §10e's
   boundary now reads "beam widths above 20", not "above 8".
   NOTE: §9 (ambiguities) itself contains no baseline
   count -- the stale counts were in §3c/§6/§10c/§10e, fixed
   there. The two remaining "7-baseline" phrases in §3c
   are correct history (the audit had seven baselines when
   seed 402 was found in Round 6).
