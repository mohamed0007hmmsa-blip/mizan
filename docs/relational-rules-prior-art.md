# Dynamic relational rules: prior art, strength, limits

## What is known (prior art)
- ZebraLogic / LiveBench zebra puzzles: procedurally generated
  CSP logic puzzles, unique assignment, controllable complexity;
  accuracy falls as complexity grows ("curse of complexity").
- ZebraArena: procedural CSP with withheld clues and tool use.
- EnigmaForge: seeded generated logic puzzles, SAT-proved unique
  solution, ablation certificates.
- ARC-AGI: novel coloured-grid rules inferred from examples,
  private set against memorisation; rule is unstated, inferred
  from demonstrations, grids capped at 30x30.
- ClassicLogic: procedural Sudoku/KenKen/Kakuro/Futoshiki with
  unique solutions and strategy knowledge base.
- General CSP is NP-complete; unique-solution detection is also
  hard in general (Valiant-Vazirani line of results).

## What Mizan adds (combination, not a claim of first invention)
Dynamic per-seed relational rules between named symbols on a
variable-size board (direction/distance, allowed/forbidden
sides, counts, betweenness, closeness), interlocked with a
colour law (colour forced by position + symbol index), witness-
first generation, propagation uniqueness certificate by construction
(exact counting audit-only), plan/execution diagnostic modes, adaptive level
ladder, branch leaderboard track, Lean boundary proofs with
refutations. To our knowledge, no surveyed system combines all of these
(survey notes without a dated source list; treat as a
positioning summary, not a verified prior-art claim); that is
a combination claim, not "first/only" proof.

## Memorisation bound (explicit premises)
At level with board s x s and n distinct symbols, placements
alone number P(s^2, n) = s^2!/(s^2-n)!; rule sets, palettes,
colour laws and symbol subsets multiply this. If tasks are
drawn uniformly from a space of size N and a model only recalls
stored answers for k distinct tasks, its recall-only success on
a fresh uniform task is at most k/N. This bounds instance
memorisation only. It does NOT rule out schema learning:
learning the generator grammar / solving procedure is exactly
the capability being measured, and held-out rule types are
needed to test transfer beyond the grammar.

## Difficulty honesty
General CSP is NP-complete, but Mizan instances carry an exact-
relative spanning skeleton, so a solver that finds the skeleton
propagates in polynomial time. Difficulty for a language model
is therefore empirical (inference + working memory + execution
under interacting stated rules), not a proven NP-hardness claim
per instance. Enlarging the board alone mainly scales output;
relational interaction changes the problem kind. Whether scores
predict general capability remains the open hH premise.

## Rule-count control, feasibility, interaction, error kind
- Manual control: `--param rules=N` (with size/symbols/level).
  Small shapes have a hard feasible maximum
  (`max_feasible_rules`); exceeding it is a loud error.
- Task space vs solution space: each added universal rule
  type/parameter multiplies the generated task space (at least
  doubling per binary choice, 2^k for k choices, proven in
  Lean); adding a constraint to one fixed task shrinks its
  solution set to exactly one by construction. The guarantee
  is explosive task-space growth, not solution growth.
- Nonlinear interaction is measured, not asserted: metadata
  reports rule kinds, coupling edges, independent cycles and
  mean degree of the symbol-coupling graph.
- Thinking vs execution errors are separated by mode:
  plan (inference), oracle-plan (execution only), plan-board
  (both, diagnosed), repair (violation detection). A valid
  plan with a wrong board is an execution error; an invalid
  plan is a thinking/inference error.

## Adversarial weakness hunting
`extension hunt --name relational-rules --seed-start S
--budget B --outcomes 101 --flaw plan|execution|colour|form
[--param level=.. --param rules=.. ...]`: manual control of
seed, budget and every dynamic parameter; automatic escalation
(level/rules rise per pass), seed search, and flaw targeting
(plan -> plan-board, execution -> oracle-plan, colour ->
board, form -> plan). Fairness: fresh seeds, ideal never in
the prompt, explicit bounded budget. A caught flaw is bounded
failure evidence on certified tasks; it does not prove the
model absolutely weaker than the engine in all intelligence
(finite failure does not imply universal failure, proven in
Lean). Exhausting the budget with all passes bounds the
attack, not the model.

## Inference-breaking test (50 questions, zero target)
`extension break --name relational-rules [--count 50]
[--level-lo 0 --level-hi 20] [--seed-start S] [--param
mode=...]` emits the allocated battery; with `--outcomes`
(0/1 aligned with allocation) it reports the smallest level
with sustained zero above it (least complexity / smallest
area where inference breaks), last pass level, and a
reverse-engineered threshold score (breaking level over the
0..=20 ladder, x100) with uncertainty interval between
last-pass and breaking levels. Manual: count/range/mode/seed;
auto: middle-out adaptive allocation. The score is a
threshold index inside this engine, not a general-
intelligence proof.
