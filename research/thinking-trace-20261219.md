# Thinking-trace tracking + possibility-space checking — research basis (2026-12-19)

Local only, not uploaded (Mohamed's order).

## Highest existing approaches found

- Semantic dependency-aware trace diff: decompose traces into atomic
  reasoning units, infer premises each step depends on, align traces
  structurally, judge divergences with a verifier. No canonical
  "git diff for reasoning" exists yet.
  https://stevemurr.com/posts/git-cognition-reasoning-trace-diff/?from=code
- PARC: linear CoT -> premise-linked DAG; verifying a step only
  against its identified premises improves error identification
  6-16 points over full-prefix verification. (via survey above)
- CoTJudger: atomize, dependency graph, Shortest Effective Path,
  structural redundancy instead of token count alone. (via survey)
- VeryTrace: traces as compilable programs; explicit dependencies,
  executable arithmetic, deduction schemas, deterministic checks
  where mechanizable + targeted semantic audits elsewhere;
  step-level error localization and repair.
  https://arxiv.org/html/2606.24124
- ProcessBench: step-level error localization is the most mature
  subproblem; critic judges / PRMs. (via survey)
- No-good cut uniqueness: find one solution, add a constraint
  forbidding exactly that assignment, solve again; infeasible =>
  unique, feasible => second answer (and where it differs is where
  a clue is missing).
  https://tylerjpeters.github.io/blog/exactly-one-answer
  https://washi.ohtaman.dev/exercises/?id=042&lang=en
- Certifying CSP propagation: proof-logging propagators emit a
  machine-checkable certificate; witness checking is cheap,
  unsatisfiability/optimality needs the certificate.
  https://eprints.gla.ac.uk/343441/3/343441.pdf
- Temporal error-pattern mining (AgentTAC): corpus-level, anchor at
  newly introduced errors, filter propagated cascades, bounded
  backward segment enumeration ending at error anchors, rank by
  failure rate and coverage.
  https://en.papernotes.org/EMNLP2026/llm_reasoning/agenttac_mining_temporal_action_context_error_patterns_from_agent_traces_1637/
- Sequential pattern mining: frequent subsequences, anti-monotone
  (Apriori) pruning, PrefixSpan pattern growth.
  https://www.edgepedia.org/sequence-mining

## What Mizan implements from this (novel combination, local)

`crates/engine-complexity/src/thinking_trace.rs`:

1. Premise DAG per trace (declared dependencies, validated:
   no forward references), executable arithmetic verification,
   first-error localization, cascade (poisoned downstream) count,
   newly-introduced vs propagated errors.
2. Shortest effective path = backward dependency slice from the
   conclusion; redundancy and effective-token ratio.
3. Effort/token tracking and two-model comparison: tokens,
   effort, tokens per correct step, redundancy, error patterns.
4. Semantic trace diff: step alignment by token similarity,
   dependency-edge diff, first divergence.
5. Temporal error-pattern mining over error-kind sequences:
   bounded frequent subsequences anchored at errors, support and
   failure-rate ranking, anti-monotone pruning.
6. No-ideal smart checking: executable constraint verifiers +
   declared synonym/semantic-equivalence checking without any
   ideal answer; labelled heuristic where semantic, never proof.
7. Possibility-space engine (any modality: text/language/3D/...):
   abstract CSP variables/domains/constraints, AC-3 propagation,
   backtracking enumeration, no-good-cut uniqueness proof by
   exhaustion of the declared finite space, OR witness-first
   generation where the solution is produced directly with the
   puzzle and pinned by interlocking constraints -- generation
   complexity axes (variables, domain, constraint kinds) grow the
   production space multiplicatively while checking stays cheap.

Honest limits: semantic equivalence/NLI-lite is heuristic, not
proof; brute-force uniqueness is exact only inside the declared
finite space and budget; trace premises are declared/extracted,
not hidden cognition.
