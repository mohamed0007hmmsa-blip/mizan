# Correspondence, stereotypy and adversarial attacks

Randomised adversarial testing **beside** formal proof
(Mohamed's criterion, 2026-12-18), plus the distribution /
stereotypy metrics that show whether issued tasks actually vary.
Nothing here upgrades a claim: every criterion carries a proof
level, and a green fuzz run means only "no counterexample found
within this seed and budget".

## What was built

| Module | Responsibility |
|---|---|
| `crates/engine-uniqueness/src/independent.rs` | Second implementation of rule semantics from the documented spec (`spec_satisfies`, no reuse of the checker/geometry/rounding), full-domain brute force (no reduced domain, no symmetry classes, no pruning), cross-audit of `check_rule` / `count_solutions` / `prove_unique` / `check_uniqueness` on every small drawing, seeded edge-biased fuzz over all 11 rule kinds, proof-level labels |
| `crates/engine-text/src/prompt_ast.rs` | Prompt AST: independent inverse parser for the WRITE prompt, byte-exact render round-trip, labelled semantic gaps, prompt mutation attack (no silent parser acceptance) |
| `crates/engine-audit/src/stereotypy.rs` | Distribution/stereotypy metrics: entropy, effective distinct count, max share, duplicate rate, pairwise Jaccard (capped pairs), rule-kind/shape coverage (flexibility), log10 state space, exhaustive-feasibility fraction, thinking-cost proxies |
| `crates/engine-complexity/src/adversarial.rs` | Suite runner composing the criteria with proof levels; one-cell mutant + novel-symbol domain-extension attack; small constrained/unconstrained batteries |
| `crates/engine-cli/examples/adversarial_dump.rs` | Larger-budget runner printing JSON |

Run: `cargo run --release --example adversarial_dump -- [seed] [fuzz_cases] [battery]`

## Proof levels (labels travel with every report)

| Level | Meaning | Confirms a headline task? |
|---|---|---|
| `lean-abstract-theorem` | Abstract model theorem in Lean | No (not by itself about this binary) |
| `exhaustive-enumeration` | Engine counter exhausted the space | Yes (existing policy) |
| `propagation-certificate` | Forced-propagation certificate | Yes (existing policy) |
| `independent-exhaustive-small` | Independent implementation exhausted a small space | No — audit evidence |
| `property-fuzz-empirical` | Seeded random attack found no counterexample in budget | No — empirical |
| `diagnostic-metric` | Distribution / cost measurement | No — descriptive |
| `unproven` | Budget exhausted / stalled / not checked | No |
| `refuted-not-unique` | Second solution exhibited | No (settled negatively) |

## Attack criteria

1. Independent semantics + uniqueness fuzz: edge-biased rules
   (0 / over-cap counts, p in {0,1,25,33,50,67,99,100},
   duplicate equal-division values, mixed value1 == value2,
   out-of-bounds positions, values outside the palette,
   reversed exclusions, negative/zero tiling periods, radius-2
   adjacency, construction rows 0..h+1), each case exhausted
   over the full domain and compared against every engine path.
   Engine panics are caught and reported as mismatches.
2. Generated small tasks audited exhaustively (independent).
3. Prompt AST correspondence on every battery task.
4. Prompt mutation attack: anything the parser accepts must
   render back byte-for-byte.
5. One-cell mutant + domain-extension attack on unique tasks,
   including a novel symbol in unconstrained mode.
6. Stereotypy diagnostics with denominators and flags;
   duplicate prompts are the one hard failure.

## Findings (2026-12-18 run, seed 24301)

### Fixed: counter/propagator disagreed with checker semantics

The fuzz attack found, and this change fixes, three classes
where pruning/propagation assumed more than the documented
semantics (valid generated tasks never contain these shapes, so
issued-task behaviour and the ruler are unchanged; imported /
custom rule sets could):

- Position rule outside the grid or outside the passed
  alphabets: `count_solutions` panicked (missing class) or
  counted an out-of-domain drawing; `prove_unique` panicked
  (overflow / token lookup). Now count 0 / contradiction.
- Mentioned value outside the alphabets entered the reduced
  domain: e.g. `mixed n1=2` of a symbol outside the alphabet
  was "solved" with forbidden drawings (brute 0, engine 1).
  The reduced domain is now intersected with the alphabets.
- Duplicate values: `equal_division values=blue,blue each=1`
  requires an unlisted filled cell (total counts duplicates,
  per-value counts collapse), but the static filter and the
  propagator forbade unlisted values; `mixed value1==value2`
  pruning counted value2 cells that are not in the remainder.
  Both prunings are now sound for duplicates. Probing that
  reaches a contradiction now reports `contradiction` instead
  of panicking.
- A second fuzz seed (777, 1000 cases) found the counter's
  `fillable` bound counting only classes that can hold a
  *tracked* pair: when every tracked value is outside the
  domain (e.g. percentage of an out-of-palette colour),
  `fillable` was 0 and pruning killed valid branches -- in one
  case claiming `unique` (exhaustive) for a rule set with 9
  brute-force solutions. `fillable` now counts classes whose
  domain contains any filled value. The same run found the
  prompt parser silently accepting a leading-zero grid size
  (`02`); canonical spelling is now required.

### Fixed: unconstrained uniqueness claim vs prompt/scorer

In unconstrained mode the prompt says "Any symbol may be used"
and the scorer accepts any symbol, but uniqueness was proven
over the finite palette (default symbols + A–D). Witness
(seed 7 battery): a unique-labelled task whose ideal symbol
`D` could be swapped for a novel symbol (`§`), one cell or
whole-symbol, while satisfying every rule — the scorer would
give that non-ideal drawing verdict 1. Rate in that battery:
13 counterexamples among 4324 mutants over 50 unique
unconstrained tasks (constrained battery, same seed: 0 of
1200).

Decision (2026-12-18): keep the any-symbol prompt and scorer —
testing with all symbols allowed is an intentional measurement
axis — and expand the uniqueness proof instead of restricting
the palette. Generation now proves uniqueness over the
**expanded domain**: palette + every symbol the rules mention
+ one fresh representative symbol mentioned by no rule. One
representative decides the infinite domain, because mapping
every symbol outside the expanded alphabet to the
representative preserves satisfaction of every rule kind
(mentioned values are fixed; filled/empty and block equality
are preserved), so a second solution over all symbols would
map to a second expanded-domain solution, which would have to
equal the ideal — but the ideal never uses the representative.
Discriminators added by the loop (and difficulty-floor repair
rules) are forbidden from mentioning the representative, or it
would stop being fresh and the next novel symbol could slip
through; the difficulty floor also tests a novel-symbol
one-cell neighbour. Implemented identically in Rust
(`uniqueness::enforce_uniqueness_expanded`) and, at that date, the
Python reference (`engine.uniqueness.enforce_uniqueness_expanded`,
since deleted), so seed-for-seed equivalence held; constrained tasks are
unchanged. The seed-7 unconstrained battery is kept as a
regression test: the domain-extension attack now finds 0
counterexamples among its unique tasks, and the same attack
still catches a hand-built false-unique task.

### Labelled prompt/semantics gaps (2026-12-18; closed 2026-12-19)

Historical record: these gaps were present in generated
prompts and labelled per task. The prompt-correspondence gate
closed them on 2026-12-19: current wording states the computed
meaning literally, `semantic_gaps` returns none for current
wording, and any named gap is a hard issuance failure. The
gaps were:
shape sentence is not a scored rule; tiling leaves empty cells
unconstrained; radius-2 adjacency is horizontal-only (prompt
does not say so); construction constrains only pyramid cells;
percentage is a half-up required count, not a literal percent;
percentage sentence omits the op (generation always emits
`==`; an imported `>=`/`<=` rule fails AST correspondence
loudly instead of silently).

## Resource impossibility and thinking cost

Exhaustive checking is a resource impossibility beyond tiny
grids: state space is `(1 + colours x symbols)^cells`, reported
in log10 so huge bounds stay finite and cheap
(`log10_state_space`, O(1) per task). Default-size generated
tasks sit at mean log10 state space ~84 (max ~257 in the
30-task sample): none is exhaustively feasible, so their
uniqueness rests on propagation certificates / pruned counting
with node budgets, and any task where those stall must stay
`unproven`, never issued as unique. Stereotypy metrics are
O(total cells + rules) with pairwise similarity capped at 2000
deterministic pairs, so measuring non-stereotypy does not itself
need the impossible enumeration. Thinking-cost proxies (log10
state space, prompt chars per filled cell, rules per cell,
position-rule fraction) bound naive search/reading cost; they
do not measure a model's internal thinking cost and must not be
reported as such. Flexible rules are measured as coverage
(distinct rule kinds / 11, shapes / 10, size ranges, palette
variation) plus entropy — coverage alone is not diversity if
entropy collapses, which is why both are reported.

## Limits

- Fuzz covers small grids exhaustively per case; large-grid
  behaviour is covered only by mutant/domain attacks and
  metrics, not by enumeration. That gap is structural
  (resource impossibility), and the labels say so.
- The independent semantics is a second implementation of the
  same documented spec; a spec-level misunderstanding shared by
  both implementations would not be caught. Prompt gaps above
  are exactly the places where wording and spec diverge.
- Stereotypy thresholds (duplicate prompts, max share > 0.5,
  normalized entropy < 0.5, Jaccard > 0.8, position fraction
  > 0.4) are diagnostic prompts to investigate, not verdicts.
- Malformed rule vocabulary (unknown axis/direction/radius/op,
  non-integer parameters) panicked in engine paths at the
  2026-12-18 record date, by the Python-raises contract; total
  parsers and `try_*` variants have since expanded, so re-check
  this boundary before citing it as current. The attack
  generator stays inside the documented vocabulary and attacks
  values/bounds/palettes.
