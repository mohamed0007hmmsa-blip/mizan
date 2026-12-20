# Dual-Certificate Cycle-Regret Witness + unified deviation algebra

Local development, 2026-12-19. No upload. Copilot is final
reviewer only, after this work; that review has not happened
yet, so Mohamed's upload gate (final algorithm judged very
strong by the models, after final review) is NOT met.

## Formula

Witness permutation `pi`, potentials `u, v`, reduced kernel
`r` with `r[i][pi(i)] = 0`, `r[i][j] > 0` off witness.
Presented costs `c[i][j] = u[i] + v[j] + r[i][j]`.
For any permutation answer `sigma`:

    cost(sigma) = sum(u) + sum(v) + regret(sigma)
    regret(sigma) = sum_i r[i][sigma(i)] >= 0

Equality iff `sigma = pi`: unique optimum, dual certificate.
Regret decomposes additively over cycles of the relative
permutation `pi^-1 o sigma`; each nontrivial cycle is one
precise error pattern with its own charge. Floor
`delta = min off-witness r` forces wrong regret `>= 2 delta`
(a permutation moves at least two points). Margin `mu`
(minimum wrong regret) gives perturbation stability:
entrywise noise `epsilon` with `2 n epsilon < mu` cannot
dethrone the witness. Tight cells: one tight off-witness
cell keeps uniqueness; a whole tight alternating cycle
creates a second optimum (controlled puncture).

Unified deviation algebra: every witness-certified family
supplies witness + certificate + deviation (zero exactly on
the ideal class, additive over degrees of freedom). One
profile type carries deviation, scale, pattern signature;
relative score `scale / (scale + deviation)`, two-model
pattern comparison, one-model consistency across tests, and
generation guidance (escalate / target dominant pattern /
confirm on fresh seeds) are shared code. DCCRW regret and
syndrome weight are two instances; grid content deviation,
mosaic deviation etc. plug in the same way when they expose
an exact deviation.

## Mohamed's final criteria, checked honestly

- Upload only after final algorithm judged very strong:
  NOT YET. Copilot final review pending; prior-art and
  adversarial reviews rate the mathematics classical
  (mechanism novelty ~1.5/10, protocol composition ~4/10).
- Lean proves it measures all possible/random tests:
  IMPOSSIBLE as stated, and refuted in Lean
  (`deviation_algebra_not_validity`). Lean proves: for any
  family that supplies witness+certificate+exact deviation,
  deviation is zero iff ideal, additive, relative score
  monotone, profile total zero iff all ideal, zero deviation
  forces escalation. A test type with no witness/certificate/
  exact deviation does not enter headline measurement. That
  deviation measures general intelligence is premise hH,
  empirical, not algebraic.
- Precise patterns any type: pattern signature per family
  (cycle lengths+charges here; syndrome support/weight;
  grid error kinds/axes). Precision is exact within a family;
  cross-family pattern meaning needs calibration.
- Compare inference deviation from ideal: yes, exact regret
  deviation, decomposed by cycle.
- Relative score interprets thinking strength/pattern across
  tests: relative score is monotone in deviation and bounded
  in (0,1]; interpretation across tests requires the scale
  convention and difficulty calibration (Lean refutation
  `relative_score_needs_scale`). Not yet calibrated on models.
- Compare another model or logical consistency/deviations:
  implemented (`compare_models`, `consistency`), pattern
  similarity + outcome agreement + mean relative scores.
- Same algorithm guides generation: implemented
  (`generation_guidance`): zero deviation -> escalate;
  dominant repeated pattern component -> targeted generation;
  otherwise confirm on fresh seeds (locked confirmation).
- All engine algorithms interconnected, one generalized
  algorithm any test: the deviation algebra is the shared
  layer; existing families still need adapters exposing exact
  deviation+pattern into `DeviationProfile` before this is
  literally one code path for every branch. Not done yet.

## Prior art (targeted search, not exhaustive absence)

Assignment duality, potentials, reduced costs, complementary
slackness: classical (Hungarian algorithm, Kuhn 1955).
Planted assignment generation and inverse assignment problem:
established. Regret = objective gap; k-best assignment gap
(Murty 1968). Cycle decomposition of two matchings and
negative-cycle optimality: classical min-cost flow. Tight
graph alternative optima / Dulmage-Mendelsohn SCC
characterization: classical. Assignment sensitivity/stability
radius: established research. Witness-first certified
benchmark generation: present in recent procedural-benchmark
work. Exact combination (planted dual-certified assignment +
prescribed gap/margin + cycle-regret error taxonomy +
SCC-controlled punctures + coupled multilayer tight
certificate + empirical calibration) not found in searched
sources. Novelty is protocol composition, not mechanism.

## Proof and code evidence (local, rerun)

- Lean `lean/DualCycleWitness.lean`: 51 theorems, compiles
  exit 0 with Lean 4.36.0, `#print axioms` for every theorem,
  zero `sorryAx`, standard axioms only. Corpus count:
  51 files, 2,619 theorems, 55,287 lines, INDEX matches,
  both proof copies synchronized.
- Rust `engine-complexity::dual_witness`: 13 new tests;
  package 117 lib + 7 + 4 integration tests pass.
  Exhaustive: 360 instances (n=2..7, 60 seeds each),
  354,720 answers checked: unique optimum, regret identity,
  cycle regret sum, moved = cycle rows, margin bound.
- Empirical breaking: tight-cycle puncture -> exactly 2
  optima; one tight cell -> still 1 optimum; noise inside
  stability radius -> witness unique 30/30; noise at 4x
  margin -> breaks 30/30; Hungarian recovers witness on
  explicit matrix 200/200 (shortcut: difficulty must come
  from presentation layer); greedy row-min recovers 0/200
  under masking potentials; pair-swap trap local optimum is
  not global; scaling kernel x100 scales regret x100, same
  pattern; negative coupling rejected; invalid answers
  rejected loudly.
- Clippy with rustc 1.100 fails on pre-existing
  `engine-text` deref lints (3 errors), not in new module;
  disclosed, not fixed here (one file, one owner).

## Kill criteria (dual-cycle namespace)

Historical rename note (2026-12-20, local and unuploaded): this
section originally used the bare labels K1-K7 for the dual-cycle
criteria below. Those labels collided with the separate
syndrome-witness K1-K7 list, whose status matrix counts 21 clauses.
The dual-cycle labels are therefore renamed DC-K1 through DC-K7
throughout this file. This is a namespace rename only: the seven
criteria and their wording are unchanged, none of DC-K1 through
DC-K7 has been adjudicated, and they are not counted in the
syndrome-witness list's 21 clauses. Bare K1-K7 in this note names
only the historical dual-cycle labels and the syndrome-witness
list, never a current dual-cycle criterion.

DC-K1 exact prior art for the full protocol. DC-K2 greedy/statistical
leak recovers witness under intended distributions. DC-K3 margin/
gap does not predict model failure after controlling n, scale,
prompt length. DC-K4 cycle-regret profile adds nothing over
Hamming distance + total gap for predicting future errors.
DC-K5 multilayer collapses to summed/independent assignments
(proven for shared answer) or coupled version loses tight
certificate. DC-K6 presentation layer cannot hide assignment
structure without leaking witness (Hungarian shortcut).
DC-K7 deviation profiles across families do not predict transfer
(hH fails empirically for this branch).

## Versus syndrome candidate

Syndrome: general vector, sparse-error decoding from
compressed checks, triangular certificate reconstructs witness
easily. DCCRW: bijection degrees of freedom only, but exact
graded deviation with cycle anatomy, margin/stability, and
puncture control; explicit matrix has polynomial shortcut.
Neither is a new mathematical mechanism from nothing; both
are classical cores with a witness-first measurement protocol.
DCCRW's advantage is measuring the permutation-error geometry
Mizan actually observes, with deviation comparable across
tests through the unified algebra.
