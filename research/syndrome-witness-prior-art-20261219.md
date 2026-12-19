# Red-team / prior-art attack: Syndrome-Coded Witness Generation (SCWG)
# and Proof-Carrying Adversarial Synthesis with Locked Confirmation (PCAS-LC)

Date: 2026-12-19. Independent attack note. Web search only; no code changed.

## 0. Verdict up front

**SCWG: no exact combination found in search, but every load-bearing component
is old, and the central diagnostic claim is weaker than it sounds.** Witness-first
(planted-solution) generation, triangular/forced-propagation uniqueness,
Reed–Solomon/Vandermonde redundancy, syndrome decoding of a sparse error pattern,
threshold/erasure ambiguity, cognitive-diagnosis identifiability, misconception
distractors, fault-dictionary syndromes, and LLM failure signatures all exist
separately. What was *not* found is the specific packaging: a modality-general
LLM-measurement generator that (i) plants a witness, (ii) certifies uniqueness by
triangular pinning, (iii) adds Vandermonde checks over the degrees of freedom so
a wrong answer's syndrome decodes its sparse error pattern, (iv) punctures pins
for exactly-controlled ambiguity probes, and (v) compares error patterns across
models. That is a **recombination with a possibly novel application**, not a new
mathematical mechanism. Worse, two structural objections cut deep:

1. **The engine already knows the ideal, so syndrome decoding is information-
   losing.** Exact error `e = y − c` is available by subtraction. `s = He` is a
   many-to-one compression of `e`. Syndrome only adds value under extra
   constraints that must be stated: blind scoring without storing the ideal,
   compact cross-task fingerprints, privacy, streaming, or checks shown to the
   model for self-verification. Without one of those, "syndrome uniquely
   decodes the error" is a worse way to obtain information already in hand.
2. **Shown-vs-hidden dilemma.** If the redundant checks are shown to the model,
   they are extra constraints and a potential linear-algebra shortcut around the
   intended relational/spatial reasoning. If hidden, they do not change task
   difficulty at all; they are scoring-side encoding only. Either horn must be
   owned in the claim.

**PCAS-LC: recombination, clearly.** Proof-carrying artifacts (Necula 1997),
adversarial/dynamic benchmark collection (Dynabench/ANLI), counterexample-guided
synthesis, preregistration + holdout confirmation, hash commitments, reusable
holdouts, and e-values/anytime-valid sequential testing are all established.
The possibly-new part is only the specific protocol wiring for LLM measurement.
Its value is methodological hygiene, not a new guarantee — and it has failure
modes (selection bias, commitment grinding, adaptive-null invalidity) that the
name must not be allowed to paper over.

Absence-of-evidence caveat: web search cannot prove nobody has done the exact
combination (paywalled psychometrics, patents, non-English literature, internal
lab work). Honest wording is "we found no prior work combining …", never
"first/only" unqualified.

---

## 1. SCWG decomposition: what is known

### 1.1 Witness-first generation with unique solution — known
Planting a solution then generating constraints around it is standard:
planted-solution SAT/CSP benchmarks ("first assign a configuration to all
variables, and then choose only constraints compatible with this configuration";
quiet planting; planted assignment becoming unique after enough clauses)
https://arxiv.org/abs/1311.4821v3 and
https://storage.googleapis.com/arxiv-dataset/arxiv/arxiv/pdf/0902/0902.4185v2.pdf .
Solution-first puzzle generation with uniqueness guard is the standard Sudoku
recipe (fill grid = witness, carve clues, keep removal only if still unique)
https://www.oncebooks.com/blog/how-we-guarantee-one-solution-sudoku and
https://voiddo.com/blog/sudoku-generator-python-unique-solution .
For LLM benchmarks specifically, ZebraLogic generates a solution grid first,
creates clues consistent with it, then minimises clues while a SAT solver
verifies the solution stays unique; metrics include puzzle-level and cell-wise
accuracy https://huggingface.co/blog/yuchenlin/zebra-logic .
So "generated witness-first with unique ideal" cannot be claimed as novel for
LLM measurement; at most the certificate *form* (below) differs.

### 1.2 Triangular pinning certificate — known mechanism, maybe new packaging
A certificate that orders variables so each is forced by earlier ones is:
unit propagation / Boolean constraint propagation (forced moves, implication
graphs, reason clauses) https://spin-arb.github.io/knuth-fascicles/concepts/unit-propagation/ ;
constraint propagation to singleton domains as a no-search uniqueness proof
https://www.egtry.com/constraint-propagation/the-reduced-domains/ ;
triangular linear systems solved by substitution (Gaussian elimination's end
state). Sudoku "singles" chains are the same idea. The honest residual claim is
narrow: a *uniform, machine-checkable, modality-independent pinning order*
emitted by the generator and re-verified by the engine, instead of a solver
re-search (ZebraLogic-style SAT check) or per-family ad-hoc proof. That is an
engineering/protocol choice with real benefits (cheap verification, no solver
trust), but it must be sold as such. Note also: triangularity caps difficulty
type — a fully forced chain has no branching/search; it measures propagation
execution, working memory and form discipline over a long chain, not planning
under uncertainty. If difficulty claims need search, pins must be only part of
the constraint set, and then uniqueness needs the rest proved some other way.

### 1.3 Vandermonde / Reed–Solomon redundancy + syndrome decoding — classical
RS codes (1960): `[n,k,n−k+1]_q`, MDS, `t=n−k` check symbols detect `t` errors
or correct `⌊t/2⌋` unknown-location errors, correct `t` erasures
https://en.wikipedia.org/wiki/Reed%E2%80%93Solomon_error_correction .
Singleton bound / MDS characterisation (any `k` symbols determine the codeword;
any `n−k` columns of `H` independent) https://algorithm.tamnd.com/singleton-bound/ .
Syndrome `s=He` depends only on the error; cosets share a syndrome; coset-leader
decoding; miscorrection beyond radius
https://learn.nydusfoundation.org/fa/learn/math/courses/u-information-theory/syndrome-decoding-and-hamming-codes/print/
and https://dranirbanchakraborty.com/learn/error-correction-coding/syndrome-decoding-and-the-standard-array .
Vandermonde measurement matrices for sparse recovery / compressed sensing /
group testing, explicitly noted as equivalent to syndrome decoding over finite
fields https://arxiv.org/pdf/1110.0279 . None of this is new; the only question
is whether applying it to *model answers as received words* is new (see §2).

### 1.4 Cognitive diagnosis + identifiability — known, and it is the real neighbour
Cognitive diagnosis models (DINA/G-DINA etc.) infer latent attribute profiles
from item responses via a Q-matrix; identifiability of profiles/parameters from
Q-matrix structure has necessary-and-sufficient conditions
https://par.nsf.gov/servlets/purl/10057909 and
https://bookdown.org/mehdirajeb/CDM/global-identifiability-of-the-dina-and-dino-model.html .
Rule-space / Tatsuoka lineage: ideal response patterns from an incidence matrix,
diagnosing knowledge states and misconceptions
https://psycnet.apa.org/record/1997-04452-001 .
Diagnostic distractors: each wrong option encodes a named misconception, turning
a wrong answer into a labelled diagnosis
https://examweaver.com/guides/writing-diagnostic-multiple-choice-distractors .
Difference that helps SCWG: CDM identifiability is statistical/probabilistic
(slip/guess, population parameters); SCWG identifiability is deterministic and
algebraic for sparse coordinate errors. Difference that hurts SCWG: CDM
diagnoses a *cause* (missing attribute/misconception); a syndrome diagnoses
*where* coordinates differ, not why. One misunderstood rule can flip many
cells (dense `e`); many different causes produce the same `e`. Calling syndrome
output "diagnosis" without a validated cause-mapping overclaims by exactly the
gap CDM/distractor work exists to fill.

### 1.5 Syndrome-as-diagnosis in engineering — known
VLSI fault diagnosis: fault dictionary / test syndrome per fault, matching the
observed syndrome to locate the fault, functionally-equivalent faults sharing a
syndrome https://pld.ttu.ee/diagnostika/theory/faultdiagnosis.html and
https://www.eng.auburn.edu/~vagrawal/COURSE/E7250_05/REPORTS_PROJ/Ray_diagnosis.pdf .
This is the closest conceptual prior art to "syndrome uniquely identifies the
fault": designed test patterns so fault syndromes are distinct. SCWG differs in
that the "faults" are model answer errors and the code is MDS-algebraic rather
than a simulated dictionary — a real but incremental difference.

### 1.6 LLM error-pattern signatures — known, non-algebraic
ErrorMap/ErrorAtlas: extract a model's "failure signature", taxonomy of errors
across 83 models / 35 datasets https://arxiv.org/html/2601.15812 .
ProbeLLM: structured failure modes, failure-aware embeddings, similarity =
shared failure pattern https://arxiv.org/html/2602.12966 .
So "compare error patterns across models" is an active, named goal. SCWG's
differentiator would be *exact algebraic* error coordinates instead of
LLM-judged/embedding similarity — but see §3.6: exact `e` already gives that;
syndrome similarity is strictly worse.

### 1.7 Controlled ambiguity by puncturing — known as threshold/erasure
Shamir secret sharing = RS codeword: any `k` shares reconstruct, `k−1` leave
every secret value equally consistent (exactly `q`-fold ambiguity per missing
independent coordinate, in the uniform model)
https://docs.rs/crate/secret-sharing-rs/latest and https://unseel.com/cs/shamir-secret-sharing .
Underdetermined linear systems: solution count `q^(nullity)`. So "puncture a pin
→ exactly q-fold ambiguity" is rank-nullity, not a discovery. Its use as an
*attack probe* (does the model hallucinate uniqueness / falsely claim
impossibility / enumerate the class?) may be a nice measurement design, but
the counting claim itself is textbook and conditional (§3.4).

### 1.8 Modality-general degrees-of-freedom registry — generic abstraction
A registry mapping modality → latent DOF vector → rendering → acceptance is a
schema/latent-variable architecture. No exact prior art found under that name,
but also no theorem comes free: the hard parts are per-modality (rendering
injectivity, equivalence classes of acceptable answers, quantisation so that
"Hamming error on DOF" matches perceptual/semantic error). The registry
*organises* those proofs; it does not supply them. Claim it as architecture,
not as proven modality generality, until at least two modalities have the
injectivity/equivalence proofs and error-metric validation.

---

## 2. Is the exact combination found?

Searches run (paraphrased): error-correcting codes + cognitive diagnosis /
assessment / misconception; syndrome decoding + assessment/diagnosis/benchmark;
"syndrome-coded" + puzzle/benchmark/witness; RS/Vandermonde + puzzle generation
+ unique certificate; LLM benchmark error diagnosis/signature; coding theory +
educational assessment; fault-diagnosis syndrome; planted CSP; unit propagation
certificate; compressed sensing/group testing syndrome.

Result: **no source combining all of** witness-first LLM puzzle generation +
triangular pinning certificate + Vandermonde redundant checks over DOF +
syndrome decoding of model errors + puncture-controlled ambiguity +
cross-model error-pattern comparison. Nearest neighbours each cover a proper
subset: ZebraLogic (witness-first unique LLM puzzles, solver-verified, cell
accuracy — no code/syndrome), fault dictionaries (syndrome→fault — hardware,
simulated), CDM (identifiable diagnosis — statistical, cause-level),
ErrorMap/ProbeLLM (model failure signatures — semantic, no guarantee),
Shamir/RS (threshold ambiguity + correction — communications/crypto).

Therefore a *combination/application* novelty claim is defensible if worded as
in §5. A mechanism novelty claim is not.

---

## 3. Strongest objections (red team)

### 3.1 "The engine already knows the answer" — syndrome is lossy compression
In witness-first generation the ideal `c` is stored/regenerable. For any reply
`y`, exact error `e=y−c`, its weight, positions, and values are known exactly,
for *all* weights, no radius limit. Syndrome `s=He` (`r` symbols) cannot add
information about `e`; it can only lose it (coset size `q^k`). So every SCWG
diagnostic claim must specify what constraint makes `s` the right object:
(a) scoring without access to `c` (blind/third-party scoring from checks only),
(b) compact fingerprint for storage/comparison at scale, (c) proving an error
bound without revealing `c`, (d) checks given to the model. If none applies,
the honest description is: "we compute a redundant algebraic fingerprint of an
error we already know exactly." That may still be useful (b), but it is not
error *discovery*.

### 3.2 Shortcut: solving the linear system directly
If checks are visible and stated over recognisable coordinates, a model (or a
fine-tuned specialist) can ignore the intended rules and solve/interpolate the
linear system — polynomial-time, algorithmically stereotyped. Is that the
measured skill or a trivialisation? It depends on the construct claim:
- If the construct is "general capabilities", linear-system execution is one
  narrow, trainable procedure; success via it inflates the score (construct-
  irrelevant variance / shortcut), failure via arithmetic slips deflates it.
  LLM linear-algebra execution is itself brittle and dimension-sensitive
  (failure modes shift from execution errors to abandonment as size grows;
  see LinAlg-Bench summary https://bittide.aicompass.dev/article/c8861ed0-4300-4922-82e9-ba30df12084f ),
  so the shortcut path measures arithmetic working memory, not the intended
  relational reasoning.
- Defences and their costs: hide checks (then §0 horn 2); disguise coordinates
  by per-coordinate symbol permutations / nonlinear relabelling (Hamming
  distance and uniqueness preserved, linearity hidden from model, engine maps
  back before syndrome — promising, but then checks as presented are no longer
  visibly Vandermonde and self-verification value drops); make checks
  insufficient alone (rank < DOF, only redundancy — but then combined with
  pins they may still shortcut the pinned part); randomise basis/affine
  transforms (preserves linearity; a trained solver learns the invariant
  algorithm — stereotypy moves up one level).
  Required evidence: check-only ablation (§6, K2). Without it, shortcut audit
  is incomplete by the project's own standards.

### 3.3 Distance ≠ difficulty; more redundancy can mean easier
Minimum distance `d=r+1` controls separation of valid answers and correction
radius. It does not control cognitive difficulty, and sign may invert: larger
`r` = more constraints shown = more self-checking, more chances to cross-verify,
possibly easier; or longer prompt = more reading load. Difficulty must be
calibrated empirically per family (accuracy vs size, coupling, chain length),
never inferred from `d`. Also correction radius `⌊r/2⌋` is a property of the
*scorer's* decoding, not of the task facing the model — conflating the two in
difficulty claims is a category error a reviewer will flag immediately.

### 3.4 Puncture claim is conditional, and fights the redundancy
"Exactly q-fold" holds only if: the punctured pin removes exactly one
independent DOF (rank drops by 1), that coordinate ranges over all `q` values
with no other constraint pruning (bounds, rendering, equivalence, other rules),
**and the redundant checks do not recover it**. But erasure correction is
precisely what RS redundancy does: with checks intact, a punctured coordinate
is typically still uniquely recoverable (ambiguity 1, not q). To get q-fold
ambiguity one must also remove/neutralise enough checks — so the probe design
must state exactly which constraints are removed, and the count must be
verified by enumeration/rank computation per instance, not asserted from the
slogan. Further: q solutions ≠ q equally plausible to the model, and scoring
must declare the acceptance class (any member? enumerate all? declare
underdetermined?) or the probe measures guessing policy, not ambiguity
recognition. Expected score under forced-single-answer is `1/q` by construction;
reporting that as "failure" would be unfair-by-design.

### 3.5 `q > n` limit and blocking losses
Nontrivial MDS/RS length is bounded by alphabet size: RS `n ≤ q` (extended
`q+1`, rarely `q+2`); MDS conjecture territory beyond that
https://arxiv.org/pdf/2012.06183 and
https://people.computing.clemson.edu/~jmarty/projects/lowLatencyNetworking/papers/APPFEC/RSCodesTutorial.pdf .
For a large grid (DOF `n` in the hundreds/thousands) a single RS code forces a
huge field — symbols become large-modulus numbers, arithmetic/rendering burden
explodes, stereotypy worsens. Workarounds each surrender part of the claim:
blocking/interleaving (distance and syndrome become per-block; a dense
systematic error concentrated in one block exceeds its radius while global
weight looks small), product codes (distance multiplies but decoding/syndrome
structure changes), extension fields `GF(q^m)` (coordinate = tuple; "q-fold"
becomes `q^m`-fold; symbol error ≠ cell error), non-MDS codes (radius formula
`⌊r/2⌋` no longer tight/valid as stated). The claim must name which regime it
is in; "Vandermonde checks" at large `n` with small alphabet is impossible as
a single MDS code, full stop.

### 3.6 Syndrome similarity ≠ error similarity (cross-model comparison)
`H` is many-to-one and basis-dependent: different errors share a syndrome
(aliasing, guaranteed beyond radius); similar errors can have unrelated
syndromes (no locality preservation); changing basis/evaluation points changes
`s` for the same `e`. Comparing models by syndrome distance therefore measures
an artifact of `H`. Compare exact error vectors on matched tasks/seeds
(coordinate-aligned), with syndrome at most a compact index/hash. Also
coordinates must be semantically aligned across tasks before "pattern
similarity" means anything; same position in different random tasks is not the
same skill.

### 3.7 Error model mismatch: LLM errors are not sparse iid symbol flips
Unique decoding guarantee covers weight `≤ ⌊r/2⌋`. Model failures of interest
(systematic rule misreading, symbol permutation, layer/row shift) are dense,
correlated, structured — exactly the regime where syndrome aliases to a
low-weight coset leader and *confidently misdiagnoses* (miscorrection). A
decoder that always outputs the coset leader will report a clean sparse story
for a messy systematic failure. Mitigation: bounded-distance decoding with
explicit "beyond radius / undecoded" flag, and always report exact `e` beside
any syndrome decode. Kill test K1 measures how often real model errors are
even inside the radius.

### 3.8 Linear stereotypy / trainability
Vandermonde structure (powers of evaluation points) is one fixed algebraic
family. Once the family is public, training on it teaches the algorithm, not
general capability — the same stereotypy objection Mohamed raised against
anchor skeletons, now in algebraic form. Random seeds do not fix family-level
stereotypy. Diversity claims need distribution-level evidence (K4): template
classifiability, learnability by a small specialist, transfer gap to matched
nonlinear tasks.

### 3.9 Location ≠ cause; form vs content
Syndrome over DOF coordinates says nothing about form errors (parse failure,
extra blank line, truncation) unless form is itself encoded as DOF — and
encoding form into the same Hamming space mixes incommensurable error types.
Keep content syndrome, form score, and cause hypotheses as separate reported
objects, consistent with existing content/form separation.

---

## 4. PCAS-LC: prior art and attack

Assumed shape (from name): adversarially synthesise tasks targeting a model's
weakness, each carrying a proof/certificate of validity (unique ideal etc.),
discover weaknesses on a search set, then confirm on a locked, untouched
confirmation set, with commitments and sequential-valid statistics.

Component prior art:
- **Proof-carrying artifacts**: Necula's proof-carrying code (1997) — producer
  ships machine-checkable proof, consumer checks cheaply; certificate proves
  the stated policy only, under checker/semantics assumptions
  https://algorithm.tamnd.com/proof-carrying-code/ and
  http://people.eecs.berkeley.edu/~necula/ISSS02/isss02.pdf .
  Certificates-in-AI / learner–verifier loops and CEGIS (counterexample-guided
  inductive synthesis) https://cacm.acm.org/research/certificates-in-ai-learn-but-verify
  and https://www.emergentmind.com/topics/counterexample-guided-inductive-synthesis-cegis .
- **Adversarial benchmark synthesis**: Dynabench dynamic adversarial data
  collection, human-and-model-in-the-loop, validated model error rate, rounds
  against current SOTA https://ai.meta.com/blog/dynabench-rethinking-ai-benchmarking/
  and https://dynabench.org/about . Adversarial generation with certificates of
  *robustness* is the dual field (certified robustness: proof no perturbation
  in radius flips prediction) https://cymtrick.github.io/2025/12/18/certified-robustness/ .
- **Preregistration + holdout confirmation**: specify plan before results;
  same data cannot generate and test a hypothesis; holdout split delineates
  exploratory vs confirmatory https://www.cos.io/initiatives/prereg and
  https://pmc.ncbi.nlm.nih.gov/articles/PMC8791887/ .
- **Commitments**: hash commit–reveal, hiding + binding, timestamping
  https://cgi.cse.unsw.edu.au/~meyden/teaching/comp6451/w2/HashApplications.pdf .
- **Reusable/locked holdout under adaptivity**: Dwork et al. adaptive data
  analysis, Thresholdout, holdout reuse overfitting (random labels → 63%
  reported accuracy under adaptive reuse) https://arxiv.org/html/1506.02629 .
- **Sequential testing / e-values**: e-processes, anytime-valid Type-I control
  under optional stopping via Ville's inequality; validity requires conditional
  e-values under the actual filtration/null
  https://www.theorempath.com/topics/e-processes and
  https://arxiv.org/html/2602.06379v1 .

Verdict: **recombination**. No component is new; wiring them for LLM weakness
confirmation is sensible methodology. Objections:
1. **Certificate scope.** A task certificate proves task properties (unique
   ideal, ambiguity count). It proves nothing about the *weakness claim*
   (that failures reflect a general capability gap vs prompt/form/provider
   artifact). "Proof-carrying" must not lend the empirical claim a formal
   aura it has not earned.
2. **Adversarial selection bias / winner's curse.** Searching until failure
   selects extreme tasks; discovery-set failure rate is biased upward as a
   capability estimate (already recognised in project notes re Copilot's
   caution). Locked confirmation fixes this only if confirmation tasks are
   drawn from a *prespecified* distribution — if they are drawn from the same
   adversarially-tuned generator, confirmation replicates the selection, not
   the weakness. Need: confirmation distribution fixed before discovery, or
   weakness stated as a prespecified family-level hypothesis tested on fresh
   seeds *and* fresh families/models.
3. **Commitment grinding.** Hash-committing a seed/plan after searching many
   seeds/plans proves only that the committed one predates reveal. Without
   committing to the generator + seed-derivation rule + search budget/log
   (or public randomness / third-party timestamp of the full protocol),
   "locked" is unenforceable against the operator themselves. Commitments
   bind; they do not prove no peeking, no parallel uncommitted runs, or that
   the confirmation set was untouched.
4. **E-value validity under adaptive generation.** Anytime-valid guarantees
   need a well-defined null and conditional e-values given the past.
   Adversarially chosen next tasks (depending on model replies) break iid
   assumptions; an e-process built as if tasks were iid is invalid, however
   impressive the threshold crossing looks. Either construct genuine
   conditional e-values for the adaptive design or use fixed-horizon
   confirmation with prespecified `n` and no peeking.
5. **Locked confirmation vs provider reality.** Model identity, hidden system
   prompts, quota, and version drift between discovery and confirmation can
   manufacture or erase "replication". Confirmation must log provider/model/
   effort and treat drift as a confound, not a footnote.
6. **Cost/opportunity.** Full PCAS-LC per weakness claim is expensive; if it
   slows the loop without changing decisions (K6), it is ceremony.

---

## 5. Honest novelty wording

Allowed (defensible):
> "We found no prior work combining witness-first generation, a triangular
> pinning uniqueness certificate, Vandermonde redundant checks over the
> degrees of freedom, syndrome decoding of sparse answer errors, and
> puncture-controlled ambiguity probes in one LLM-measurement engine. Each
> component is classical (planted CSP/Sudoku/ZebraLogic generation; unit
> propagation; Reed–Solomon syndrome decoding; Shamir/erasure ambiguity;
> cognitive-diagnosis identifiability; fault-dictionary syndromes). The
> contribution claimed is the combination and its measurement protocol, with
> exact error vectors always reported alongside any syndrome decode, unique
> decoding guaranteed only within radius ⌊r/2⌋, and ambiguity counts verified
> per instance. PCAS-LC similarly recombines proof-carrying certificates,
> adversarial synthesis, preregistration/holdout confirmation, commitments,
> and anytime-valid sequential testing; it is a hygiene protocol, not a new
> statistical guarantee."

Forbidden / will be killed in review:
- "First/only syndrome-coded benchmark", "new error-diagnosis mechanism",
  "syndrome uniquely decodes model errors" (unqualified by radius),
  "puncturing gives exactly q-fold ambiguity" (unqualified by rank/checks),
  "distance = difficulty", "modality-general" (before per-modality proofs),
  "proof-carrying weakness" (certificate ≠ empirical claim),
  "locked confirmation proves the weakness" (without anti-grinding protocol).

---

## 6. Kill criteria: experiments that would kill or downgrade the claims

Thresholds below are *illustrative defaults to preregister before seeing
results* — the point is that each claim has a prespecified way to die.
Report all with exact denominators, matched seeds/tasks across models, and
provider/effort logged.

### K1 — Syndrome vs plain violated-constraint list vs exact diff (SCWG core)
Setup: collect wrong replies across families/sizes. Three scorers: (a) syndrome
bounded-distance decode, (b) list of violated constraints/rules, (c) exact
error vector `e` (oracle ceiling). Metrics: fraction of real errors with
weight `≤⌊r/2⌋`; exact error-pattern recovery; cause-label accuracy against
human/adjudicated cause labels; prediction of failure on next fresh task.
**Kill/downgrade if:** most real errors (e.g. >50%) lie beyond radius, OR
syndrome decode does not beat violated-constraint list on cause/next-task
prediction by a prespecified margin (e.g. ≥5 pp / AUC +0.03), OR miscorrection
(syndrome confidently decodes to a wrong sparse pattern) exceeds a prespecified
rate (e.g. >10% of wrong replies). Surviving claim then is only compact
fingerprinting — measure bits saved vs storing `e` and say so.

### K2 — Shortcut solver success (construct validity)
Setup: ablations on identical tasks: full prompt; checks-only (intended rules
removed); rules-only (checks removed); checks with coordinates permuted/
relabelled. Solvers: algorithmic linear solver (ceiling), and each tested
model. **Kill/downgrade if:** check-only algorithmic recovery is exact (it will
be, if rank suffices — then checks must be hidden or rank-limited by design),
OR model accuracy check-only is within e.g. 5 pp of full-prompt accuracy, OR
removing intended rules drops accuracy <5 pp. Any of these = the task measures
linear execution, not the claimed construct, in that configuration.

### K3 — Distance vs difficulty calibration
Setup: vary `r` (hence `d`) holding size/chain/coupling/prompt length as
constant as possible; measure accuracy/content error. **Kill the difficulty
claim if:** accuracy is flat or *improves* with larger `r` after controls, or
correlation of `d` with difficulty is weaker than chain length/coupling.
Difficulty labels must then come from empirical calibration only.

### K4 — Stereotypy metrics
Setup: (i) template/family classifier from prompt surface features (AUC);
(ii) small specialist model trained on generated tasks: sample complexity to
reach e.g. 90% and transfer gap to matched nonlinear/held-out-family tasks;
(iii) distributional: pairwise task distances, entropy of DOF/rule
configurations, nearest-neighbour duplication rate across seeds.
**Kill/downgrade diversity claim if:** family AUC ≥0.9 from surface features,
OR specialist reaches ceiling with modest samples and transfer gap is large
(e.g. ≥20 pp), OR duplication/near-duplication rate exceeds prespecified bound.
Seed count alone is not diversity evidence.

### K5 — Puncture/ambiguity probe validity
Setup: enumerate solution count per punctured instance (solver/rank) vs claimed
`q`; model behaviour scored under declared acceptance class (any-member /
enumerate / declare-underdetermined), plus false-impossibility rate on
unpunctured controls. **Kill if:** enumerated count ≠ `q` on >0 instances
without a stated condition explaining it, OR models' underdetermination
recognition does not beat the forced-guess `1/q` baseline interpretation, OR
false-impossibility on controls is comparable to "correct" ambiguity claims
(probe measures refusal style, not ambiguity detection).

### K6 — PCAS-LC confirmation replication
Setup: prespecify weakness hypothesis, discovery budget, confirmation
distribution/`n`/threshold, commitment contents (generator hash, seed
derivation, budget log) before discovery. Metrics: confirmation replication
rate (sign + prespecified minimum effect), discovery→confirmation effect
shrinkage, e-process calibration under simulated null with the *actual*
adaptive generation procedure, certificate-checker fuzzing (mutated/invalid
certificates must be rejected 100%), commitment audit (can an operator grind
seeds undetectably? red-team it). **Kill/downgrade if:** replication rate is
near chance or shrinkage eats the effect (e.g. confirmation effect <50% of
discovery with CI including 0), OR null calibration shows Type-I inflation
under adaptivity, OR any invalid certificate is accepted, OR grinding is
possible within the stated protocol. Surviving claim is then "discovery
heuristic", not confirmed weakness.

### K7 — Cross-model error-pattern similarity validity
Setup: similarity from (a) syndrome, (b) exact `e`, (c) semantic failure labels;
test which predicts held-out behaviour (same model on fresh families; model
identity classification; correlated failure on external tasks).
**Kill syndrome-similarity claim if:** (a) does not beat chance or loses to
(b) — expected, per §3.6 — in which case syndrome is demoted to index/hash
and all similarity analysis uses exact `e`.

---

## 7. Bottom line for the parent

SCWG and PCAS-LC are both recombinations of classical components; neither
supports a mechanism-novelty claim. SCWG's defensible novelty is the specific
combination/protocol for LLM measurement, and only if K1–K5/K7 survive —
with the engine-already-knows-the-ideal objection answered by an explicit
use-case for the syndrome (blind scoring / fingerprint / shown checks with
shortcut audit). PCAS-LC's defensible value is disciplined confirmation
hygiene, and only if K6 survives with anti-grinding commitments and valid
sequential statistics under adaptivity. Otherwise both names are marketing
over known machinery, and reviewers from coding theory, psychometrics, and
adaptive-data-analysis will each recognise their own field's prior art.
