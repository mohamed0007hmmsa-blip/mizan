# Lean proofs — index (Mizan)

The corpus is one **linked** Lean 4.36.0 structure (no Mathlib):
`Foundation.lean` holds the shared helpers once (strict-distinct
acceptance, rational sums, counting/pigeonhole), sixteen family
files import it and keep their public names as aliases, and
`Master.lean` imports 63 modules (`Foundation.lean` plus 62 of the 68 family files; `FairnessFix.lean` and the three `*Fortify.lean` files are standalone, `GeneralizedProof.lean` imports Master, and `DefinitionsIntegrated.lean` imports GeneralizedProof) and composes the strongest
results into one master theorem (`MizanMaster.mizan_master`:
engine correctness + certified uniqueness + verdict exactness +
infinite task space + strict distinctness + conditional
identification + the hH boundary + necessary gate, every premise
visible). Build and check everything, failing on any `sorryAx`:

```sh
./build.sh              # Foundation, all modules, Master, then
                        # GeneralizedProof + DefinitionsIntegrated
```

Most theorems carry a `#print axioms` line; the printed dependency
lists contain only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) or nothing. There is no `sorry`, `admit`, or
`native_decide` token in any file's code (the words occur only in
comments). Six files declare *empirical* axioms (23 total, listed
below); **no theorem depends on any of them** — they name, in the
open, facts that would have to come from measurement, and the
`…_has_content` theorems only mention them in their statements.

Scope, stated once for all files: these are theorems about explicit
mathematical models of the engine and of measurement. Where a file
mirrors Python/Rust code, the correspondence itself is tested, not
proven, and each file header says exactly where its boundary is.
Refutations are kept as theorems alongside the positive results —
a file that only proved the flattering direction would not be
evidence. In particular, **no file proves that engine performance
*is* general intelligence**: that identification premise (hH) is
named, bounded, and shown irreducible in `Identification.lean`.

**Totals (recounted 2026-12-22 with `./count.sh`, after integrating
the three isolated fortification files `IndependentFortify.lean`,
`PyRngFortify.lean`, `PySetHashFortify.lean` — 103 theorems, 29 of
them explicit refutations, axiom print for every one of the 103 —
which model the decision points of `independent.rs`, `pyrng.rs`,
`pyset.rs`; model ≠ executed Rust program, correspondence by
transcribed vectors/source constants + tests, not extraction):**
70 files (68 family files + `Foundation.lean` + `Master.lean`, which
imports 63 modules in total — Foundation plus 62 family files;
FairnessFix and the three fortify files are standalone, compiled by
build.sh in its loop, GeneralizedProof imports Master
and DefinitionsIntegrated imports GeneralizedProof, so build.sh
compiles those two after Master), 3,248 theorems, 65,189 lines,
2,708 `#print axioms` lines; `./count.sh` reports the tables match
every family file. Earlier dated totals are history in git/report
files. Some older files print axioms only for their main theorems,
so for those the no-`sorryAx` check rests on the printed subset plus
the absence of any `sorry` token in code. This integration is local
and not yet uploaded.

## A. Engine correctness — generation, uniqueness, scoring

| File | Theorems | Point it proves |
|---|---:|---|
| `Uniqueness.lean` | 29 | Exhaustive checker soundness/completeness: "exactly one solution" iff the checker says so; count rules alone are **not** unique (refuted); uniqueness by interaction of loose rules. Small grids only (2^n). |
| `Propagation.lean` | 64 | The scalable uniqueness core: a sound + contracting propagator reaching all-singleton domains forces exactly one solution; each concrete propagator (position, exclusion, symmetry, weak tiling, count, equal division, pyramid, adjacency-ban) is sound + contracting; incompleteness and unsound-variant refutations kept. |
| `EngineVerification.lean` | 76 | Verifier inside the engine: score 1 iff all rules satisfied, no false accept/reject, thinking never scored; A/B test independence; describe↔generate round-trip; generator never asks without an ideal; no prompt leak. 3 empirical axioms declared, unused. |
| `EvaluationSoundness.lean` | 19 | Verdict = 1 iff content-perfect and form-clean (iff reply = ideal under uniqueness); error rate/closeness monotone in mismatches; form errors never raise the grade; raw counts across different totals and form-vs-content tradeoffs refuted as canonical orders. |
| `ConfigurableScoring.lean` | 35 | User-adjustable relative scoring cannot move the fixed verdict: verdict invariant under any profile; ideal is the unique maximiser at 1 under any valid (non-negative-weight) profile; negative weights and zero-weight collapse refuted with witnesses. |
| `UnboundedEngine.lean` | 41 | All-sizes layer: witness-first generation, fixpoint-loop termination, and scoring quantified over every finite grid size — no size bound in any statement. |
| `RustCorrespondence.lean` | 172 | Executable Lean mirror of the Rust scoring/verify/propagation algorithms and (2026-12-19) the word/symbol answer parsers at token/cell level — in-vocabulary-only blocks, one issue per rejection, issue-free ⇒ shape-exact, format→parse round trips, content/form refutations; float (f64 vs exact Rat) and string-mechanics boundaries stated as theorems/sections; 2026-12-20 update mirrors `Violations::validate` rejection, form-map exactness, i64 saturation and degenerate-task verdict. Model ≠ binary: correspondence is by construction + Rust tests (`parser_correspondence.rs`). |
| `CodeCertificate.lean` | 49 | Executable certificate-checking bridge: recipe → grid deterministic reconstruction, checker accepts iff reconstruction equals the ideal AND prompt/spec encodes the recipe (injectivity an explicit premise, not built in); prompt uniqueness and semantic uniqueness under injectivity (+ coverage premise), composition (outer transforms, certificate pairs), mutation rejection (grid/prompt/recipe), concrete executable instance with proven-injective reconstruction/encoding; implementation bridge conditional on an explicit correspondence premise. Refuted: acceptance without injectivity proves prompt uniqueness or mutation rejection, acceptance alone proves semantic uniqueness, injectivity or one checker half alone proves acceptance, composition without outer injectivity keeps uniqueness, abstract checker (or agreement on any finite test list) proves a Rust binary matches it, distinct finite sample proves sampler distribution non-stereotypy. Imported by `Master.lean` (`mizan_master_code_certificate`). |
| `UniqueAdmission.lean` | 50 | Unique-ideal admission gate, no exceptions: admission = certificate verified AND ideal satisfies the rules (the `claimedUnique` flag is explicitly not consulted); under cert soundness + injective prompt→certificate encoding + coverage at the prompt, an admitted task has exactly one rule-passing (verdict-1) answer — the ideal — verdict 1 against the ideal iff rule-pass, two admitted certificates for one prompt coincide, a task with a second satisfying answer cannot be admitted, and every task in an admitted battery has exactly one passing answer; concrete identity gate with all premises proven. Refuted, each premise load-bearing: flag alone proves uniqueness, certificate without injectivity / without coverage / without cert soundness proves uniqueness, verify without the ideal satisfying gives exactly one (it can give zero), flag+check+satisfies admits a non-unique task, and non-unique admission breaks determinism (no ideal captures rule-pass; some satisfying answer scores verdict 0 against every ideal). Sections 6-7 (2026-12-21): mandatory shortcut gate — issued tasks are admitted, no cheap-solved task issued, three-way candidate accounting, shortfall never filled; extension gate for the four grid branches (glyph/relational/nested/mosaic) with fail-closed parse refusal. Refuted: ungated issuance leaks, gate = difficulty, partial = full, full gate valid on private constraints, not-gated language branches are gated, gate = held-out-safe, issued = representative under seed advancement, parse refusal = cheap evidence. Imported by `Master.lean` (`mizan_master_unique_admission`). |
| `GeneralWitnessKernel.lean` | 12 | General witness-first kernel for any modality (images, 3D, Blender, interactive, future adapters): certified task = witness satisfies + every satisfying answer in the witness equivalence class; exactly one acceptance class, two satisfying answers equivalent, no outside answer, certified components compose, composed checking cost linear and below quadratic envelope under stated hypothesis. Refuted: witness alone proves uniqueness, fingerprint/hash proves uniqueness, many-to-one renderer preserves uniqueness, similarity threshold is exact verdict, cheap generation alone proves sound judging. Imported by `Master.lean` (`mizan_master_general_kernel`). |
| `SyndromeWitness.lean` | 80 | Syndrome-Coded Witness Generation + PCAS-LC, standalone no imports: triangular pinning checks derived from the witness have exactly one solution at any size (forward substitution); syndrome of a wrong answer depends only on the error; Vandermonde kernel over Int unconditional (support ≤ r, r vanishing moments ⇒ zero), hence unique decoding of weight-≤t errors when 2t ≤ r (single/double corollaries), erasures+errors 2t+f ≤ r; puncturing one pin (pin system alone) parametrizes solutions bijectively by the free value — exactly q over a q-letter alphabet list, infinite over Int; generation space q^(triCount n + n), witness injective in the shown spec, syndrome values determined by the witness; PCAS-LC: disjoint confirmation seeds are fresh, binding commitment prevents post-lock swap, kill criteria exclusive/exhaustive and overriding, selection-bias counting bound (family < 2^m patterns cannot cover all m-bit outcomes), adaptive fits anything / locked can be defeated. Refuted: zero diagonal pins, uniqueness = difficulty (a = 0), zero syndrome (r = 1) ⇒ correct, r = 1 decodes single errors, weight above r/2 decodable ((3,2) binomial counterexample), hidden coefficients injective, explosion = difficulty, weight = difficulty, single success = general capability, hash binds / hash = validity, locking proves generalization. Limits in file header: arithmetic over Int, not F_q (transfer needs n < q, not formalized); general Singleton necessity r ≥ 2t not claimed, only counting form + concrete sharpness; puncture count excludes retained syndrome checks. |
| `DualCycleWitness.lean` | 51 | Dual-Certificate Cycle-Regret Witness + unified deviation algebra, standalone no imports, competing with syndrome: cost = potentials + regret identity, unique optimum iff witness, wrong permutation moves ≥2 points so floor δ forces regret ≥2δ, regret additive over relative-permutation cycle blocks, tight characterization (one tight cell keeps uniqueness, whole tight cycle creates alternative optimum), perturbation stability 2nε<μ, encoding injectivity, scaling, multilayer/coupled regret, profile total zero iff all tests ideal, relative-score monotonicity, pattern-distance zero/symmetry, zero deviation forces escalation. Refuted: potential-shift parameter count = task count, regret magnitude = difficulty, pair-swap local optimum = global, equal regret = equal pattern, larger regret = more moved, margin = difficulty, negative coupling keeps certificate, shared-answer layers add mechanism, certificate = difficulty, deviation algebra = validity (hH remains), relative score interprets itself. Classical assignment duality/cycle decomposition; novelty at most protocol composition. |
| `UnifiedDeviationWitness.lean` | 18 | Merged syndrome + dual cycle-regret over one witness permutation, imports both parents: permutation error zeroth syndrome moment vanishes for free, so r shifted checks decode weight-t errors when 2t <= r+1 (one check fewer; 3 shifted checks decode weight 2 where 3 general checks provably cannot); vanishing shifted syndrome with moved support <= r+1 forces the witness even under a tight-cycle puncture of the dual certificate (mutual puncture protection); nonzero syndrome forces regret >= 2*delta, zero regret forces zero syndrome; combined acceptance unique by either route; certificate package. Refuted: syndrome zero past radius, regret determines syndrome, syndrome determines regret (scaling), free moment for general errors, past-hybrid-radius decoding (binomial kernel pair). Classical duality + Vandermonde parity; novelty protocol composition. |
| `Leaderboard.lean` | 11 | Track separation is a partition: per-track strict counts sum to the overall count, no Simpson reversal from the reporting layer; overall number alone does not determine the per-track profile (refuted). |

| `FairnessArchitecture.lean` | 36 | Single-source fairness architecture (2026-12-21): verdict defined from the scorer constraint list alone; prompt completeness (stated = scorer members) + constraint invariance under the declared equivalence imply equivalent answers get equal verdicts, the stated-constraint profile determines the verdict (no hidden constraint can move it), and satisfying every stated constraint is exactly passing; each premise shown load-bearing by refutation (hidden/phantom constraint, non-invariant constraint, literal uniqueness under a nontrivial equivalence, unanchored exactly-one-class). Abstract spec model: concrete Rust string derivation, skeleton rendering and gate attacks are tested in `crates/engine-extensions/src/fairness.rs`, not extracted; branch rules semantically determining the ideal stays a named premise. Imported by `Master.lean`. |

| `FairnessFix.lean` | 11 | Fairness-gap fixes (2026-12-22): old acceptance admitted stripped form-block/certificate and ungated headline tasks (refuted); new acceptance rejects missing form block, missing/mismatching certificate, and ungated tasks without headline exclusion, and accepts complete gated or complete ungated-excluded tasks. Abstract model only; Rust link is regression attack tests, not extraction. Standalone, compiled by `build.sh`, not imported by `Master.lean`. |

| `IndependentFortify.lean` | 46 | Fortification of `crates/engine-uniqueness/src/independent.rs` (2026-12-22), standalone: headline gate iff exhaustive/propagation certificate (fuzz/metrics/small independent exhaustion/abstract Lean never qualify), method-string labelling exact, percent rounding half-up spec + bounds + monotonicity, neighbour geometry exact, brute-force domain count `base^cells` with capped count only a lower bound, documented `spec_satisfies` quirks pinned. 14 refutations (rounding is not truncation/banker's, bounds fail without `0 ≤ p ≤ 100`, radius-2 is horizontal only, capped count at cap is not exact). Model ≠ binary; full `spec_satisfies` not mirrored. |
| `PyRngFortify.lean` | 37 | Fortification of `crates/engine-core/src/pyrng.rs` (2026-12-22), standalone: seed word encoding decode/injectivity/bounds, `getrandbits` bound + exact word consumption + top-word high bits, `_randbelow` rejection bound/consumption, positive-step `randrange` count spec, tempering/twist constants, shuffle is a bijection, pool sample distinctness. 10 refutations (seed writing not injective, negative seed = positive, `_randbelow(1)` not free, truncation count drops last value). Full MT19937 state/`init_by_array` not re-proven; CPython equivalence tested. Model ≠ binary. |
| `PySetHashFortify.lean` | 20 | Fortification of `crates/engine-core/src/pyset.rs` (2026-12-22), standalone: `py_int_hash` never -1, bounded by 2^61-1, small ints hash to themselves, periodicity/sign symmetry away from corrections; tuple hash never -1; probe indices in-table under `mask = 2^k - 1`. 5 refutations (hash not injective, absolute sign symmetry false at 1, unmasked perturb leaves table). Full set table (insert/delete/resize) not mirrored; iteration order tested vs CPython. Model ≠ binary. |

## B. Task space — generation families, encodings, distinctness

| File | Theorems | Point it proves |
|---|---:|---|
| `Infinitude.lean` | 17 | Compositional task space is infinite (injective Nat family, ≥2^B tasks of width B); joint verification of parts; "distinct seeds always give distinct tasks" refuted in fixed-parameter corners. |
| `AxesCardinality.lean` | 20 | Orthogonal parameter axes multiply: tuple count = product of axis counts (≥2^k); one unbounded axis gives infinitude; all-bounded axes do **not** (refuted). |
| `SeedCoverage.lean` | 14 | Parameter-grid product + rotation coverage (every combination visited, period = grid size); finite-range seed maps collide (pigeonhole bound). |
| `SeedDistinctness.lean` | 8 | Strict-distinct acceptance yields pairwise-distinct batteries by construction at any size; a finite space cannot supply more distinct tasks than it holds — exhaustion must fail loudly, never collide. |
| `CustomQuestions.lean` | 18 | Any finite question set with known answers converts to symbol-drawing tasks preserving the correct-answer set (injective encoding premise); multi-part answers; non-injective encoding, public-count uniqueness, and answer-leak refuted. |
| `SemanticDrawing.lean` | 9 | Glyph composition injective ⇒ one correct answer text = one correct ideal; private constraints pin the ideal; public count + bounding box do not (refuted); wrong-perfect vs right-imperfect are disjoint. |
| `MixedLanguage.lean` | 45 | Separator interleaving uniquely decodable for any separator function; wordwise ar/en/de rendering injective exactly under two named premises (each refuted alone); dataset distinctness and its exact pigeonhole boundary; verdict uniqueness. |
| `NoiseChannel.lean` | 12 | Noisy-channel encoding round-trips for every noise-run function (positional decoding), incl. permutation style; extension contract preserves verdict + strict distinctness; naive strip-decoding refuted. |
| `LetterDistortion.lean` | 15 | One-letter distortion: insertion/substitution invertible given known position (hence injective); exact length bounds; without the position, decoding is not unique (refuted) — context is what the task measures. No `#print axioms` lines in this file. |
| `DescriptionDSL.lean` | 13 | Description language semantics/expressiveness; optimality is provable only *within* a declared language — absolute "shortest description" refuted. |
| `DescriptionEconomy.lean` | 10 | READ economy capped at 1 and monotone; counting lower bound on description length; canonical description is not claimed absolutely shortest (grouped-rows optimality refuted). |
| `SymbolLanguage.lean` | 19 | Symbol drawing is an expressive language: injective decodable encoding of any finite-alphabet test, correctness and score invariant under encoding/permutation, memorizer fails on fresh/permuted encodings; difficulty preservation and "models cannot learn it" refuted. |
| `ComplexityMechanisms.lean` | 28 | The seven complexity mechanisms (permutation variants, bundle breadth, nested transforms, composed coupling, priming, checksum, audit selection): each priced, each overstrong form refuted with a witness in the same file. |
| `DiverseGeneration.lean` | 61 | Diverse constructive generation beyond one anchor: a concrete generator defined in-file (`build`/`generate`) proven correct + unique + parameter-injective from its own recursion invariant with NO initial assumptions; anti-stereotypy as exact metric (`A^k` pairwise-distinct specs, `T` templates cover ≤ `T`, any fixed library eventually missed); mechanism union = sum bound, interwoven axes (symbol/letter/word/shape/colour) = product bound (≥32 for five binary axes), adding a mechanism grows, adding an axis at least doubles; witness + forced reconstruction ⇒ exactly one solution, interlocking laws preserve uniqueness iff the witness satisfies them, loose laws conjoin to unique, law choices multiply specs while each stays unique; shortcut stored-answer bound; refuted: diversity ≠ validity/uniqueness, one-mechanism schema memorisable, uniqueness + perfect score ≠ GI (hH), sum/product/shortcut bounds without disjointness/injectivity/distinct ideals, interlock without witness check destroys existence, zero-count mechanism and one-option axis add nothing. Imported by `Master.lean`. |
| `MosaicExplosion.lean` | 105 | Dynamic interlocking mosaic explosion: history-dependent options still give `≥ A^k` distinct uniquely-solved tasks (tight); astronomical concrete bounds from `10^3 < 2^10` (100×100 binary `> 10^3000`, 1000×1000 `> 10^300000`, interwoven axes/layers multiply the exponent, every `10^D` exceeded); flexible rules exact (per-cell counts multiply to `As.prod`, per-position floors to `branchProduct`); resource impossibility only under explicit accounting premises (budget `B < A^k` misses, storage `unit·stored ≤ budget` forces `unit·A^k ≤ budget`, injective encoding forces `A^k ≤ S^b`); thinking-cost separation with units named (schema cost `k`/task vs enumeration `≥ A^k` under one-candidate-per-unit, any solver emits exactly `k+1` cells). Refuted: one/zero/forced options, duplicate options, non-injective step/encoding, zero unit cost, budget exactly `A^k` covers (tight), unconditional exponential thinking cost, explosion/separation = hardness or GI (hH untouched). Imported by `Master.lean` (`mizan_master_mosaic_resource`). |
| `RelationalRules.lean` | 124 | Dynamic relational rules: direction/distance/allowed+forbidden sides, colour law interlocked with shape law, anchor+spanning certificate implies unique board, verdict iff all rules, plan/execution separation, memorisation counting bounds under explicit premises; refuted: size/one-constraint/colour-alone/shape-alone/anchor-alone/spanning-without-anchor uniqueness, schema-learning impossibility. |

## C. Measurement — what a score does and does not identify

| File | Theorems | Point it proves |
|---|---:|---|
| `GeneralTheorems.lean` | 42 | G1/G2 in exact form: unconditional "score measures GI" and "training transfers" **refuted**; conditional forms proven with the bound as the theorem. 4 empirical axioms declared, unused. |
| `BundleJoint.lean` | 29 | The 9-capability bundle jointly: joint score pins 9L within 9ε iff specs bounded; common-shortcut blind spot; bundle says nothing about capabilities outside it ("bundle = all of GI" refuted). 3 empirical axioms, unused. |
| `CappedScores.lean` | 52 | Capping scores to [0,1]: ranking survives above the same 9ε threshold, but the upper pin is destroyed — a perfect capped score is compatible with any L (refuted direction kept). 4 empirical axioms, unused. |
| `AuditConditional.lean` | 119 | The audit-enforced conditional: fresh tasks + shortcut-audit gain ≤ ε ⇒ joint score pins 9L within ε (tight); audit soundness/dominance; where the restated pin becomes tautology or measures the wrong quantity. 5 empirical axioms, unused. |
| `Bridge.lean` | 183 | Engine↔Lean gain bridge: per-capability spec *is* the engine rules-share gain, bundle factor is exactly 9, pin restated in engine [0,1] units; strengthening the audit widens the pin (direction proven correct); multi-baseline boundary iff. |
| `Fluctuation.lean` | 69 | Repeated exams: Chebyshev luck bound falls as trials accumulate — low fluctuation + high score rules out *luck*, not systematic narrow skill (stable-but-wrong witness kept). |
| `MemorizationCollapse.lean` | 20 | Instance/schema/combination memorizers collapse to 0 exactly under freshness / schema-disjointness / unstored-rule complexity; fresh instances alone do not refute schema memorization (kept). |
| `Identification.lean` | 34 | Strongest conditional identification: shortcut + memorization + noise channels bounded and residual u = 0 ⇒ score pins L within ε1+ε2+ε3, tight; **no finite in-engine evidence package eliminates hH** (boundary theorem). |
| `ConditionalIdentification.lean` | 26 | Unified five-condition conditional identification (2026-12-21): (1) certified uniqueness, (2) shortcut + memorization bounds, (3) diversity cancellation, (4) transfer similarity, (5) measured hH remainder \|u\|<=eps5 as explicit unproven premise jointly pin engine score to target within eps_s+eps_m+eps3+eps4+eps5, tight both sides; zero-eps exactness, hH exact core as eps5=0 special case, ranking consequence with tight threshold. Refuted (10): each condition necessary (other four exact, gap exactly 10), no proper subset suffices, unconditional identification, arbitrary gap without hH bound, hH remainder eliminated by conditions (1)-(4) plus equal scores. Decomposition-model conditional arithmetic: proves none of the five conditions empirically, hH stays unproven, does not prove general capabilities outright. Imported by `Master.lean` (`mizan_master_conditional_identification`). |
| `NecessaryGate.lean` | 23 | Necessary-gate cost: faking success without L gets provably costlier with breadth/freshness/permutation; single-family excellence and unbounded-memory fakes remain possible (necessary ≠ sufficient). |
| `Dominance.lean` | 37 | New engine vs old, abstractly: old task types embed injectively and strictly into the new; verdict/content/form refinement and closeness ordering; "measures GI better" stays conditional on hH. |
| `BayesSelect.lean` | 22 | Deviation-outcome Bayesian probe selection: zero prior stays zero (epsilon floor + positive Unknown necessary), positive stays positive under floor, uninformative candidate leaves posterior unchanged, selection optimal w.r.t. stated EIG objective, kill gate is a conjunction (enabled implies held-out and simulation clauses passed), purpose separation (headline/confirmation never allowed); refuted: no-Unknown concentration, greedy = batch-optimal, misspecified-likelihood argmax identifies truth, measured 2026-12-21 evidence enables the gate. Likelihood calibration empirical and refuted on held-out data; selector wired diagnostic-only and disabled by kill gate; v2 robust inference bounds (contamination mixture, forgetting shrink + erasure refutation, calibration mixture normalization) and optional experimental mode separation (headline/confirmation forbidden in every mode, opt-in required, marginalization preserves mass). |
| `InferKernel.lean` | 16 | Compositional intervention inference kernel: grammar pair count quadratic in atoms, MDL program-length price multiplicative/monotone, exact equivalence compression preserves pool maximum score with duplication-factor counting bound, indistinguishable hypotheses keep prior ratio forever; refuted: universal million-fold compression speedup, myopic selection sees XOR twins, single-only grammar represents composite weakness, pair-greedy is batch-optimal; outcome-sequence counting bound caps information per query. Atoms/calibration empirical, selector diagnostic-only behind kill gate. |
| `RowMerge.lean` | 7 | Exact identical-row merging for infer_kernel selection (2026-12-21): if the penalized score factors through a merge key (full row vector + cost + shortcut risk, not the row alone) and lowest-id representatives cover the pool, maximum score over representatives equals maximum over the pool and some representative is optimal including tie-break. Refuted: row-only key ignoring cost/risk penalties, near-identical rows merging. Abstract Nat model; Rust canonical key implying bit-identical float rows is tested (library tests + measurement example), not formalized; no speedup ratio proven; twin-pair merging additionally keeps two representatives per class in Rust. Imported by `Master.lean` (`mizan_master_row_merge`). |
| `AdaptiveDifficulty.lean` | 22 | Dynamic-difficulty staircase: bounds move inward only, uncertainty width strictly shrinks per outcome and at least halves at the midpoint probe, adjacent bracket iff ceiling located; refuted: one pass locates a ceiling, wider ladder alone narrows uncertainty, budget exhaustion = location, selection flips verdicts; weakness-diagnostic classification partition, ease-below-fail / harden-above-pass targeting, diagnostic verdict separation, one fail ≠ weakness. |
| `MeasurementAnalysis.lean` | 63 | Reporting-layer invariants: Wilson score set contains the estimate (percent + `z2 ≥ 0` hypotheses load-bearing, refuted outside; containment ≠ coverage); correctness-gated Pareto frontier is sound for the full set and a gated nondominated point exists whenever the gate is passable (nondominated ≠ max correctness / min cost, incomparability kept); difficulty bands partition scores (exhaustive, disjoint, exactly one, counts sum, rank monotone); paired invariance delta/spread/total zero iff verdicts agree (delta zero ≠ same answers); dose area monotone in doses and curve with `n*lo`/`n*hi` and endpoint bounds, strict improvement detected (equal area ≠ equal shape). Imported by `Master.lean`. |
| `FinalTraining.lean` | 41 | Training on these tasks: absolute "gain with no side effects" **refuted** (KL protects the total, not each capability); conditional boundary iff, harm bound, replay and stopping rules proven. 4 empirical axioms, unused. |
| `GeneralTrainingNecessity.lean` | 31 | Mohamed's general-training argument formalised: bounded narrow/noise channels + high score force general component at threshold (tight); score gain beyond narrow room forces general gain; breadth multiplies narrow cost; fresh battery defeats finite table; gate failure refutes GI only under named necessary-component definition + two-sided channel bounds. Refuted: unbounded narrow buys pass at zero general, high general can fail, pass ≠ GI, equal score ≠ equal general, gain without general gain. Plus Rust verdict-shape mirrors (all-rules conjunction, nested layers, attack separation, break threshold). |

| `GrandProof.lean` | 124 | Eight-condition conditional master theorem integrated 2026-12-21 from the isolated grand-proof corpus (35 theorems cited by `proof-map/premise-registry.json`): unique ideal + deterministic scorer makes reward maximal iff answer = ideal, each of the eight conditions necessary, unconditional identification refuted, hH (C8) an explicit unproven premise. Conditional mathematics about the stated abstract model; proves no real-model premise. Imported by `Master.lean`. |
| `DifficultyLadder.lean` | 30 | Graduated proven difficulty integrated 2026-12-21 (7 cited theorems): difficulty ladder unbounded under positive step, per-level reward maximal iff ideal, interleaving/single-branch specialization bounds. Abstract ladder model; real-model difficulty calibration is empirical. Imported by `Master.lean`. |
| `BridgeTheory.lean` | 44 | Bridge theory integrated 2026-12-21 (19 cited theorems): min-loaded chain/bridge/gate conditional bounds — covered floor plus bridge strength bounds far transfer in the stated model, neighbour collapse and gate-upstream refutations kept. Whether real capability networks obey the model is empirical; no real-model bridge is measured here. Imported by `Master.lean`. |
| `TransferChain.lean` | 38 | Transfer chain integrated 2026-12-21 (9 cited theorems): min/sum/product chain-task composition, average-gain and floor-gain conditional bounds, composed chain transfer. Abstract chain model; real transfer remains to be measured. Imported by `Master.lean`. |
| `TransformerProcessor.lean` | 34 | Virtual-processor model integrated 2026-12-21 (12 cited theorems, no namespace in source): single-coordinate/additive-only parts cannot compute XOR, interaction term can, weak parts/strong whole and host-bounded virtual processor conditionals. A model of composition, not a claim about any real transformer. Imported by `Master.lean`. |
| `ReasoningVsMemorization.lean` | 37 | Reasoning-vs-memorization coverage model integrated 2026-12-21 (6 cited theorems, no namespace in source): Zipf-style coverage gains positive, strictly decreasing and bounded, permutation/memorization refutations kept. Abstract coverage arithmetic; real-model memorization channels are empirical. Imported by `Master.lean`. |
| `ExplosionCascade.lean` | 22 | Capability-cascade model integrated 2026-12-21 as a GeneralizedProof dependency (0 directly cited theorems): above-threshold coupling cascades the covered component, one subcritical/conflicting edge blocks it, gradual regime has no jump (refuted necessity). Conditional model only; real thresholds empirical, hH unproven. Imported by `Master.lean`. |
| `GeneralizedProof.lean` | 11 | Generalized proof composition integrated 2026-12-21 as the DefinitionsIntegrated dependency (0 directly cited theorems): imports Master plus the integrated theory files and formalizes the sculpting obligation tree (discharged/total, irreducible leaves never discharge). Sits above Master — compiled after it, Master does not import it. Completeness is modulo named irreducible premises, never absolute; does not prove Mizan measures general intelligence outright. |
| `DefinitionsIntegrated.lean` | 33 | Eleven intelligence definitions integrated 2026-12-21 (22 cited theorems): floor + explicit per-component coverage-gap bound implies each of the 11 definitions at threshold (`definitions_master`), composed with the generalized proof (`integrated_master`); floor height alone refuted per definition (social/practical/creative/goal/rational gaps), implication graph characterized with separating witnesses. Gap components are empirical leaves, none discharged here; hH remains an explicit unproven premise. Compiled last, above GeneralizedProof. |

## D. Adversarial

| File | Theorems | Point it proves |
|---|---:|---|
| `RedCounterexamples.lean` | 502 | The red team: counterexamples and boundary attacks against the files above, proved about verbatim copies of their definitions (namespaces `Red1`, `Red7`, `Red8`) so an attack on the copy is an attack on the original definitions. Largest file (12,776 lines); its size is the record of attacks, not of new engine claims. |
| `NestedAttack.lean` | 14 | Nested request-in-request composition uniqueness, six attack criteria distinct and separated from headline, composition space growth; refuted: attack success proves absolute superiority/GI, depth alone proves validity. |
| `ErrorPatternAttack.lean` | 29 | Open-ended ceiling escalation + error-pattern attack: finite 100% does not locate a ceiling (countermodel), escalation axes unbounded, exponential climb distinct/unbounded, pattern counts partition observations, fresh targeted-probe seeds injective, systematic needs repetition, two-model discordance symmetric; refuted: finite perfection = ceiling, equal scores = equal patterns, one slip = systematic, pattern correlation = causation, targeted discovery as headline. Imported by `Master.lean` (`mizan_master_error_pattern_attack`). |
| `ManualTests.lean` | 26 | Manual user-authored tests with separate user criteria: credit bounded by item maximum, ideal earns exactly the maximum, possible-answer percent credit, rubric credit bounded by validated sum, missing answers zero, suite total bounded, threshold bands monotone with highest satisfied winning, item pass monotone, manual results disjoint from headline; refuted: user-asserted ideal proves uniqueness, equal manual totals imply equal error patterns, top band certifies headline. Imported by `Master.lean` (`mizan_master_manual_tests`). |
| `ThinkingTrace.lean` | 25 | Thinking-pattern tracking + generalized possibility space: effective-path slice bounds, first-error localization (split form), cascade monotonicity, token-efficiency monotonicity, temporal support anti-monotonicity, no-good-cut criterion iff uniqueness, cut removes exactly the witness, triangular witness chain pins all variables at any size, production-space multiplicative growth; refuted: first error is only error, equal tokens imply equal correctness, pattern implies causation, incomplete search proves uniqueness, no-ideal consistency proves uniqueness, semantic overlap is equality, unpinned propagation proves uniqueness. Imported by `Master.lean` (`mizan_master_thinking_trace`). |
| `AttackBounds.lean` | 42 | Attack-algorithm lower bounds against a proven-unique family of size at least `2^n` (explosion itself is a premise here, proven in `MosaicExplosion.lean`): `B` guesses cover at most `B` distinct tasks (tight), a yes/no decision tree of depth `k` has at most `2^k` leaves so solving forces `n ≤ k` (tight), a table with per-entry cost `unit > 0` forces `2^n * unit ≤ budget`, and index bits `b` force `n ≤ b`; master theorem assembles all three. Refuted: a full-answer oracle collapses the bound in one query, a seed/schema knower solves everything (explosion is not hardness), repeats break the occurrence form, pinned cells shrink the exponent, shared answers break distinctness. Standalone, no imports; compiled by `./build.sh` and imported by `Master.lean`. |

## Deduplication audit (2026-12-18)

Method: theorem statements were extracted from all 33 files
(comments stripped), whitespace-normalised, name excluded, and
grouped by exact statement text. Result: **76 duplicate-statement
groups, 173 theorems in them, 97 copies beyond the first per
group** — 31 of those extra copies are inside the same file as
another copy, 66 are across files. Statement-text equality is not
always theorem equality: copies of a model under another namespace
or file (e.g. `Red7.R6Task` vs `Red1.R6Task`) are different types,
so those statements are about different definitions by design.

What was done — only genuinely redundant proof bodies inside one
file were compressed, into one-line aliases that keep the name,
statement, and `#print axioms` line (names are referenced by later
proofs and by the round-by-round record, so deleting names would
break compilation and erase named claims):

- `Bridge.lean`: `bg8_list_sum_nonneg` → alias of `bg7_list_sum_nonneg` (1).
- `RedCounterexamples.lean`: `red4_map_congr`, `red5_specSum_nonneg`,
  seven `r7fl_*`/`r7List_map_congr` generic helpers → aliases of the
  earlier `Red1` proofs, and six `r8fl_*` helpers → aliases of
  `Red1`/`Red7` proofs (16).

That is 17 proof bodies compressed, **43 lines removed**
(41,164 → 41,121), theorem count unchanged at 1,775, no statement
changed. Six further within-file duplicates were already one-line
aliases (`ev_round_trip_describe_generate`, `fl_cheb_bound`,
`memorizer_success_bound`, `bg7_witness_fails_hH`,
`red7_needs_hH_luck_clause_vacuous`,
`r8_fam3_transport_arbitrary_family`) and were left as the named
claims they are.

What was deliberately **not** removed, and why:

- **Distinct witnesses, same statement (3 within-file):**
  `ac7_ideal_channel_free_L`, `red6_ideal_channel_free_L`,
  `red7_strict_checker_passes_ideal_channel`. The existential
  statement does not encode the channel; the ideal-channel witness
  is a different construction from the two-kind one. Aliasing would
  keep the statement true while making the name's claim false.
- **Copied-definition copies (5 within-file, most of Red's bulk):**
  e.g. `Red7.r6FamScore_decomp`, `Red8.r8_r37c_replay` — same text,
  different copied types. They are the red team's verbatim-core
  method; they cannot alias the originals (type mismatch) and
  removing them removes the attack.
- **Cross-file duplicates (66 extra copies):** generic helpers
  (`nodup_subset_length_le`, map congruence, Rat square/division
  lemmas), overlapping family lemmas (`ComplexityMechanisms` /
  `NecessaryGate` / `SymbolLanguage`, `CustomQuestions` /
  `SemanticDrawing`, the seed files), and Red's verbatim copies of
  blue theorems. Removing them requires imports — a shared prelude
  plus a Lake project — which would end the property every file
  currently has: checkable alone with `lean <file>`, no build
  system, no Mathlib. That trade was **not** taken for this upload;
  it is the obvious future refactor if standalone files ever stop
  mattering more than size.

## Empirical axioms (declared, used by no theorem)

`AuditConditional` 5 (`ac_emp1`–`ac_emp5`), `BundleJoint` 3
(`bj_emp1`–`bj_emp3`), `CappedScores` 4 (`cs_emp1`–`cs_emp4`),
`EngineVerification` 3 (`ev_unc1`–`ev_unc3`), `FinalTraining` 4
(`ft_u1`–`ft_u4`), `GeneralTheorems` 4 (`gt_u1`–`gt_u4`).
Verified from the `#print axioms` output of the full compile:
no dependency list contains any of them.

## Verification record

2026-12-18 integration run (after adding
`MosaicExplosion.lean` and composing it into `Master.lean`):
`./build.sh` with Lean 4.36.0 compiled all 42 files, exit 0,
zero `sorryAx` in output, 2 warnings (both exponent-threshold
notices in `MosaicExplosion.lean`; the operations are not
evaluated and the proofs are kernel-checked). Theorem count
2,208 (comment-stripped `theorem` declarations; the table
above sums to 2,196 family theorems + 8 in `Foundation.lean`
+ 4 in `Master.lean`), 48,091 lines, 2,006 `#print axioms`
lines.

2026-12-19 recount (`./count.sh`: files, `^theorem`
declarations, lines, `#print axioms` lines, and a per-file
check that every family file appears in the tables above with
its exact count): 43 files, 2,307 theorems, 49,863 lines,
2,064 `#print axioms` lines. The increase over the
2026-12-18 audit is `AttackBounds.lean` (+42 theorems,
+723 lines), one theorem each in `MosaicExplosion.lean`
(108 → 109) and `RelationalRules.lean` (124 → 125), and the
answer-parsing section in `RustCorrespondence.lean`
(108 → 163 theorems, +1,049 lines, +18 `#print axioms`
lines) added after that audit. CI run 25 compiled the
pre-parser corpus green (Rust, Lean, equivalence); the
parser addition was compiled locally with `./build.sh`
(exit 0, zero `sorryAx`) and is not yet uploaded.

2026-12-19 certificate-bridge addition: `CodeCertificate.lean`
(+49 theorems, 902 lines, axioms printed for every theorem,
only standard axioms) composed into `Master.lean`
(+1 theorem, `mizan_master_code_certificate`).  Full
`./build.sh` with Lean 4.36.0 compiled all 44 files locally,
exit 0, zero `sorryAx`, 2 warnings (the pre-existing
`MosaicExplosion.lean` exponent-threshold notices); a later
whitespace-only rewrap of five signature lines in
`CodeCertificate.lean` was recompiled together with
`Master.lean` (exit 0, zero `sorryAx`).  `./count.sh`:
44 files, 2,357 theorems, 50,808 lines, 2,114
`#print axioms` lines, tables match every family file.
Not yet uploaded; no CI run covers this corpus yet.

2026-12-19 unique-admission addition: `UniqueAdmission.lean`
(+34 theorems, 684 lines, axioms printed for every theorem,
only standard axioms or none) composed into `Master.lean`
(+1 theorem, `mizan_master_unique_admission`).  The new file
compiled standalone with Lean 4.36.0 (exit 0, zero `sorryAx`,
no warnings) and `Master.lean` recompiled against the module
oleans (exit 0, zero `sorryAx`); the full `./build.sh` was not
rerun for this addition.  `./count.sh`: 45 files, 2,392
theorems, 51,542 lines, 2,149 `#print axioms` lines, tables
match every family file.  Not yet uploaded; no CI run covers
this corpus yet.

2026-12-18, Lean 4.36.0
(`leanprover--lean4---v4.36.0`): every `.lean` file in this
directory compiled individually, before and after the
deduplication above — 33/33 exit 0, 0 errors, 0 `sorryAx` in
output, both times. Slowest files: `Bridge.lean`,
`RedCounterexamples.lean`, `AuditConditional.lean` (each under
about a minute); the rest are a few seconds each. Five files emit
58 pre-existing deprecation/unused-variable warnings
(`AuditConditional`, `Fluctuation`, `Identification`,
`MemorizationCollapse`, `RedCounterexamples`); they do not affect
the proofs.

