# Premise binding: sculpting leaf -> theorem / code / test

Mohamed's requirement (2026-12-21): premises must be bound to code, with
Atlas linking all code to its proofs and tests.  A Lean proof guarantees
the inference, not that its premises match reality; this layer binds each
premise to the artifacts that are supposed to discharge it, and fails
loudly when a binding is missing or stale.

## Artifacts

- `proof-map/premise-registry.json` — 73 sculpting leaves, each with
  theorem links (Lean file + theorem name, bundles allowed), code link
  (Rust file + symbol), test link (file + test name), and a status that
  must be earned by the links present.
- `cargo run --locked -p gates-b --bin check_premise_registry -- --root .` — machine checker (Rust binary in `gates-b`,
  converted from the former `tools/check_premise_registry.py`).
  Verifies every named symbol exists, declaration hashes are fresh
  (drift fails), file-hash drift warns (`--strict-file-hash` fails),
  theorem spans contain no sorry/admit, status is consistent with
  links, unknown keys fail.  `unlinked` leaves FAIL by default;
  `--allow-unlinked` is audit-only declared debt.
- Atlas integration: `code-atlas.toml` sets `premise_registry` +
  `premise_root`; the Rust `code_atlas` binary adds `premise_*` counts
  to the Atlas summary.  Unconfigured = zero behaviour change.

Run the gate:

```sh
cargo run --locked -p gates-b --bin check_premise_registry -- --root . \
  proof-map/premise-registry.json          # fails on unlinked debt
cargo run --locked -p gates-b --bin check_premise_registry -- --root . --allow-unlinked \
  proof-map/premise-registry.json          # audit view
```

Registry paths are relative to `rust/` itself (theorems integrated
into `rust/lean/` on 2026-12-21), so `code-atlas.toml` sets
`premise_root = "."`.  Until 2026-12-22 it wrongly said `"../.."`,
which made Atlas report 143/143 premise links missing while the
registry gate reported 143/143 fresh; fixed and Atlas regenerated
2026-12-22, both now agree.  Binding integrity is not premise truth:
38/73 leaves remain unlinked declared debt (42 until the
2026-12-23 simulation port below); 4/73 have a complete
theorem+code+test chain (the Tier B `mirrored` leaves, 2026-12-24
section below), binding-discharged 28/73 vs sculpting 28/73
(27/73 until the 1.1.2 AttackBounds binding, last section below).

## Status meanings (discharged = proven + mirrored + tested only)

- `proven` theorem bundle bound, statement matched to leaf.
- `mirrored` theorem + exact code mirror + counted test bound (2026-12-24 Tier B).
- `partial` theorem bound but wording/premise gap declared; NOT discharged.
- `tested` code + test bound, no theorem claim.
- `empirical` test bound, quantitative claim measured externally; NOT discharged.
- `unlinked` no theorem/test binding (mechanism code may be recorded);
  gate fails.  This is counted debt, never silently dropped.

## Measured state 2026-12-21 (checker output, not prose)

73 leaves: proven 16, tested 3, partial 5, empirical 7, unlinked 42.
143 links (110 theorem + 23 code + 10 test), 143 fresh, 0 stale/missing.
Binding-discharged 19/73 vs sculpting-discharged 28/73: the 9 gap is
5 partial-wording proven leaves + 4 CODE-TEST simulation leaves
(4.1.3, 5.1.5, 7.1.4, 9.1.3) with no product code/test binding.

## Re-audit 2026-12-23 (fortify rounds; no movement, honestly)

All 42 unlinked leaves were re-audited against the product after the
fortification rounds (10 `lean/*Fortify*.lean` files, 333 theorems by
`grep -cE '^(theorem|lemma) '`, no sorry/admit hits outside prose;
758 `#[test]` attributes in crates). Result: **0 of the 42 earn a new
binding; bound stays 19/73, unlinked stays 42, links stay 143/143
fresh.** The fortify theorems govern code segments (scoring, parser,
gate, seed-grinding, RNG/hash, planning, inference/levels,
stereotypy, independent checker) — none states a sculpting leaf.
The unlinked leaves are real-model / real-training / coverage /
irreducible premises; an abstract sibling theorem (already bound to
its abstract leaf, e.g. 6.1.1 for tau, 2.1.2 for permutation) or a
mechanism test (e.g. `pcas_lc` lock tests for 9.2.2) does not
evidence them, and binding either would be metric gaming. Gap
theorems in `DefinitionsIntegrated.lean`
(`covered_not_creative_practical_social`,
`chollet_skill_not_efficiency`, `russell_measure_dependence`,
`legg_hutter_finite_not_universal`, `legg_hutter_tail_bound` — the
last assumes the tail bound as premise `h`) formalize why D1–D5 are
open; they must not be bound to D1–D5 as discharge. The 4 CODE-TEST
simulation leaves (4.1.3, 5.1.5, 7.1.4, 9.1.3) still have no
simulation code/test in `crates/` (keyword grep: victim/R_min/
bridge_strength/far_gain/10080/processor/reasoning_vs/grand-proof —
zero hits); porting those simulations into product tests is the
only near-term binding gain available (+4 tested, bound 23/73) and
belongs to the code-owning teams. Per-leaf missing pieces:
`~/workspace/mizan-complete-next-20261223/teamC-binding/REPORT.md`.
Gate exits 2026-12-23: `--allow-unlinked` 0, default 1 (42 FAIL =
the unlinked debt, by design), `--allow-unlinked --strict` 1
(7 empirical), `--allow-unlinked --strict-file-hash` 0.

## Simulation port 2026-12-23 (bound 19/73 -> 23/73)

The 4 CODE-TEST simulation leaves were ported into the product as
`crates/engine-audit/src/premise_sims.rs` (wired in that crate's
`lib.rs`) and bound `tested`: 4.1.3 floor/collapse (74 counted
headline assertions), 5.1.5 bridge (10,080), 7.1.4 processor +
reasoning-vs-memorization (65 + 1,203), 9.1.3 grand-proof composed
(109).  Counts/composition match the isolated Python originals
(re-run 2026-12-23, all exit 0); seeded sweep draws differ (Rust
xorshift), invariants and counts identical.  Registry now: proven 16,
tested 7, partial 5, empirical 7, unlinked 38; 153 links
(110 theorem + 28 code + 15 test), 153 fresh.  This is model-class
arithmetic only: the real-parameter siblings (4.2.x, 5.2.x, 7.2.x,
9.2.x) stay unlinked, sculpting stays 28/73, conditions stay 0/12.
Gate exits 2026-12-23: `--allow-unlinked` 0, default 1 (38 FAIL =
the unlinked debt, by design), `--allow-unlinked --strict-file-hash` 0.

## Re-audit of the remaining 38 unlinked, 2026-12-23 evening (no movement)

After the simulation port, all 38 unlinked leaves were re-audited
against the current product, including candidate builds. **0 earn a
new binding; bound stays 23/73, unlinked stays 38, links stay 153,
153 declaration-fresh.** Composition of the 38: 27 real-model
measurement (2.2.2–2.2.5, 4.2.1–4.2.3, 5.2.1–5.2.6, 6.2.1–6.2.3,
7.2.1–7.2.5, 8.2.1–8.2.3, 9.2.1–9.2.3), 3 training (4.3.1–4.3.3),
3 irreducible (8.1.1–8.1.3), 5 coverage (D1–D5). Keyword evidence in
`crates/**/*.rs` is still zero for specialist / eps2 / epsH /
bridge_strength / overlap_chain / loading_matrix / legg_hutter /
GRPO; the single Zipf hit is inside the 7.1.4 simulation, not 7.2.4
parameter estimation. Candidate builds were refuted, not bound:

- **D5 naive tail bound is false.** A geometric bound `2^-L` does not
  hold for Legg–Hutter weights: up to `2^(L+1)` environments can sit
  at complexity exactly `L+1` (Kraft-tight), each of weight
  `2^-(L+1)`, so tail mass can be ~1 at any `L`. Coding/testing the
  geometric identity would bind a false statement; the real tail
  remains unmeasured.
- **2.2.4 eps2:** no eps2 quantity or budget exists in the product,
  and its own audit test pins named-baseline `shortcut_gain = 0.6`
  on a tiling task — 60pp, not within any pp-scale budget. Defining
  eps2 as the gated strict-solve rate (0 by construction) would be
  tautological, not a measurement.
- **8.2.3 sensitivity / 4.3.2 lexicographic plateau / 4.2.2 overlap
  graph:** each buildable artifact (margin arithmetic, reward-landscape
  simulation, declared-graph connectivity) evidences a mechanism, not
  the leaf as worded (stability over the *plausible* `u` range with
  `epsH` unknown; plateau avoidance *in practice* in training;
  overlaps *actually* present in loadings). Binding any as `tested`
  would repeat the mechanism≠measurement gaming refused above.

Next real gains remain: Tier B partial→proven wording decision
(23→28/73, coordinator + Lean ownership), then real-model/training
measurement and new coverage families. Binding edits cannot
substitute for those.

## Honest limit

Binding integrity is not truth and not extraction.  The checker proves
the named theorem/code/test exist and have not changed since binding;
it does not prove the theorem statement means the leaf (that was read
and matched by the mapping teams, re-read on hash drift), does not run
Lean or the tests, and does not prove Rust equals the Lean model.
Correspondence remains mirror + tests, exactly as proof-map cards state.

## Identifiability integration 2026-12-23 (no leaf moves)

`lean/Identifiability.lean` (47 theorems) + mirror code/tests
`crates/engine-audit/src/identifiability.rs` + `docs/IDENTIFIABILITY.md`
integrate the modern-math team-2 sufficient conditions: kernel
criterion both directions; an `e_L` contrast (anchor/triangular
design, or `det != 0` for 3 tasks) separates capability `L` from
memorization `m` and shortcut `a`; a memorization/shortcut column
proportional to the capability column makes `L` unidentifiable at
any task count; Le Cam/hybrid and Fano counting bounds; contrast
noise amplification. **No leaf moves: bound stays 23/73, unlinked
stays 38, sculpting stays 28/73, conditions stay 0/12.** No leaf
states these abstract conditions, and the relevant leaves
(2.2.3, 2.2.4, 4.2.1, 4.2.2, 4.2.3, 8.2.3) are about real loadings /
real models, which remain unmeasured; binding the abstract
theorems, mirror code, or tests to them, even as `partial`, would
be mechanism-is-not-measurement gaming. Those six leaves carry a
note-only append recording this; statuses and links are unchanged.
Discharge requires measuring a real branch loading matrix on at
least two real model families (contrast weights + per-task
separation), per `docs/IDENTIFIABILITY.md`.

## Tier B closure 2026-12-24 (bound 23/73 -> 27/73, partial 5 -> 1)

Four of the five `partial` (Tier B) leaves are now `mirrored`
(theorem + exact-rational code mirror + counted test in
`crates/engine-audit/src/tier_b_mirrors.rs`): 2.1.1 steps lower
bound (1,570 assertions; leaf already names the no-shortcut premise
`hrequires`), 3.1.1 difficulty ladder (2,716; all numeric clauses
exact), 5.1.2 integration threshold (4,932; missing iff-reverse and
zero-bridge exact form proved as `BridgeTheory.integration_threshold_iff`
+ `zero_bridge_exact`), 5.1.3 propagation bound (2,820; general
tightness proved as `TransferChain.transfer_bound_tight_general`
plus sharp path form `transfer_along_path_geom` -- the `e*n` path
form is a weaker corollary, not tight for `a < 1`, `e > 0`).
Registry: proven 16, mirrored 4, tested 7, partial 1, empirical 7,
unlinked 38; links 166, all declaration-fresh. Sculpting stays
28/73, conditions stay 0/12; this is model-class arithmetic only,
real-parameter siblings stay unlinked.

Leaf 1.1.2 stays `partial`, deliberately: its counting premise
`rate*N <= G` is assumed in Lean, not derived from a formalized
finite table/guess solver, and the leaf states no bound value.
Promoting it to reach 28/73 would be a wording decision, not
evidence. That formalization (or a restated leaf with explicit
bound) plus a mirror is the remaining Tier B step.

## Leaf 1.1.2 AttackBounds binding 2026-12-24 (bound 27/73 -> 28/73)

The Tier B round left 1.1.2 `partial` because the bound GrandProof
theorems assume the counting premise `rate*N <= G` and no formalized
finite table/guess solver was bound. Re-audit found that formalization
already in the product, unbound to this leaf: `lean/AttackBounds.lean`
(2026-12-19, 42 theorems). Six of its theorems are now bound to 1.1.2
and the leaf is `proven`: `guessing_covers_le_budget` derives the
counting premise in finite form (distinct tasks covered by a guess
list `<=` its length `B`, i.e. `rate*N <= G` with `rate = covered/N`);
`guessing_success_fraction` states the explicit bound
`covered * 2^n <= B * family.length` (success fraction `<= B/2^n`)
under `2^n <= family.length`; `guessing_bound_tight` shows `B` exact;
`table_storage_bound` + `table_index_bits_bound` bound memorization
(a covering table at unit cost needs `budget >= 2^n * unit`; at most
`2^b` entries force `n <= b`); `attack_bounds_master` assembles
guessing + adaptive + table. The three GrandProof rate-form theorems
stay in the bundle. Declared abstract-model premises: duplicate-free
family of distinct-answer tasks, family size `>= 2^n` (explosion is a
premise here, proven elsewhere). AttackBounds §6 refutations bound
the scope: a full-answer oracle, a seed/schema knower, shared answers
and repeated occurrences collapse the bound and sit outside this
leaf's no-cheating model; real issuance is 1.2.x. No code mirror or
counted test of AttackBounds counting exists in the crates, so the
leaf is `proven` (theorem bundle, like the other proven leaves), not
`mirrored`, and no theorem+code+test chain is claimed for it.
Registry: proven 17, mirrored 4, tested 7, partial 0, empirical 7,
unlinked 38; links 172, all declaration-fresh. Sculpting stays
28/73, conditions stay 0/12, executed Rust = Lean stays 0/93.
Remaining 45 not discharged (7 empirical: 5 killed as measured,
2 supported only by external measurement; 38 unlinked real-model /
training / coverage / irreducible) earn no further binding from
existing product artifacts; binding any would be mechanism-is-not-
measurement gaming.

## Re-audit of the 38 unlinked, 2026-12-24 next3 (no movement, +0)

All 38 unlinked leaves were re-audited against the current product
(94 Rust files + 97 Lean files keyword-searched per leaf concept;
nearest candidates read in full), including artifacts added since
the 1.1.2 binding: `crates/engine-audit/src/dif_twin.rs` (7 tests) +
`lean/DifTwinCalibration.lean` (16 theorems),
`lean/IdentifiabilityDirect.lean` (14 theorems) and
`lean/HelpersDirect.lean` (54 theorems). **0 of 38 earn a binding;
bound stays 28/73, unlinked stays 38, links stay 172/172
declaration-fresh, sculpting stays 28/73, conditions stay 0/12.**
Binding rule applied: an unlinked leaf moves only with a real
theorem + code + test chain matching the leaf as worded
(`mirrored` standard); abstract siblings, simulations, mechanism
tests and gap theorems do not count. Nearest candidates, refuted:

- DIF twin calibration states its own scope ("No claim about any
  real model is proved here"; fresh-task DIF is a false-flag
  baseline, "never contamination", calibration "without proving
  invariance"). It evidences no unlinked leaf: not 8.2.1
  (preregistered thresholds are not external held-out prediction),
  not 2.2.3/2.2.5/9.2.3 (no real-model collapse, provider, or
  stability measurement in product).
- IdentifiabilityDirect mirrors the identifiability decision
  procedures and states "Nothing here measures a real model's
  loadings; no sculpting leaf moves" — 4.2.1–4.2.3, 2.2.3, 2.2.4,
  8.2.3 stay unlinked until a real loading matrix is measured on
  at least two real model families.
- HelpersDirect is direct-model correspondence for helper code;
  no leaf states it.
- 2.2.4: `eps2` occurs only as an assumed premise variable in
  GrandProof/DefinitionsIntegrated; the audit test pins
  `shortcut_gain = 0.6` on a tiling task, not a within-budget
  measurement. 4.3.1: GRPO hits are the Bernoulli variance bound
  already bound via 3.1.1, not training obeying floor premises
  (no training code in crates). 4.3.3:
  `min_reward_above_floor_collapse` proves collapse above the
  floor remains possible — the opposite direction. 9.2.2:
  `pcas_locked_confirmation` is an abstract theorem; no
  second-family replication has run. D4/D5: Chollet/Legg-Hutter
  theorems are definitions/gap formalizations assuming their
  bounds as premises.
- Composition of the 38 unchanged: 27 real-model measurement,
  3 training, 3 irreducible (8.1.1–8.1.3), 5 coverage (D1–D5).
  Next real gain needs new real-model/training measurement or
  new coverage families, not registry edits.

Gate state at this re-audit: premise `--allow-unlinked` exit 0
(28 discharged, 172/172 declaration-fresh; 4 file-hash warnings on
`crates/engine-cli/src/battery.rs` for 1.2.1/3.2.1, declarations
unchanged); default premise gate exit 1 on the 38 unlinked debt
by design. Proof-map gate exit 1 pre-existing at audit start (10 dedup-touched
segments stale in `proof-map/proof-map.json`: battery, bayes_select,
complexity, dual_witness, infer_kernel, infer_select,
syndrome_witness, engine-core lib, semantic, independent) — not
touched by this team, which owns premise-registry files only;
reclassification/regeneration belongs to the segment owners /
integrator.

## Re-audit of the 38 unlinked, 2026-12-24 next4 (no movement, +0)

All 38 unlinked leaves re-audited against the current product
(96 Rust files + 100 Lean files keyword-searched per leaf concept;
15 of 38 zero-hit; nearest candidates read), including artifacts
added since the next3 re-audit: `hybrid_deviation.rs` (1184 lines,
11 tests at final audit, diagnostic-only, still growing
concurrently), `lean/TierBMirrorsDirect.lean`
(71 theorems) and `lean/GlyphDirect.lean` (32 theorems), plus the
DIF twin (`dif_twin.rs` 390 lines/7 tests +
`DifTwinCalibration.lean` 16 theorems). **0 of 38 earn a binding;
bound stays 28/73, unlinked stays 38, links stay 172/172
declaration-fresh, sculpting stays 28/73, conditions stay 0/12.**
Rule unchanged: a leaf moves only with a real theorem + code +
test chain matching the leaf as worded (`mirrored` standard);
abstract siblings, simulations, mechanism code and gap theorems
do not count. Nearest new candidates, refuted:

- E-processes/e-BH: landed concurrently during this audit
  (`lean/EProcess.lean` 579 lines/39 theorems +
  `crates/engine-audit/src/eprocess.rs` 701 lines/9 tests), so a
  theorem + code + test chain now exists *for sequential error
  control itself* — but no unlinked leaf states that claim. Its
  own scope: "Nothing here proves a real model has any
  capability", hH/coverage untouched, headline gate closed while
  the per-stream factor premise is merely declared,
  diagnostic-only reporting. Not 9.2.1 (all conditions
  simultaneously), not 8.2.1, not 9.2.2.
- Hybrid deviation predictor: its own scope is "Diagnostic gate,
  headline closed", `diagnostic_only: true`, and it "must never
  select, score, or enter headline or locked-confirmation
  measurement" — so it cannot evidence 9.2.2 (locked confirmation),
  8.2.1 (score predicts external held-out performance) or 2.2.4
  (eps2 within budget; a deviation log-loss gain is not a shortcut
  advantage measurement). No Lean theorem mirrors it.
- DIF twin: calibration "without proving invariance", fresh-task
  DIF is a false-flag baseline "never contamination", Lean states
  "No claim about any real model is proved here". Not 2.2.3
  (permutation-collapse separation in real models), not 6.2.3
  (the DIF flag scale `t_n` is not the mastery gate tau), not
  8.2.1/9.2.2/9.2.3. The DIF146 external calibration result is not
  a product theorem+code+test chain for any leaf as worded.
- TierBMirrorsDirect/GlyphDirect are direct-model correspondence
  for already-bound abstract leaves (2.1.1/3.1.1/5.1.2/5.1.3) and
  glyph generation; the 2.1.1 registry note itself declares real
  solver step counts unmeasured (2.2.x unlinked). No unlinked
  leaf states them.
- Unchanged refutations: 2.2.4 `eps2` is an assumed premise
  variable, not a within-budget measurement; 4.3.1 GRPO hits are
  the Bernoulli variance bound bound via 3.1.1 and no training
  code exists in the crates (0 files); 4.3.3
  `min_reward_above_floor_collapse` is the opposite direction;
  9.2.2 `pcas_locked_confirmation` is abstract, no second-family
  replication run; D4/D5 assume their bounds as premises.
- Composition of the 38 unchanged: 27 real-model measurement,
  3 training, 3 irreducible (8.1.1-8.1.3), 5 coverage (D1-D5).
  Next real gain needs new real-model/training measurement or new
  coverage families, not registry edits.

Gate state at this re-audit: premise `--allow-unlinked` exit 0
(28 discharged, 172/172 declaration-fresh; 13 file-hash warnings
from concurrent next3/next4 edits, declarations unchanged);
default premise gate exit 1 on the 38 unlinked debt by design.
Registry JSON byte-unchanged this round.

## Re-audit of the 38 unlinked, 2026-12-24 next5 (no movement, +0)

Team3 next5 re-audited binding fresh. Registry JSON
byte-unchanged (sha256
`ace9afef5ab0ad31935a97fdd7e178f89239f6ab9f0d0d61f5f7b4d6d9c571bd`);
binding stays **28/73**, unlinked **38**, links **172/172**
declaration-fresh. New chains landed since next4 were read and
rejected for every unlinked leaf: cluster-robust reporting
(next5 team2, diagnostic-only, headline gate closed, cluster
premises declared not discharged — no leaf states sequential/
cluster validity, not 9.2.1/8.2.1/9.2.2), and this team's own
UnifiedWitnessDirect / AdversarialDirect / PremiseSimsMirror
(abstract mechanism mirrors; premise leaves 4.1.3/5.1.5/7.1.4/
9.1.3 stay `tested`, their real-parameter siblings stay
unlinked). Composition of the 38 unchanged: 27 real-model
measurement, 3 training, 3 irreducible, 5 coverage. Next real
gain still needs new real-model/training measurement or new
coverage families; no link was invented.
