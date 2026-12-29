/-
  BranchValidity — abstract Lean model of the branch-validity
  leg in `crates/engine-audit/src/branch_validity.rs`, wired
  into `crates/engine-audit/src/headline.rs` (Track C +
  diverse2 lock, 2026-12-28).

  Model: a headline permit requires anti-cheat / memorization
  PASS *and* branch validity for the same branch. Diverse2
  validity is: declared component, named confounds, status
  `measured`, and ALL of
  (1) per-confound evidence: every named confound has exactly
      one own ablation evidence record (n >= 200 each, seed
      range length = n, attacker id bound; the same attacker
      id under two confounds refuses REGARDLESS of seed ranges,
      repair1 H1), no pooling and no shared evidence, at most
      32 confounds/evidence records (repair1 H3 work bound;
      the Rust CI decision is the exact CDF-at-bar test, this
      model carries ciUpperBp abstractly per A5), and every
      declaration name / derivation identifier at most 128
      long (repair2 2.2; Rust caps BYTES, this model caps
      characters -- the Rust cap is stricter for multibyte
      names, so a Rust-passing name satisfies this model);
  (2) chance source binding: chance recomputes (floor) from a
      closed source kind — answer-space derivation parameters
      or a measured random baseline (own n/successes/seed
      range, disjoint from EVERY evidence seed range in the
      record, repair1 H2, and baseline ranges disjoint from
      EACH OTHER, repair2 2.1 -- overlapping or identically
      shared baselines refuse, touching passes; overlap across
      records/runs is unchecked by construction, a declared
      process/provenance residual); bare chance refuses; cap
      4800bp after sourcing;
  (3) CI bar: one-sided 95% Clopper-Pearson upper <=
      max(8%, chance + 2pp), no epsilon — a point estimate
      exactly at the bar (16/200, chance 0) REFUSES (this flips
      the pre-diverse2 t4, which asserted it passes);
  (4) semantic-review attestation: reviewer id != declarant id,
      bound to the fingerprint of exactly (bar version, branch,
      component, declarant, confounds, every evidence incl.
      attacker/seeds/chance/source, status, reviewer). Missing,
      stale or mismatched fingerprint refuses.

  Explicit external assumptions (A1-A8), recorded as the
  `ExternalAssumptions` structure; no theorem discharges them:
  A1: a declared component name is a declaration, not evidence.
  A2: the ablation attacker represents the *named* confound
      only; other real confounds are a declared residual. The
      leg proves "named confounds ablated", never "all real
      confounds ablated".
  A3: pointer-identity source binding (Rust side) stops
      in-process fabrication; registry edits are reviewed.
  A4: sufficiency of the 8% / n>=200 bar needs two real model
      families, not proven here.
  A5: `ciUpperBp` in this model IS the true one-sided 95%
      Clopper-Pearson upper (basis points) of the evidence.
      This file does not prove the float CI computation in
      `anticheat_gate::clopper_pearson_upper_pct`; the Rust
      reference-value test (0/200 upper95 ~1.49%) guards it.
      95% is per confound, not joint; independence of tasks is
      assumed, not proven.
  A6: declarant/reviewer ids are self-declared; identity is
      not authenticated. The fingerprint binding proves the
      attestation matches this exact record, not who reviewed.
  A7: chance-source parameters are arithmetic, not evidence:
      a fabricated baseline recomputes perfectly, and a
      derivation's answer-space model may not match reality.
      Diverse3 binds self-attested provenance (below) into
      the leg; that does not make the parameters real.
  A8 (narrowed, diverse3): attacker distinctness is
      normalized string distinctness PLUS attacker code
      fingerprint / run-digest distinctness across confounds.
      An alias with an honest fingerprint now refuses; an
      alias with two invented distinct fingerprints still
      satisfies every predicate (dishonest-fingerprint
      residual, refutation r18). The derivation identifier
      must equal the canonical `answer-space:{options}x{choices}`
      recomputed from parameters. Baseline/evidence seed
      overlap across records or prior runs is a process bar
      (pre-registration disjointness), unchecked in-code: the
      leg sees one record.
  A9 (diverse3): SELF-ATTESTED provenance, no external
      anchor. Provenance proves internal consistency,
      alias-resistance under honest fingerprints, and exact
      rerunnability from seeds+code fingerprint; it does NOT
      prove the run happened, who the runner/reviewer is, or
      that pre-registration preceded the run (hashes can be
      fabricated/backdated). External anchor is a pending
      Mohamed decision; shipped registry stays Unmeasured.
  Diverse3 repair1 (red A11-A15): `ValidityPasses` also
  requires baseline attacker code fingerprint different from
  every ablation's (A12), baseline generator id/params and
  scorer id equal to its own ablation's (A13), and identical
  outcomesHash across any two runs (ablation-ablation A11,
  baseline-ablation A14, baseline-baseline A15) only when
  (seed range, n, successes) are identical. Refutation r19.
  Diverse3 repair2 (red re-attack roots 1-5): codeFingerprint
  and preRegistrationHash identical across EVERY run
  (ablations and baselines, root 2); the identical-
  outcomesHash guard additionally requires generator id,
  generator params, and scorer id equal (root 3); two
  baselines sharing an attacker code fingerprint refuse
  (root 4); measured-baseline chance is a conservative
  lower bound of the baseline rate, never the point estimate
  (root 5 -- Rust computes the exact one-sided 95%
  Clopper-Pearson lower bound floored to bp, 80/200 -> 3419bp
  and 96/200 -> 4199bp pinned in Rust tests; this model
  computes a stricter Hoeffding lower bound in Nat arithmetic
  -- declared divergence: the model's chance is no higher
  than Rust's, exact CP values are Rust-tested, not proven
  here). Root 1 explicit scope cut: alias-resistance and
  baseline comparability are exact string/hash equality
  only; neither model nor Rust leg proves semantic
  independence of two attackers or that a baseline attacker
  is random -- a wrapper-mutated ablation attacker or a
  distinct strong solver declared as baseline satisfies
  every predicate if its fingerprint differs (A8/A9
  self-attested residual). Refutation r20.
  Diverse3 verdict table is modelled by `verdictFor` below:
  verdict depends only on (status, defects-empty) -- Measured
  with any defect is Fail, Unmeasured/DeclaredOnly with any
  defect is Unknown, zero defects passes. The repair2
  evidence-empty work-bound rule is deleted.

  Diverse4 (2026-12-29, yellow lock; new root after the
  diverse3 chance-computation root was killed by red
  C23/C23c underflow): Rust measured-baseline chance is now
  log-space log-sum-exp + binomial symmetry reflection, total
  over successes = 0, 1, n-1, n at n = 1000000 and every
  probed bp including p = 0 and p = 1 (regime table in Rust;
  `chanceRegime` below models the classification and its
  totality/corners are proven, t6). The symmetry identity
  Rust uses, P(X <= s-1 | p) = 1 - P(Y <= n-s | 1-p) for
  s > n/2, is stated below as the model's definition of the
  reflected CDF (`reflectedCdfBp`); float / log-sum-exp
  behaviour is explicitly UNMODELLED here -- exact bp values
  (E01-E27) are Rust-tested against independent scipy
  values, never proven in this file, and this model's
  baseline chance remains the stricter Hoeffding lower bound
  (declared divergence above: 80/200 = 3133bp here vs
  3419bp Rust, 96/200 = 3933bp vs 4199bp). Explicit bar
  change (tightens only): a measured baseline whose point
  rate exceeds 4800bp refuses (`pointRateCapOk`, exact Nat
  cross-multiplication successes*10000 <= 4800*n, boundary
  exactly 4800bp allowed), modelled in `evidenceOk` below
  and refuted/pinned in r21/r22: the old near-perfect
  large-n corner (999999/1000000 and 1000000/1000000,
  declared 0bp) refuses, C5/C6 shapes flip to REFUSE, and
  fabricated-but-consistent provenance still passes the
  abstract leg (r23, honest scope). Short bar-version tag in
  `fingerprintOf` updated to diverse4; the full Rust
  VALIDITY_BAR_VERSION string is not carried here (declared
  divergence, as before).

  Diverse5 (2026-12-29, yellow lock): bounded fast-path
  point-rate summary, reflected-branch CI wording, corrected
  work formula. This model states the fast-path contract
  abstractly (`baselineOffender` / `offenderCount` /
  `summaryNamed`, t7, r24-r26): a well-formed measured
  baseline (n in [200, 1000000], successes <= n) with
  successes*10000 > 4800*n is an offender (exactly 4800bp
  is not); on a fast path (over 32 confounds/evidence, or
  an overlong confound name in this model's length terms)
  the record is refused whether the offender count is at
  least 1 (summary named, abstractly) or 0 (bound refuses);
  the summary cap does not mint a pass. The §3 unit
  arithmetic is stated (`cdfLogcUnitsPerEvidence` =
  2 + 17 + 17 = 36, whole-record bound at 32 confounds).
  Declared unmodelled: the Rust reason-string wording
  itself (summary text, direct-partial / reflected-full CI
  labels, guard-band text), float CDF values, overlong
  fields other than confound names, byte-vs-character
  length caps, and actual Rust work/time -- the arithmetic
  here proves the stated counts, never Rust=Lean or
  string/float correctness. Fabricated-but-consistent
  provenance still passes the abstract normal leg (r26,
  honest scope). Short bar-version tag in `fingerprintOf`
  updated to diverse5; full Rust string not carried
  (declared divergence, as before).

  Honest scope: shipped Rust registry is `Unmeasured` 11/11;
  headline 0/11 PASS, 11/11 FAIL, refused; sculpting 28/73;
  conditions 0/12 — unchanged. Model != executed Rust
  (correspondence by mirrored definitions + Rust tests).
  Registration debt (declared): not yet in lean/INDEX.md or
  proof-map/; no proof-map-green claim.

  Standalone Lean 4.36.0, no Mathlib, no sorry, no
  native_decide, no empirical axioms.
-/

namespace BranchValidity

/-- Evidence status of a branch-validity record. -/
inductive Status where
  | unmeasured
  | declaredOnly
  | measured
deriving DecidableEq, Repr

/-- Self-attested run provenance (diverse3; subject =
    outcomesHash, materials = code/seeds/pre-registration,
    builder = runnerId). Hex fields are modelled by length
    64; Rust also checks lowercase-hex charset (declared
    divergence: Rust stricter). -/
structure Provenance where
  runnerId : String
  attackerCodeFingerprint : String
  generatorId : String
  generatorParams : String
  scorerId : String
  preRegistrationHash : String
  outcomesHash : String
  codeFingerprint : String
  runDigest : String
deriving DecidableEq, Repr

/-- Closed chance-source kinds (diverse2 bar 2). Parameters
    carry the recomputation; the derivation identifier must
    equal the canonical string recomputed from parameters
    (diverse3); a measured baseline carries its own
    provenance. -/
inductive ChanceSource where
  | derivation (identifier : String) (optionsPerChoice : Nat)
      (independentChoices : Nat)
  | baseline (n : Nat) (successes : Nat)
      (seedStart : Nat) (seedEndExclusive : Nat)
      (provenance : Option Provenance)
deriving DecidableEq, Repr

/-- Canonical derivation identifier (diverse3). -/
def canonicalIdentifier (options choices : Nat) : String :=
  "answer-space:" ++ toString options ++ "x" ++ toString choices

/-- Capped power for the derivation recomputation: values above
    10000 cap out (chance floors to 0bp), and options = 1 is
    handled before any loop, mirroring the Rust leg's hang
    guard (red C3). -/
def cappedSpace : Nat -> Nat -> Nat
  | _, 0 => 1
  | options, choices + 1 =>
      let prev := cappedSpace options choices
      if prev > 10000 then prev else prev * options

/-- Conservative lower bound of a measured baseline rate in
    bp (repair2 root 5): point estimate minus a Hoeffding
    width `sqrt(3/(2n))` in bp (one-sided tail <= exp(-3) <
    5%), floored, Nat subtraction at 0. Stricter than the Rust
    leg's exact CP lower95 (declared divergence, header):
    80/200 -> 4000 - 867 = 3133bp here vs 3419bp in Rust;
    96/200 -> 3933bp vs 4199bp. Either way the inflated
    point estimate never recomputes as chance. Ceiling
    Hoeffding width by bounded search (fuel 2000 > width at
    n = 200, 867bp; kernel-friendly, unlike `Nat.sqrt` under
    `decide +kernel`). -/
def hoeffdingBpAux : Nat -> Nat -> Nat -> Nat
  | 0, _, d => d
  | fuel + 1, n, d =>
      if 300000000 <= d * d * (2 * n) then d
      else hoeffdingBpAux fuel n (d + 1)

def baselineLowerBp (n successes : Nat) : Nat :=
  successes * 10000 / n - hoeffdingBpAux 2000 n 0

/-- Recompute chance in basis points from its source (floor
    rounding, never raises the bar), or `none` if invalid.
    Mirrors `recompute_chance_basis_points` in Rust, with the
    baseline lower-bound divergence declared above. -/
def recomputeChance : ChanceSource -> Option Nat
  | .derivation identifier options choices =>
      if identifier ≠ canonicalIdentifier options choices
          ∨ options = 0 ∨ choices = 0 then none
      else if options = 1 then some 10000
      else some (10000 / cappedSpace options choices)
  | .baseline n successes seedStart seedEndExclusive _provenance =>
      if n < 200 ∨ n > 1000000 ∨ successes > n
          ∨ seedEndExclusive - seedStart ≠ n
          ∨ seedEndExclusive < seedStart
        then none
        else some (baselineLowerBp n successes)

/-- Per-confound ablation evidence (diverse2 bar 1): exactly
    one named confound, attacker id and seed range bound.
    `ciUpperBp` is abstract (assumption A5). -/
structure Evidence where
  confound : String
  attackerId : String
  attackerMeaningful : Bool
  seedStart : Nat
  seedEndExclusive : Nat
  n : Nat
  attackerSuccesses : Nat
  chanceBasisPoints : Nat
  chanceSource : Option ChanceSource
  ciUpperBp : Nat
  provenance : Option Provenance
deriving DecidableEq, Repr

/-- Semantic-review attestation (diverse2 bar 4). -/
structure Review where
  reviewerId : String
  fingerprint : String
deriving DecidableEq, Repr

/-- One branch's construct-validity record. Name meaningfulness
    is carried as booleans (Rust checks characters/folding;
    this model proves structure, not name truth: A1). -/
structure Record where
  branch : String
  componentDeclared : Bool
  componentMeaningful : Bool
  declarantId : String
  declarantMeaningful : Bool
  confounds : List String
  confoundsMeaningful : Bool
  evidence : List Evidence
  review : Option Review
  status : Status
deriving DecidableEq, Repr

/-- External premises A1-A8 as explicit fields; assumed, never
    produced by any theorem below. -/
structure ExternalAssumptions where
  componentNameTrueInReality : Prop
  ablationAttackerRepresentsNamedConfound : Prop
  sourceRegistryEditsReviewed : Prop
  inheritedBarSufficientForConstructValidity : Prop
  ciUpperBpIsTrueClopperPearsonUpper95 : Prop
  reviewerIdentityAuthenticated : Prop
  chanceSourceParametersAreRealMeasurement : Prop
  attackerIdsAreDistinctAttackersNotAliases : Prop
  provenanceHashesHonestAndRunHappened : Prop
  externalAnchorForProvenance : Prop
  runnerReviewerIdentityAndPreRegistrationTimeOrder : Prop

/-- Bar in basis points: max(8%, chance + 2pp). -/
def barBp (chanceBp : Nat) : Nat := max 800 (chanceBp + 200)

/-- Seed ranges overlap (half-open). -/
def seedsOverlap (aStart aEnd bStart bEnd : Nat) : Prop :=
  aStart < bEnd ∧ bStart < aEnd

/-- One evidence record passes individually (Bool form so
    concrete instances are `decide`-checkable): n in
    [200, 10^6] (sanity bound, red C3), seed range length = n,
    sourced recomputing chance under the 4800bp cap, baseline
    seeds disjoint from ablation seeds, point estimate and CI
    upper both <= bar. -/
def evidenceOk (ev : Evidence) : Bool :=
  ev.attackerMeaningful
    && decide (200 <= ev.n)
    && decide (ev.n <= 1000000)
    && decide (ev.attackerSuccesses <= ev.n)
    && decide (ev.seedEndExclusive - ev.seedStart = ev.n)
    && decide (ev.seedStart <= ev.seedEndExclusive)
    && decide (ev.chanceBasisPoints <= 4800)
    && (match ev.chanceSource with
        | none => false
        | some src =>
            decide (recomputeChance src = some ev.chanceBasisPoints)
            && (match src with
                | .baseline bn bs bStart bEnd _prov =>
                    decide (bEnd <= ev.seedStart
                      ∨ ev.seedEndExclusive <= bStart)
                    -- Diverse4 point-rate cap guard: exact Nat
                    -- cross-multiplication, boundary allowed.
                    && decide (bs * 10000 <= 4800 * bn)
                | .derivation _ _ _ => true))
    && decide (ev.attackerSuccesses * 10000
        <= barBp ev.chanceBasisPoints * ev.n)
    && decide (ev.ciUpperBp <= barBp ev.chanceBasisPoints)
    && (match ev.provenance with
        | none => false
        | some prov =>
            decide (prov.attackerCodeFingerprint.length = 64)
            && decide (prov.preRegistrationHash.length = 64)
            && decide (prov.outcomesHash.length = 64)
            && decide (prov.codeFingerprint.length = 64))

def EvidenceOk (ev : Evidence) : Prop := evidenceOk ev = true

instance (ev : Evidence) : Decidable (EvidenceOk ev) :=
  inferInstanceAs (Decidable (evidenceOk ev = true))

/-- Length-prefixed field encoding (unambiguous: "ab"+"c" and
    "a"+"bc" encode differently). -/
def encField (s : String) : String :=
  toString s.length ++ ":" ++ s ++ ";"

def encNat (n : Nat) : String := encField (toString n)

def encProvenance : Option Provenance -> String
  | none => encField "provenance:none"
  | some p =>
      encField "provenance:some" ++ encField p.runnerId
        ++ encField p.attackerCodeFingerprint
        ++ encField p.generatorId ++ encField p.generatorParams
        ++ encField p.scorerId ++ encField p.preRegistrationHash
        ++ encField p.outcomesHash ++ encField p.codeFingerprint
        ++ encField p.runDigest

def encSource : Option ChanceSource -> String
  | none => encField "chance-source:none"
  | some (.derivation identifier options choices) =>
      encField "chance-source:derivation" ++ encField identifier
        ++ encNat options ++ encNat choices
  | some (.baseline n successes seedStart seedEndExclusive prov) =>
      encField "chance-source:baseline" ++ encNat n ++ encNat successes
        ++ encNat seedStart ++ encNat seedEndExclusive
        ++ encProvenance prov

def encEvidence (ev : Evidence) : String :=
  encField ev.confound ++ encField ev.attackerId
    ++ encNat ev.seedStart ++ encNat ev.seedEndExclusive
    ++ encNat ev.n ++ encNat ev.attackerSuccesses
    ++ encNat ev.chanceBasisPoints ++ encSource ev.chanceSource
    ++ encNat ev.ciUpperBp ++ encProvenance ev.provenance

/-- Run-digest encoding the leg recomputes (diverse3): the
    encoding itself, as with `fingerprintOf`; Rust hashes the
    analogous length-prefixed fields with SHA-256 and also
    binds the branch name (declared divergence: this model
    binds confound and every other field, not branch). The
    carried runDigest field is excluded. -/
def evidenceDigest (ev : Evidence) : String :=
  match ev.provenance with
  | none => encField "run-digest:none"
  | some p =>
      encField "run-digest:ablation" ++ encField ev.confound
        ++ encField ev.attackerId
        ++ encField p.attackerCodeFingerprint
        ++ encField p.generatorId ++ encField p.generatorParams
        ++ encField p.scorerId ++ encNat ev.seedStart
        ++ encNat ev.seedEndExclusive ++ encNat ev.n
        ++ encNat ev.attackerSuccesses
        ++ encNat ev.chanceBasisPoints
        ++ encSource ev.chanceSource ++ encField p.runnerId
        ++ encField p.preRegistrationHash
        ++ encField p.outcomesHash ++ encField p.codeFingerprint

/-- Baseline run-digest encoding (diverse3), likewise. -/
def baselineDigest (confound : String) (src : ChanceSource) : String :=
  match src with
  | .baseline n successes seedStart seedEndExclusive (some p) =>
      encField "run-digest:measured-random-baseline"
        ++ encField confound
        ++ encField "measured-random-baseline-attacker"
        ++ encField p.attackerCodeFingerprint
        ++ encField p.generatorId ++ encField p.generatorParams
        ++ encField p.scorerId ++ encNat seedStart
        ++ encNat seedEndExclusive ++ encNat n
        ++ encNat successes ++ encField p.runnerId
        ++ encField p.preRegistrationHash
        ++ encField p.outcomesHash ++ encField p.codeFingerprint
  | _ => encField "run-digest:none"

/-- Canonical fingerprint encoding of exactly the reviewed
    content: bar version, branch, component flags, declarant,
    confound list, every evidence, status, reviewer id. The
    Rust leg hashes this content with SHA-256; this model
    carries the encoding itself, so equality here is the
    binding the hash protects (collision resistance is the
    hash's, assumption-side, not proven here). -/
def fingerprintOf (r : Record) : String :=
  encField "diverse5:bounded-fast-path-point-summary+reflected-full-cdf-wording+corrected-work-formula-36-units;scope=exact-string-equality-only"
    ++ encField r.branch
    ++ encField (toString r.componentDeclared)
    ++ encField (toString r.componentMeaningful)
    ++ encField r.declarantId
    ++ encNat r.confounds.length
    ++ String.join (r.confounds.map encField)
    ++ encNat r.evidence.length
    ++ String.join (r.evidence.map encEvidence)
    ++ encField (match r.status with
        | .unmeasured => "unmeasured"
        | .declaredOnly => "declaredOnly"
        | .measured => "measured")
    ++ encField (match r.review with
        | none => "reviewer:none"
        | some rev => rev.reviewerId)

/-- The validity leg passes for `requested` branch on record
    `r`: same branch, declarations meaningful, measured, every
    confound exactly one own passing evidence, no evidence for
    unnamed confounds, no same-attacker reuse across confounds
    regardless of seeds (H1; alias ids are residual A8), every
    measured baseline disjoint from every evidence seed range
    (H2) and from every other baseline range (repair2 2.1),
    at most 32 confounds/evidence records (H3 work bound),
    attestation present with reviewer != declarant and
    fingerprint bound to this exact record, and every name /
    identifier length at most 128 (repair2 2.2). The last two
    conjuncts are appended after the attestation so earlier
    projection indices are unchanged. -/
def ValidityPasses (requested : String) (r : Record) : Prop :=
  r.branch = requested
    ∧ r.componentDeclared = true
    ∧ r.componentMeaningful = true
    ∧ r.declarantMeaningful = true
    ∧ r.confounds ≠ []
    ∧ r.confoundsMeaningful = true
    ∧ r.status = Status.measured
    ∧ (∀ c ∈ r.confounds,
        ∃ ev ∈ r.evidence, ev.confound = c ∧ EvidenceOk ev
          ∧ ∀ ev' ∈ r.evidence, ev'.confound = c -> ev' = ev)
    ∧ (∀ ev ∈ r.evidence, ev.confound ∈ r.confounds)
    ∧ (∀ ev1 ∈ r.evidence, ∀ ev2 ∈ r.evidence,
        ev1.confound ≠ ev2.confound ->
        ev1.attackerId ≠ ev2.attackerId)
    ∧ (∀ ev ∈ r.evidence, ∀ bn bs bStart bEnd bprov,
        ev.chanceSource = some (.baseline bn bs bStart bEnd bprov) ->
        ∀ ev2 ∈ r.evidence,
          bEnd ≤ ev2.seedStart ∨ ev2.seedEndExclusive ≤ bStart)
    ∧ r.confounds.length ≤ 32 ∧ r.evidence.length ≤ 32
    ∧ (∃ rev, r.review = some rev
        ∧ rev.reviewerId ≠ r.declarantId
        ∧ rev.fingerprint = fingerprintOf r)
    ∧ (∀ ev1 ∈ r.evidence, ∀ ev2 ∈ r.evidence, ev1 ≠ ev2 ->
        ∀ n1 s1 aStart aEnd p1 n2 s2 bStart bEnd p2,
          ev1.chanceSource = some (.baseline n1 s1 aStart aEnd p1) ->
          ev2.chanceSource = some (.baseline n2 s2 bStart bEnd p2) ->
          aEnd ≤ bStart ∨ bEnd ≤ aStart)
    ∧ r.branch.length ≤ 128 ∧ r.declarantId.length ≤ 128
    ∧ (∀ c ∈ r.confounds, c.length ≤ 128)
    ∧ (∀ ev ∈ r.evidence, ev.confound.length ≤ 128
        ∧ ev.attackerId.length ≤ 128
        ∧ (∀ identifier options choices,
            ev.chanceSource
              = some (.derivation identifier options choices) ->
            identifier.length ≤ 128))
    ∧ (∀ rev, r.review = some rev -> rev.reviewerId.length ≤ 128)
    ∧ (∀ ev ∈ r.evidence, ∃ p, ev.provenance = some p
        ∧ p.runnerId ≠ r.declarantId
        ∧ (∀ rev, r.review = some rev -> p.runnerId ≠ rev.reviewerId)
        ∧ p.attackerCodeFingerprint.length = 64
        ∧ p.preRegistrationHash.length = 64
        ∧ p.outcomesHash.length = 64
        ∧ p.codeFingerprint.length = 64
        ∧ p.runDigest = evidenceDigest ev
        ∧ (∀ bn bs bStart bEnd bprov,
            ev.chanceSource
              = some (.baseline bn bs bStart bEnd bprov) ->
            ∃ bp, bprov = some bp
              ∧ bp.runnerId ≠ r.declarantId
              ∧ (∀ rev, r.review = some rev ->
                  bp.runnerId ≠ rev.reviewerId)
              ∧ bp.runDigest
                  = baselineDigest ev.confound
                      (.baseline bn bs bStart bEnd bprov)
              ∧ bp.runDigest ≠ p.runDigest))
    ∧ (∀ ev1 ∈ r.evidence, ∀ ev2 ∈ r.evidence,
        ev1.confound ≠ ev2.confound ->
        ∀ p1 p2, ev1.provenance = some p1 ->
          ev2.provenance = some p2 ->
          p1.attackerCodeFingerprint ≠ p2.attackerCodeFingerprint
            ∧ p1.runDigest ≠ p2.runDigest)
    ∧ ((∀ ev1 ∈ r.evidence, ∀ ev2 ∈ r.evidence,
        ∀ p1 p2, ev1.provenance = some p1 ->
          ev2.provenance = some p2 ->
          p1.outcomesHash = p2.outcomesHash ->
          (ev1.seedStart, ev1.seedEndExclusive, ev1.n,
            ev1.attackerSuccesses)
            = (ev2.seedStart, ev2.seedEndExclusive, ev2.n,
                ev2.attackerSuccesses)
            ∧ p1.generatorId = p2.generatorId
            ∧ p1.generatorParams = p2.generatorParams
            ∧ p1.scorerId = p2.scorerId)
      ∧ (∀ ev ∈ r.evidence, ∀ bn bs bStart bEnd bprov bp,
          ev.chanceSource
            = some (.baseline bn bs bStart bEnd bprov) ->
          bprov = some bp ->
          (∀ ev2 ∈ r.evidence, ∀ p2, ev2.provenance = some p2 ->
            bp.attackerCodeFingerprint
              ≠ p2.attackerCodeFingerprint
            ∧ (bp.outcomesHash = p2.outcomesHash ->
                (bStart, bEnd, bn, bs)
                  = (ev2.seedStart, ev2.seedEndExclusive, ev2.n,
                      ev2.attackerSuccesses)
                  ∧ bp.generatorId = p2.generatorId
                  ∧ bp.generatorParams = p2.generatorParams
                  ∧ bp.scorerId = p2.scorerId))
          ∧ (∀ p, ev.provenance = some p ->
              bp.generatorId = p.generatorId
              ∧ bp.generatorParams = p.generatorParams
              ∧ bp.scorerId = p.scorerId))
      ∧ (∀ ev1 ∈ r.evidence, ∀ ev2 ∈ r.evidence, ev1 ≠ ev2 ->
          ∀ n1 s1 aStart aEnd p1 bp1 n2 s2 bStart bEnd p2 bp2,
            ev1.chanceSource
              = some (.baseline n1 s1 aStart aEnd p1) ->
            p1 = some bp1 ->
            ev2.chanceSource
              = some (.baseline n2 s2 bStart bEnd p2) ->
            p2 = some bp2 ->
            (bp1.outcomesHash = bp2.outcomesHash ->
              (aStart, aEnd, n1, s1) = (bStart, bEnd, n2, s2)
              ∧ bp1.generatorId = bp2.generatorId
              ∧ bp1.generatorParams = bp2.generatorParams
              ∧ bp1.scorerId = bp2.scorerId)
            ∧ bp1.runDigest ≠ bp2.runDigest
            ∧ bp1.attackerCodeFingerprint
                ≠ bp2.attackerCodeFingerprint))
    ∧ ((∀ ev1 ∈ r.evidence, ∀ ev2 ∈ r.evidence,
        ∀ p1 p2, ev1.provenance = some p1 ->
          ev2.provenance = some p2 ->
          p1.codeFingerprint = p2.codeFingerprint
            ∧ p1.preRegistrationHash = p2.preRegistrationHash)
      ∧ (∀ ev ∈ r.evidence, ∀ bn bs bStart bEnd bprov bp,
          ev.chanceSource
            = some (.baseline bn bs bStart bEnd bprov) ->
          bprov = some bp ->
          ∀ ev2 ∈ r.evidence, ∀ p2, ev2.provenance = some p2 ->
            bp.codeFingerprint = p2.codeFingerprint
              ∧ bp.preRegistrationHash = p2.preRegistrationHash)
      ∧ (∀ ev1 ∈ r.evidence, ∀ ev2 ∈ r.evidence,
          ∀ n1 s1 aStart aEnd p1 bp1 n2 s2 bStart bEnd p2 bp2,
            ev1.chanceSource
              = some (.baseline n1 s1 aStart aEnd p1) ->
            p1 = some bp1 ->
            ev2.chanceSource
              = some (.baseline n2 s2 bStart bEnd p2) ->
            p2 = some bp2 ->
            bp1.codeFingerprint = bp2.codeFingerprint
              ∧ bp1.preRegistrationHash
                  = bp2.preRegistrationHash))

/-- A headline permit: anti-cheat PASS *and* validity. -/
def Permit (anticheatPass : Bool) (requested : String) (r : Record) : Prop :=
  anticheatPass = true ∧ ValidityPasses requested r

/-- The old model before Track C: anti-cheat alone minted. -/
def PermitOld (anticheatPass : Bool) : Prop :=
  anticheatPass = true

/-- Refusal verdicts of the Rust leg. -/
inductive Verdict where
  | unknown
  | fail
deriving DecidableEq, Repr

/-- Diverse3 verdict table: verdict depends only on
    (status, defects-empty). Zero defects passes (`none`);
    Measured with any defect is Fail; Unmeasured/DeclaredOnly
    with any defect is Unknown, whatever the evidence
    contains. Continuity: adding a confound, an overlong
    name, or removing evidence cannot flip the verdict at
    fixed status, because none of those is an input. -/
def verdictFor (status : Status) (defectsEmpty : Bool) :
    Option Verdict :=
  if defectsEmpty then none
  else match status with
    | .measured => some .fail
    | .unmeasured => some .unknown
    | .declaredOnly => some .unknown

/-- T1: a permit implies measured per-confound validity with
    attestation for the same branch. -/
theorem t1_permit_implies_measured_validity
    (anticheatPass : Bool) (requested : String) (r : Record)
    (h : Permit anticheatPass requested r) :
    r.branch = requested
      ∧ r.status = Status.measured
      ∧ (∀ c ∈ r.confounds,
          ∃ ev ∈ r.evidence, ev.confound = c ∧ EvidenceOk ev
            ∧ ∀ ev' ∈ r.evidence, ev'.confound = c -> ev' = ev)
      ∧ (∃ rev, r.review = some rev
          ∧ rev.reviewerId ≠ r.declarantId
          ∧ rev.fingerprint = fingerprintOf r) :=
  ⟨h.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- T2: branch binding. -/
theorem t2_validity_branch_binding
    (anticheatPass : Bool) (requested : String) (r : Record)
    (hne : r.branch ≠ requested) :
    ¬ Permit anticheatPass requested r := by
  intro h
  exact hne h.2.1

/-- T3: unmeasured/declaredOnly grants no permit. -/
theorem t3_unmeasured_or_declared_only_no_permit
    (anticheatPass : Bool) (requested : String) (r : Record)
    (hstatus : r.status = Status.unmeasured
      ∨ r.status = Status.declaredOnly) :
    ¬ Permit anticheatPass requested r := by
  intro h
  have hmeasured : r.status = Status.measured :=
    h.2.2.2.2.2.2.2.1
  cases hstatus with
  | inl hu => rw [hu] at hmeasured; exact Status.noConfusion hmeasured
  | inr hd => rw [hd] at hmeasured; exact Status.noConfusion hmeasured

/-- Fixture/self-attested provenance (invented hashes; the
    model cannot distinguish these from a real run's -- A9). -/
def fixtureProv : Provenance :=
  ⟨"fixture-runner",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "fixture-generator:generate", "family=fixture;width=13;height=13",
    "fixture-scorer:verdict==1.0",
    "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
    "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",
    "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd",
    ""⟩

/-- A concrete honest evidence: 8/400, chance 0 sourced from a
    derivation, CI upper 358bp (3.58%) <= 800bp bar, with
    fixture provenance whose run digest is bound by
    `evidenceDigest`. The digest field is 64+ chars of
    encoding here; Rust carries its 64-hex SHA-256. -/
def honestEvBase : Evidence :=
  ⟨"partial-read guessing", "fixture-attacker", true, 1000, 1400,
    400, 8, 0, some (.derivation "answer-space:17x169" 17 169), 358,
    some fixtureProv⟩

def honestEv : Evidence :=
  { honestEvBase with
    provenance := some
      { fixtureProv with runDigest := evidenceDigest honestEvBase } }

def honestRecord : Record :=
  ⟨"noise", true, true, "fixture-declarant", true,
    ["partial-read guessing"], true, [honestEv],
    some ⟨"fixture-reviewer", ""⟩, Status.measured⟩

/-- The honest record with its attestation bound to itself. -/
def honestBound : Record :=
  { honestRecord with
    review := some ⟨"fixture-reviewer", fingerprintOf honestRecord⟩ }

/-- T4 (FLIPPED, diverse2 bar 3): exactly-at-bar point estimate
    16/200 at chance 0 with CI upper 1190bp (11.90%) does NOT
    pass — the pre-diverse2 t4 asserted it passes; that claim
    is refuted here. Honest under-bar evidence (8/400, upper
    358bp) does pass EvidenceOk, and 9/200 (upper 772bp) passes
    while 10/200 (upper 833bp) refuses at chance 0. -/
theorem t4_exactly_at_bar_refused_by_ci :
    ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker", true,
        1000, 1200, 200, 16, 0, some (.derivation "answer-space:17x169" 17 169), 1190, none⟩
    ∧ EvidenceOk honestEv
    ∧ EvidenceOk ⟨"partial-read guessing", "fixture-attacker", true,
        1000, 1200, 200, 9, 0, some (.derivation "answer-space:17x169" 17 169), 772, some fixtureProv⟩
    ∧ ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker", true,
        1000, 1200, 200, 10, 0, some (.derivation "answer-space:17x169" 17 169), 833, none⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- R1 (refutation): anti-cheat PASS alone is not sufficient;
    the shipped-state record refuses. -/
theorem r1_anticheat_alone_not_sufficient :
    ¬ (∀ (requested : String) (r : Record),
        PermitOld true -> Permit true requested r)
    ∧ PermitOld true
    ∧ ¬ Permit true "noise"
        ⟨"noise", false, false, "", false, [], false, [], none,
          Status.unmeasured⟩ := by
  refine ⟨?_, rfl, ?_⟩
  · intro hall
    have h := hall "noise"
      ⟨"noise", false, false, "", false, [], false, [], none,
        Status.unmeasured⟩ rfl
    exact Bool.noConfusion h.2.2.1
  · intro h
    exact Bool.noConfusion h.2.2.1

/-- R2 (refutation): declaration is not validity. -/
theorem r2_declaration_is_not_validity :
    ¬ Permit true "noise"
      ⟨"noise", true, true, "fixture-declarant", true,
        ["partial-read guessing"], true, [], none,
        Status.declaredOnly⟩ := by
  intro h
  exact Status.noConfusion h.2.2.2.2.2.2.2.1


/-- Helper: a bound-fingerprint mismatch refuses (stale
    attestation), whatever else passes. -/
theorem stale_fingerprint_no_pass (requested : String) (r : Record)
    (rev : Review) (hrev : r.review = some rev)
    (hfp : rev.fingerprint ≠ fingerprintOf r) :
    ¬ ValidityPasses requested r := by
  intro h
  obtain ⟨rev', hrev', -, hfp'⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hrev] at hrev'
  have : rev' = rev := Option.some.inj hrev'.symm
  subst this
  exact hfp hfp'

/-- Helper: missing attestation refuses. -/
theorem missing_review_no_pass (requested : String) (r : Record)
    (hrev : r.review = none) :
    ¬ ValidityPasses requested r := by
  intro h
  obtain ⟨rev, hrev', -, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hrev] at hrev'
  cases hrev'

/-- R3 (refutation, diverse2 bar 1): one shared evidence
    covering two confounds grants no permit, however passing
    the single evidence is. -/
theorem r3_shared_evidence_two_confounds_refused :
    ¬ ValidityPasses "noise"
      { honestBound with
        confounds := ["partial-read guessing", "template guessing"] } := by
  intro h
  obtain ⟨ev, hev, hconf, -, -⟩ :=
    h.2.2.2.2.2.2.2.1 "template guessing" (by simp)
  simp [honestBound, honestRecord, honestEv, honestEvBase] at hev
  rw [hev] at hconf
  exact absurd hconf (by decide)

/-- R4 (refutation, diverse2 bar 2): bare/unsourced chance
    grants no permit; sourced-but-not-recomputing (ceil
    rounding 3334bp for space 3) also refuses, floor 3333bp
    recomputes. -/
theorem r4_bare_or_nonrecomputing_chance_refused :
    ¬ EvidenceOk { honestEv with chanceSource := none }
    ∧ recomputeChance (.derivation "answer-space:3x1" 3 1) = some 3333
    ∧ ¬ EvidenceOk { honestEv with
        chanceBasisPoints := 3334,
        chanceSource := some (.derivation "answer-space:3x1" 3 1),
        ciUpperBp := 358 }
    ∧ recomputeChance (.derivation "answer-space:1x1000000" 1 1000000) = some 10000
    ∧ recomputeChance (.derivation "answer-space:0x1" 0 1) = none := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩ <;> decide +kernel

set_option maxHeartbeats 1600000

/-- R5 (refutation, diverse2 bar 4): stale fingerprint after
    any field change (here successes 8 -> 9, and declarant
    swap) grants no permit; missing attestation likewise.
    (maxHeartbeats raised above for the fingerprint decide
    proofs from here on; declared, no native_decide.) -/
theorem r5_stale_fingerprint_refused :
    ¬ ValidityPasses "noise"
      { honestBound with
        evidence := [{ honestEv with attackerSuccesses := 9 }] }
    ∧ ¬ ValidityPasses "noise"
      { honestBound with declarantId := "other-declarant" }
    ∧ ¬ ValidityPasses "noise" { honestBound with review := none } := by
  refine ⟨?_, ?_, ?_⟩
  · exact stale_fingerprint_no_pass "noise" _
      ⟨"fixture-reviewer", fingerprintOf honestRecord⟩ rfl (by decide +kernel)
  · exact stale_fingerprint_no_pass "noise" _
      ⟨"fixture-reviewer", fingerprintOf honestRecord⟩ rfl (by decide +kernel)
  · exact missing_review_no_pass "noise" _ rfl

/-- R6 (refutation, diverse2 bar 4): reviewer = declarant
    grants no permit, even with a bound fingerprint. -/
theorem r6_reviewer_equals_declarant_refused :
    ¬ ValidityPasses "noise"
      { honestRecord with
        review := some ⟨"fixture-declarant",
          fingerprintOf { honestRecord with
            review := some ⟨"fixture-declarant", ""⟩ }⟩ } := by
  intro h
  obtain ⟨rev, hrev, hne, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrev2 : rev.reviewerId = "fixture-declarant" := by
    have h2 := congrArg (Option.map Review.reviewerId) hrev
    simpa using h2.symm
  exact hne hrev2

/-- R7 (refutation): declared chance above the 4800bp cap
    grants no permit even when perfectly sourced (space 2 ->
    5000bp), and a majority attacker never passes. -/
theorem r7_chance_cap_refused :
    ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker", true,
        1000, 1200, 200, 100, 5000, some (.derivation "answer-space:2x1" 2 1), 5604, none⟩
    ∧ ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker", true,
        1000, 1200, 200, 101, 4800,
        some (.baseline 10000 4800 2000000 2010000 none), 5700, none⟩ := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- T5: concatenation-boundary pairs fingerprint differently
    (length-prefixed encoding), and the honest bound record
    passes the leg (control: the new bars are passable). -/
theorem t5_fingerprint_boundary_and_honest_control :
    fingerprintOf { honestRecord with
        declarantId := "ab", confounds := ["cguessing"] }
      ≠ fingerprintOf { honestRecord with
        declarantId := "a", confounds := ["bcguessing"] }
    ∧ ValidityPasses "noise" honestBound := by
  constructor
  · decide +kernel
  · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [honestBound, honestRecord]
    · intro c hc
      simp [honestBound, honestRecord] at hc
      subst hc
      refine ⟨honestEv, by simp [honestBound, honestRecord], rfl,
        by decide +kernel, ?_⟩
      intro ev' hev' _hconf
      simp [honestBound, honestRecord] at hev'
      exact hev'
    · intro ev hev
      simp [honestBound, honestRecord] at hev
      rw [hev]
      simp [honestBound, honestRecord, honestEv, honestEvBase]
    · intro ev1 hev1 ev2 hev2 hne
      simp [honestBound, honestRecord] at hev1 hev2
      rw [hev1, hev2] at hne
      exact absurd rfl hne
    · intro ev hev bn bs bStart bEnd _bprov hsrc
      simp [honestBound, honestRecord] at hev
      rw [hev] at hsrc
      simp [honestEv, honestEvBase] at hsrc
    · decide
    · decide
    · exact ⟨⟨"fixture-reviewer", fingerprintOf honestRecord⟩,
        rfl, by decide, rfl⟩
    · -- Baseline-baseline disjointness (repair2 2.1): the sole
      -- evidence is derivation-sourced, so vacuous.
      intro ev1 hev1 _ev2 _hev2 _hne _n1 _s1 _aStart _aEnd _p1
        _n2 _s2 _bStart _bEnd _p2 hsrc1 _hsrc2
      simp [honestBound, honestRecord] at hev1
      rw [hev1] at hsrc1
      simp [honestEv, honestEvBase] at hsrc1
    · decide
    · decide
    · intro c hc
      simp [honestBound, honestRecord] at hc
      subst hc
      decide
    · intro ev hev
      simp [honestBound, honestRecord] at hev
      rw [hev]
      refine ⟨by decide, by decide, ?_⟩
      intro identifier _options _choices hsrc
      simp [honestEv, honestEvBase] at hsrc
      obtain ⟨hid, -, -⟩ := hsrc
      rw [← hid]
      decide
    · intro rev hrev
      simp [honestBound, honestRecord] at hrev
      cases hrev
      decide
    · -- Provenance (diverse3): fixture provenance present,
      -- runner pairwise distinct, digest bound, no baseline.
      intro ev hev
      simp [honestBound, honestRecord] at hev
      rw [hev]
      refine ⟨{ fixtureProv with
                  runDigest := evidenceDigest honestEvBase },
        rfl, by decide, ?_, by decide, by decide, by decide,
        by decide, ?_, ?_⟩
      · intro rev hrev
        simp [honestBound, honestRecord] at hrev
        cases hrev
        decide
      · simp [honestEv, honestEvBase, evidenceDigest, fixtureProv]
      · intro bn bs bStart bEnd bprov hsrc
        simp [honestEv, honestEvBase] at hsrc
    · -- Alias/digest distinctness: one evidence, vacuous.
      intro ev1 hev1 ev2 hev2 hne
      simp [honestBound, honestRecord] at hev1 hev2
      rw [hev1, hev2] at hne
      exact absurd rfl hne
    · -- Repair1 A11-A15: one derivation-sourced evidence;
      -- outcomes tuple trivially equal to itself, no baseline.
      refine ⟨?_, ?_, ?_⟩
      · intro ev1 hev1 ev2 hev2 p1 p2 hp1 hp2 _hout
        simp [honestBound, honestRecord] at hev1 hev2
        rw [hev1] at hp1
        rw [hev2] at hp2
        simp [honestEv, honestEvBase] at hp1 hp2
        rw [← hp1, ← hp2, hev1, hev2]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · intro ev hev _bn _bs _bStart _bEnd _bprov _bp hsrc _hbprov
        simp [honestBound, honestRecord] at hev
        rw [hev] at hsrc
        simp [honestEv, honestEvBase] at hsrc
      · intro ev1 hev1 ev2 hev2 hne _n1 _s1 _aStart _aEnd _p1 _bp1
          _n2 _s2 _bStart _bEnd _p2 _bp2 _hsrc1 _hp1 _hsrc2 _hp2
        simp [honestBound, honestRecord] at hev1 hev2
        rw [hev1, hev2] at hne
        exact absurd rfl hne
    · -- Repair2 root 2: one derivation-sourced evidence;
      -- shared code/pre-registration trivially itself, no
      -- baseline.
      refine ⟨?_, ?_, ?_⟩
      · intro ev1 hev1 ev2 hev2 p1 p2 hp1 hp2
        simp [honestBound, honestRecord] at hev1 hev2
        rw [hev1] at hp1
        rw [hev2] at hp2
        simp [honestEv, honestEvBase] at hp1 hp2
        rw [← hp1, ← hp2]
        exact ⟨rfl, rfl⟩
      · intro ev hev _bn _bs _bStart _bEnd _bprov _bp hsrc _hbprov
        simp [honestBound, honestRecord] at hev
        rw [hev] at hsrc
        simp [honestEv, honestEvBase] at hsrc
      · intro ev1 hev1 _ev2 _hev2 _n1 _s1 _aStart _aEnd _p1 _bp1
          _n2 _s2 _bStart _bEnd _p2 _bp2 hsrc1 _hp1 _hsrc2 _hp2
        simp [honestBound, honestRecord] at hev1
        rw [hev1] at hsrc1
        simp [honestEv, honestEvBase] at hsrc1

/-- R8 (refutation, repair1 H1): the same attacker id under
    two confounds on DISJOINT adjacent seed ranges
    (5000..5400 / 5400..5800) grants no permit; seed
    disjointness does not split one attacker into two
    confounds' evidence. Alias ids remain residual A8. -/
theorem r8_same_attacker_disjoint_seeds_refused :
    ¬ ValidityPasses "noise"
      ⟨"noise", true, true, "fixture-declarant", true,
        ["partial-read guessing", "template shape guessing"], true,
        [⟨"partial-read guessing", "same attacker", true, 5000, 5400,
            400, 8, 0, some (.derivation "answer-space:17x169" 17 169), 358, none⟩,
          ⟨"template shape guessing", "same attacker", true, 5400, 5800,
            400, 7, 0, some (.derivation "answer-space:17x169" 17 169), 320, none⟩],
        none, Status.measured⟩ := by
  intro h
  have hne := h.2.2.2.2.2.2.2.2.2.1
    ⟨"partial-read guessing", "same attacker", true, 5000, 5400,
      400, 8, 0, some (.derivation "answer-space:17x169" 17 169), 358, none⟩ (by simp)
    ⟨"template shape guessing", "same attacker", true, 5400, 5800,
      400, 7, 0, some (.derivation "answer-space:17x169" 17 169), 320, none⟩ (by simp)
    (by decide)
  exact hne rfl

/-- R9 (refutation, repair1 H2): a measured baseline whose
    seed range (9000..9400) sits on ANOTHER confound's
    evidence seeds grants no permit, even though it is
    disjoint from its own confound's evidence (5000..5400). -/
theorem r9_baseline_on_other_evidence_refused :
    ¬ ValidityPasses "noise"
      ⟨"noise", true, true, "fixture-declarant", true,
        ["partial-read guessing", "template shape guessing"], true,
        [⟨"partial-read guessing", "partial-read attacker", true,
            5000, 5400, 400, 8, 100,
            some (.baseline 400 4 9000 9400 none), 358, none⟩,
          ⟨"template shape guessing", "template attacker", true,
            9000, 9400, 400, 7, 0, some (.derivation "answer-space:17x169" 17 169), 320, none⟩],
        none, Status.measured⟩ := by
  intro h
  have hdisj := h.2.2.2.2.2.2.2.2.2.2.1
    ⟨"partial-read guessing", "partial-read attacker", true,
      5000, 5400, 400, 8, 100, some (.baseline 400 4 9000 9400 none), 358, none⟩
    (by simp) 400 4 9000 9400 none rfl
    ⟨"template shape guessing", "template attacker", true,
      9000, 9400, 400, 7, 0, some (.derivation "answer-space:17x169" 17 169), 320, none⟩
    (by simp)
  cases hdisj with
  | inl hle => exact absurd hle (by decide)
  | inr hle => exact absurd hle (by decide)

/-- R10 (refutation, repair1 H3): more than 32 declared
    confounds grants no permit (CI work bound), however the
    rest of the record looks. -/
theorem r10_confound_cap_refused :
    ¬ ValidityPasses "noise"
      { honestBound with
        confounds := List.replicate 33 "partial-read guessing" } := by
  intro h
  have hcap := h.2.2.2.2.2.2.2.2.2.2.2.1
  simp at hcap


/-- R11 (refutation, repair2 2.1): overlapping-but-distinct
    measured baselines (30000..30400 and 30200..30600, both
    disjoint from all evidence, chance 100bp each) grant no
    permit; an identically shared baseline likewise. Touching
    baselines pass in the Rust honest control. -/
theorem r11_baseline_baseline_overlap_refused :
    ¬ ValidityPasses "noise"
      ⟨"noise", true, true, "fixture-declarant", true,
        ["partial-read guessing", "template shape guessing"], true,
        [⟨"partial-read guessing", "partial-read attacker", true,
            5000, 5400, 400, 8, 100,
            some (.baseline 400 4 30000 30400 none), 358, none⟩,
          ⟨"template shape guessing", "template attacker", true,
            9000, 9400, 400, 7, 100,
            some (.baseline 400 4 30200 30600 none), 320, none⟩],
        none, Status.measured⟩
    ∧ ¬ ValidityPasses "noise"
      ⟨"noise", true, true, "fixture-declarant", true,
        ["partial-read guessing", "template shape guessing"], true,
        [⟨"partial-read guessing", "partial-read attacker", true,
            5000, 5400, 400, 8, 100,
            some (.baseline 400 4 30000 30400 none), 358, none⟩,
          ⟨"template shape guessing", "template attacker", true,
            9000, 9400, 400, 7, 100,
            some (.baseline 400 4 30000 30400 none), 320, none⟩],
        none, Status.measured⟩ := by
  constructor
  · intro h
    have hdisj := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨"partial-read guessing", "partial-read attacker", true,
        5000, 5400, 400, 8, 100, some (.baseline 400 4 30000 30400 none), 358, none⟩
      (by simp)
      ⟨"template shape guessing", "template attacker", true,
        9000, 9400, 400, 7, 100, some (.baseline 400 4 30200 30600 none), 320, none⟩
      (by simp) (by decide) 400 4 30000 30400 none 400 4 30200 30600 none rfl rfl
    cases hdisj with
    | inl hle => exact absurd hle (by decide)
    | inr hle => exact absurd hle (by decide)
  · intro h
    have hdisj := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨"partial-read guessing", "partial-read attacker", true,
        5000, 5400, 400, 8, 100, some (.baseline 400 4 30000 30400 none), 358, none⟩
      (by simp)
      ⟨"template shape guessing", "template attacker", true,
        9000, 9400, 400, 7, 100, some (.baseline 400 4 30000 30400 none), 320, none⟩
      (by simp) (by decide) 400 4 30000 30400 none 400 4 30000 30400 none rfl rfl
    cases hdisj with
    | inl hle => exact absurd hle (by decide)
    | inr hle => exact absurd hle (by decide)

/-- R12 (refutation, repair2 2.2 + diverse3 canonical
    identifier): a 129-long declaration name grants no permit;
    a non-canonical derivation identifier (129-long, 128-long,
    or free-form) does not recompute; the canonical identifier
    recomputes. Rust caps name bytes and refuses before any
    normalization/fingerprint work (timing in Rust test). -/
theorem r12_overlong_name_or_identifier_refused :
    ¬ ValidityPasses "noise"
      { honestBound with declarantId := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" }
    ∧ ¬ EvidenceOk { honestEv with
        chanceSource := some (.derivation "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" 17 169) }
    ∧ recomputeChance (.derivation "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" 17 169) = none
    ∧ recomputeChance (.derivation "answer-space:17x169" 17 169) = some 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hlen := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact absurd hlen (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- R13 (refutation/classification, diverse3 verdict table):
    33 declared confounds, unmeasured, zero evidence grants
    no permit and classifies Unknown; the same shape Measured
    with zero evidence classifies Fail (continuity: evidence
    removal / 33rd confound never flips at fixed status). -/
theorem r13_over_cap_no_evidence_verdict_unknown :
    ¬ ValidityPasses "noise"
      ⟨"noise", false, false, "", false,
        List.replicate 33 "partial-read guessing", false, [],
        none, Status.unmeasured⟩
    ∧ verdictFor Status.unmeasured false = some Verdict.unknown
    ∧ verdictFor Status.measured false = some Verdict.fail
    ∧ verdictFor Status.declaredOnly false = some Verdict.unknown
    ∧ verdictFor Status.measured true = none := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro h
  have hcap := h.2.2.2.2.2.2.2.2.2.2.2.1
  simp at hcap

/-- R14 (refutation, diverse3 verdict continuity): verdict
    depends only on (status, defects-empty), so no
    confound-count/name-length/evidence change at fixed
    status flips Fail<->Unknown; Measured declaration-only
    defects are Fail, Unmeasured over-bar defects Unknown. -/
theorem r14_verdict_continuity :
    (∀ defectsEmpty : Bool,
      verdictFor Status.measured defectsEmpty
        = if defectsEmpty then none else some Verdict.fail)
    ∧ (∀ defectsEmpty : Bool,
      verdictFor Status.unmeasured defectsEmpty
        = if defectsEmpty then none else some Verdict.unknown)
    ∧ verdictFor Status.measured false
        ≠ verdictFor Status.unmeasured false := by
  refine ⟨fun b => by cases b <;> rfl, fun b => by cases b <;> rfl,
    by decide⟩

/-- R15 (refutation, diverse3 alias closure): two confounds
    whose evidence carries the SAME attacker code fingerprint
    (distinct attacker ids) grant no permit. -/
theorem r15_alias_same_code_fingerprint_refused :
    ¬ ValidityPasses "noise"
      { honestBound with
        confounds := ["partial-read guessing", "template guessing"],
        evidence := [honestEv,
          { honestEv with
            confound := "template guessing",
            attackerId := "totally different attacker" }] } := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, halias, _, _⟩ := h
  have hne := halias honestEv (by simp [honestBound, honestRecord])
    { honestEv with
      confound := "template guessing",
      attackerId := "totally different attacker" }
    (by simp [honestBound, honestRecord]) (by decide)
    { fixtureProv with runDigest := evidenceDigest honestEvBase }
    { fixtureProv with runDigest := evidenceDigest honestEvBase }
    rfl rfl
  exact hne.1 rfl

/-- R16 (refutation, diverse3 canonical identifier):
    free-form identifiers do not recompute; canonical does. -/
theorem r16_noncanonical_identifier_refused :
    recomputeChance (.derivation "........abc" 17 169) = none
    ∧ recomputeChance (.derivation "12345 abc" 17 169) = none
    ∧ recomputeChance (.derivation "answer-space:17x169" 17 169)
        = some 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- R17 (refutation, diverse3 pairwise roles): runner equal
    to reviewer grants no permit. -/
theorem r17_runner_equals_reviewer_refused :
    ¬ ValidityPasses "noise"
      { honestBound with
        evidence := [{ honestEv with
          provenance := some
            { fixtureProv with
              runnerId := "fixture-reviewer",
              runDigest := evidenceDigest honestEvBase } }] } := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hprov, _, _, _⟩ := h
  obtain ⟨p, hp, -, hrunner, -⟩ :=
    hprov { honestEv with
      provenance := some
        { fixtureProv with
          runnerId := "fixture-reviewer",
          runDigest := evidenceDigest honestEvBase } }
      (by simp [honestBound, honestRecord])
  have hne := hrunner ⟨"fixture-reviewer", fingerprintOf honestRecord⟩
    (by simp [honestBound, honestRecord])
  simp at hp
  rw [← hp] at hne
  exact hne rfl

/-- R18 (honest-scope refutation, diverse3 A9): fabricated
    but internally consistent provenance PASSES the abstract
    leg -- `honestBound` carries invented fixture hashes and
    a fixture runner, yet passes. Provenance alone therefore
    does not prove a run happened, who ran it, or that
    pre-registration preceded it; without an external anchor
    it is self-attested only, and the shipped registry stays
    Unmeasured. -/
theorem r18_fabricated_consistent_provenance_passes :
    ValidityPasses "noise" honestBound
    ∧ honestEv.provenance
        = some { fixtureProv with
            runDigest := evidenceDigest honestEvBase } :=
  ⟨t5_fingerprint_boundary_and_honest_control.2, rfl⟩

/-- Baseline-sourced variant of `honestEv` for r19: baseline
    provenance is `fixtureProv` itself (same attacker code
    fingerprint and outcomes hash as the ablation). -/
def repair1BaselineEv : Evidence :=
  { honestEv with
    chanceBasisPoints := 100,
    chanceSource := some (.baseline 400 4 20000 20400
      (some fixtureProv)) }

/-- R19 (refutations, diverse3 repair1 red A11-A15): each
    honest-field channel grants no permit -- A11 identical
    outcomes hash over different seeds/successes; A12 baseline
    attacker code = ablation attacker code; A13 baseline
    generator params mismatch; A14 baseline outcomes hash =
    ablation outcomes hash over disjoint seeds; A15 two
    baselines sharing an outcomes hash over disjoint seeds. -/
theorem r19_repair1_a11_a15_refused :
    ¬ ValidityPasses "noise"
      { honestBound with
        confounds := ["partial-read guessing", "template guessing"],
        evidence := [honestEv,
          { honestEv with
            confound := "template guessing",
            attackerId := "template attacker",
            seedStart := 5000, seedEndExclusive := 5400,
            attackerSuccesses := 9 }] }
    ∧ ¬ ValidityPasses "noise"
      { honestBound with evidence := [repair1BaselineEv] }
    ∧ ¬ ValidityPasses "noise"
      { honestBound with
        evidence := [{ honestEv with
          chanceBasisPoints := 100,
          chanceSource := some (.baseline 400 4 20000 20400
            (some { fixtureProv with
              generatorParams := "family=tiny" })) }] }
    ∧ ¬ ValidityPasses "noise"
      { honestBound with
        confounds := ["partial-read guessing", "template guessing"],
        evidence := [repair1BaselineEv,
          { honestEv with
            confound := "template guessing",
            attackerId := "template attacker",
            seedStart := 5000, seedEndExclusive := 5400,
            chanceBasisPoints := 100,
            chanceSource := some (.baseline 400 4 30000 30400
              (some fixtureProv)) }] } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- A11 (also covers the A14/A15 outcomes mechanism shape).
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrepair, _⟩ := h
    have htuple := hrepair.1 honestEv
      (by simp [honestBound, honestRecord])
      { honestEv with
        confound := "template guessing",
        attackerId := "template attacker",
        seedStart := 5000, seedEndExclusive := 5400,
        attackerSuccesses := 9 }
      (by simp [honestBound, honestRecord])
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      rfl rfl rfl
    simp [honestEv, honestEvBase] at htuple
  · -- A12 + A14: baseline code and outcomes hash both equal
    -- the ablation's (fixtureProv on both sides).
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrepair, _⟩ := h
    have hbase := hrepair.2.1 repair1BaselineEv
      (by simp [honestBound, honestRecord])
      400 4 20000 20400 (some fixtureProv) fixtureProv rfl rfl
    have hne := (hbase.1 repair1BaselineEv
      (by simp [honestBound, honestRecord])
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      rfl).1
    have htuple := (hbase.1 repair1BaselineEv
      (by simp [honestBound, honestRecord])
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      rfl).2 rfl
    simp [repair1BaselineEv, honestEv, honestEvBase] at htuple
  · -- A13: baseline generator params mismatch.
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrepair, _⟩ := h
    have hbase := hrepair.2.1
      { honestEv with
        chanceBasisPoints := 100,
        chanceSource := some (.baseline 400 4 20000 20400
          (some { fixtureProv with
            generatorParams := "family=tiny" })) }
      (by simp [honestBound, honestRecord])
      400 4 20000 20400
      (some { fixtureProv with generatorParams := "family=tiny" })
      { fixtureProv with generatorParams := "family=tiny" } rfl rfl
    have heq := (hbase.2
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      rfl).2.1
    simp [fixtureProv] at heq
  · -- A15: two baselines, same outcomes hash, disjoint seeds.
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrepair, _⟩ := h
    have htuple := (hrepair.2.2 repair1BaselineEv
      (by simp [honestBound, honestRecord])
      { honestEv with
        confound := "template guessing",
        attackerId := "template attacker",
        seedStart := 5000, seedEndExclusive := 5400,
        chanceBasisPoints := 100,
        chanceSource := some (.baseline 400 4 30000 30400
          (some fixtureProv)) }
      (by simp [honestBound, honestRecord])
      (by
        intro heq
        have hconf := congrArg Evidence.confound heq
        simp [repair1BaselineEv, honestEv, honestEvBase] at hconf)
      400 4 20000 20400 (some fixtureProv) fixtureProv
      400 4 30000 30400 (some fixtureProv) fixtureProv
      rfl rfl rfl rfl).1 rfl
    simp at htuple

/-- R20 (refutations, diverse3 repair2 red roots 2-5; root 1
    scope pin): baseline code fingerprint or pre-registration
    hash differing from the ablation's grants no permit
    (root 2, B3/B4); identical outcomes hash + identical
    tuple with different generator params grants no permit
    (root 3, B6); two baselines sharing an attacker code
    fingerprint grant no permit (root 4, B7); baseline chance
    recomputes to a lower bound, never the inflated point
    estimate, and the justified bar stays below the old
    licensed ablation rates 4100bp/4800bp (root 5, B8/B9;
    Hoeffding values here, exact CP 3419bp/4199bp in Rust);
    and a strong-solver-rate baseline (4000/10000) still
    satisfies EvidenceOk -- baseline randomness is
    self-attested only, exact string/hash equality is the
    whole coded scope (root 1). -/
theorem r20_repair2_roots2_5_refused :
    ¬ ValidityPasses "noise"
      { honestBound with
        evidence := [{ honestEv with
          chanceBasisPoints := 0,
          chanceSource := some (.baseline 400 4 20000 20400
            (some { fixtureProv with
              codeFingerprint :=
                "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })) }] }
    ∧ ¬ ValidityPasses "noise"
      { honestBound with
        evidence := [{ honestEv with
          chanceBasisPoints := 0,
          chanceSource := some (.baseline 400 4 20000 20400
            (some { fixtureProv with
              preRegistrationHash :=
                "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })) }] }
    ∧ ¬ ValidityPasses "noise"
      { honestBound with
        confounds := ["partial-read guessing", "template guessing"],
        evidence := [honestEv,
          { honestEv with
            confound := "template guessing",
            attackerId := "template attacker",
            provenance := some
              { fixtureProv with
                generatorParams := "family=other",
                runDigest := evidenceDigest honestEvBase } }] }
    ∧ ¬ ValidityPasses "noise"
      { honestBound with
        confounds := ["partial-read guessing", "template guessing"],
        evidence := [repair1BaselineEv,
          { honestEv with
            confound := "template guessing",
            attackerId := "template attacker",
            seedStart := 5000, seedEndExclusive := 5400,
            chanceBasisPoints := 0,
            chanceSource := some (.baseline 400 4 30000 30400
              (some { fixtureProv with
                outcomesHash :=
                  "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" })) }] }
    ∧ recomputeChance (.baseline 200 80 0 200 none) = some 3133
    ∧ recomputeChance (.baseline 200 96 0 200 none) = some 3933
    ∧ barBp 3133 < 4100 ∧ barBp 3933 < 4800
    ∧ EvidenceOk ⟨"partial-read guessing", "fixture-attacker",
        true, 1000, 11000, 10000, 3900, 3877,
        some (.baseline 10000 4000 100000 110000
          (some { fixtureProv with
            attackerCodeFingerprint :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })),
        3982, some fixtureProv⟩ := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel,
    by decide, by decide, by decide +kernel⟩
  · -- Root 2 / B3: baseline code fingerprint differs.
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hroot2⟩ := h
    have heq := hroot2.2.1
      { honestEv with
        chanceBasisPoints := 0,
        chanceSource := some (.baseline 400 4 20000 20400
          (some { fixtureProv with
            codeFingerprint :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })) }
      (by simp [honestBound, honestRecord])
      400 4 20000 20400
      (some { fixtureProv with
        codeFingerprint :=
          "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })
      { fixtureProv with
        codeFingerprint :=
          "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" }
      rfl rfl
      { honestEv with
        chanceBasisPoints := 0,
        chanceSource := some (.baseline 400 4 20000 20400
          (some { fixtureProv with
            codeFingerprint :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })) }
      (by simp [honestBound, honestRecord])
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      rfl
    simp [fixtureProv] at heq
  · -- Root 2 / B4: baseline pre-registration hash differs.
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hroot2⟩ := h
    have heq := hroot2.2.1
      { honestEv with
        chanceBasisPoints := 0,
        chanceSource := some (.baseline 400 4 20000 20400
          (some { fixtureProv with
            preRegistrationHash :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })) }
      (by simp [honestBound, honestRecord])
      400 4 20000 20400
      (some { fixtureProv with
        preRegistrationHash :=
          "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })
      { fixtureProv with
        preRegistrationHash :=
          "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" }
      rfl rfl
      { honestEv with
        chanceBasisPoints := 0,
        chanceSource := some (.baseline 400 4 20000 20400
          (some { fixtureProv with
            preRegistrationHash :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })) }
      (by simp [honestBound, honestRecord])
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      rfl
    simp [fixtureProv] at heq
  · -- Root 3 / B6: identical outcomes + tuple, generator
    -- params differ.
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrepair, _⟩ := h
    have hguard := hrepair.1 honestEv
      (by simp [honestBound, honestRecord])
      { honestEv with
        confound := "template guessing",
        attackerId := "template attacker",
        provenance := some
          { fixtureProv with
            generatorParams := "family=other",
            runDigest := evidenceDigest honestEvBase } }
      (by simp [honestBound, honestRecord])
      { fixtureProv with runDigest := evidenceDigest honestEvBase }
      { fixtureProv with
        generatorParams := "family=other",
        runDigest := evidenceDigest honestEvBase }
      rfl rfl rfl
    simp [fixtureProv] at hguard
  · -- Root 4 / B7: two baselines, same attacker code
    -- fingerprint, different outcomes, disjoint seeds.
    intro h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrepair, _⟩ := h
    have hne := (hrepair.2.2 repair1BaselineEv
      (by simp [honestBound, honestRecord])
      { honestEv with
        confound := "template guessing",
        attackerId := "template attacker",
        seedStart := 5000, seedEndExclusive := 5400,
        chanceBasisPoints := 0,
        chanceSource := some (.baseline 400 4 30000 30400
          (some { fixtureProv with
            outcomesHash :=
              "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" })) }
      (by simp [honestBound, honestRecord])
      (by
        intro heq
        have hconf := congrArg Evidence.confound heq
        simp [repair1BaselineEv, honestEv, honestEvBase] at hconf)
      400 4 20000 20400 (some fixtureProv) fixtureProv
      400 4 30000 30400
      (some { fixtureProv with
        outcomesHash :=
          "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" })
      { fixtureProv with
        outcomesHash :=
          "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" }
      rfl rfl rfl rfl).2.2
    exact hne rfl

/-- Diverse4 chance-computation regime classification
    (mirrors the Rust regime table): successes = 0 is exact
    0bp with no CDF evaluated; 1 <= successes <= n/2 is the
    direct log-space tail P(X <= successes-1); successes >
    n/2 is the reflected tail. Float behaviour unmodelled
    (header). -/
inductive ChanceRegime where
  | zeroSuccesses
  | directTail
  | reflectedTail
deriving DecidableEq, Repr

def chanceRegime (n successes : Nat) : ChanceRegime :=
  if successes = 0 then .zeroSuccesses
  else if successes * 2 <= n then .directTail
  else .reflectedTail

/-- Diverse4 point-rate cap predicate: exact Nat
    cross-multiplication, no float; point rate exactly
    4800bp is allowed. -/
def pointRateCapOk (n successes : Nat) : Bool :=
  decide (successes * 10000 <= 4800 * n)

/-- Reflected CDF in per-myriad units, defined by the
    symmetry identity Rust uses: P(X <= k | p) =
    1 - P(Y <= n-k-1 | 1-p). Stated as the model's
    definition; the Rust float computation of either side
    is unmodelled here (header). -/
def reflectedCdfBp (cdfBp : Nat -> Nat -> Nat -> Nat)
    (n k p : Nat) : Nat :=
  10000 - cdfBp n (n - k - 1) (10000 - p)

/-- T6 (diverse4 regime totality + corners): every
    (n, successes) with successes <= n is in exactly one
    regime, including successes = 0, 1, n-1, n at
    n = 1000000 (E11/E12/E21/E22 shapes), and the reflected
    tail index for successes > n/2 is n - successes. -/
theorem t6_diverse4_regime_total_and_corners :
    (∀ n successes : Nat, successes <= n ->
      (successes = 0 ∧ chanceRegime n successes = .zeroSuccesses)
      ∨ (1 <= successes ∧ successes * 2 <= n
          ∧ chanceRegime n successes = .directTail)
      ∨ (successes * 2 > n
          ∧ chanceRegime n successes = .reflectedTail))
    ∧ chanceRegime 1000000 0 = .zeroSuccesses
    ∧ chanceRegime 1000000 1 = .directTail
    ∧ chanceRegime 1000000 999999 = .reflectedTail
    ∧ chanceRegime 1000000 1000000 = .reflectedTail
    ∧ (∀ n successes : Nat, 1 <= successes -> successes <= n ->
        n - (successes - 1) - 1 = n - successes) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, fun n successes _h1 _h2 => by omega⟩
  intro n successes _h
  unfold chanceRegime
  split
  · exact Or.inl ⟨by assumption, rfl⟩
  · split
    · exact Or.inr (Or.inl ⟨by omega, by assumption, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-- R21 (refutation, diverse4 old corner refused): a
    near-perfect large-n baseline grants no EvidenceOk --
    999999/1000000 declared 0bp (C23), 1000000/1000000
    declared 0bp (C23c, k = n at MAX), and 999999/1000000
    declared 9999bp all refuse (point-rate cap, and chance
    does not recompute to the declared value in this model
    either). -/
theorem r21_diverse4_old_corner_refused :
    ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker",
        true, 1000, 11000, 10000, 0, 0,
        some (.baseline 1000000 999999 10000000 11000000
          (some fixtureProv)), 29, some fixtureProv⟩
    ∧ ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker",
        true, 1000, 11000, 10000, 0, 0,
        some (.baseline 1000000 1000000 10000000 11000000
          (some fixtureProv)), 29, some fixtureProv⟩
    ∧ ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker",
        true, 1000, 11000, 10000, 0, 9999,
        some (.baseline 1000000 999999 10000000 11000000
          (some fixtureProv)), 29, some fixtureProv⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- R22 (refutation, diverse4 point-rate cap): C5/C6 shapes
    flip to REFUSE on the point-rate guard while point rate
    exactly 4800bp stays allowed. Declared chance here is
    this model's Hoeffding recomputation (C5: 4533bp, C6:
    4760bp; Rust exact CP: 4793bp/4800bp, declared
    divergence) so the point-rate cap is the deciding
    defect in-model; the boundary control (96/200, model
    chance 3933bp) passes EvidenceOk. -/
theorem r22_diverse4_point_rate_cap_flips_c5_c6 :
    pointRateCapOk 200 108 = false
    ∧ pointRateCapOk 10000 4883 = false
    ∧ pointRateCapOk 10000 4801 = false
    ∧ pointRateCapOk 200 96 = true
    ∧ pointRateCapOk 10000 4800 = true
    ∧ ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker",
        true, 1000, 11000, 10000, 4600, 4533,
        some (.baseline 200 108 10000000 10000200
          (some { fixtureProv with
            attackerCodeFingerprint :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })),
        4700, some fixtureProv⟩
    ∧ ¬ EvidenceOk ⟨"partial-read guessing", "fixture-attacker",
        true, 1000, 11000, 10000, 4900, 4760,
        some (.baseline 10000 4883 10000000 10010000
          (some { fixtureProv with
            attackerCodeFingerprint :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })),
        4950, some fixtureProv⟩
    ∧ EvidenceOk ⟨"partial-read guessing", "fixture-attacker",
        true, 1000, 11000, 10000, 4000, 3933,
        some (.baseline 200 96 10000000 10000200
          (some { fixtureProv with
            attackerCodeFingerprint :=
              "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" })),
        4100, some fixtureProv⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

/-- R23 (honest-scope refutation, diverse4): fabricated but
    internally consistent provenance still PASSES the
    abstract leg (r18 restated under the diverse4 bar tag);
    provenance alone does not prove a run happened, and the
    shipped registry stays Unmeasured. -/
theorem r23_diverse4_fabricated_provenance_still_passes :
    ValidityPasses "noise" honestBound
    ∧ honestEv.provenance
        = some { fixtureProv with
            runDigest := evidenceDigest honestEvBase } :=
  r18_fabricated_consistent_provenance_passes

/-- Diverse5 point-rate offender predicate (abstract):
    well-formed measured-baseline parameters (n in
    [200, 1000000], successes <= n) and point rate above
    the 4800bp cap in exact Nat cross-multiplication.
    Exactly 4800bp is not an offender; ill-formed
    parameters are never offenders. Seed-range mismatch,
    provenance and declared chance are not inputs, so they
    cannot remove an offender (mirrors the Rust scan). -/
def baselineOffender (n successes : Nat) : Bool :=
  decide (200 <= n ∧ n <= 1000000 ∧ successes <= n
    ∧ successes * 10000 > 4800 * n)

/-- Offender status of one evidence entry: only a measured
    baseline can offend; derivation-sourced and bare
    chance never do. -/
def evidenceOffender (ev : Evidence) : Bool :=
  match ev.chanceSource with
  | some (.baseline bn bs _ _ _) => baselineOffender bn bs
  | _ => false

/-- Exact offender count over ALL evidence entries, in
    order, no truncation at 32 (diverse5 scan). -/
def offenderCount (evs : List Evidence) : Nat :=
  (evs.filter (fun ev => evidenceOffender ev = true)).length

/-- Abstract summary naming: the one bounded summary
    reason is named iff the offender count is at least 1.
    The Rust reason string itself is unmodelled (header). -/
def summaryNamed (r : Record) : Bool :=
  decide (1 <= offenderCount r.evidence)

/-- Diverse5 corrected CDF/logC units per evidence entry,
    worst case: ablation CDF 2 (1 tail + 1 log C) +
    baseline chance recompute 17 (at most 16 predicate
    tails + 1 shared log C) + baseline run-digest
    recompute 17. Arithmetic only; Rust call sites and
    timing are unmodelled (header). -/
def cdfLogcUnitsPerEvidence : Nat := 2 + (16 + 1) + (16 + 1)

/-- T7 (diverse5 fast-path contract + unit arithmetic):
    a fast-path record (over 32 confounds, over 32
    evidence, or an overlong confound name) never passes
    the abstract leg, whatever the offender count; summary
    naming is exactly count >= 1; exactly-4800bp and
    ill-formed baselines are not offenders while 4801bp
    is; units per evidence are 36 and the whole-record
    bound at 32 confounds is
    32 * 36 * (1000000/2 + 1) = 576001152 steps. -/
theorem t7_diverse5_fast_path_contract :
    (∀ r : Record,
      32 < r.confounds.length ∨ 32 < r.evidence.length
        ∨ (∃ c ∈ r.confounds, 128 < c.length) ->
      ¬ ValidityPasses r.branch r)
    ∧ (∀ r : Record,
        summaryNamed r = true ↔ 1 <= offenderCount r.evidence)
    ∧ baselineOffender 10000 4800 = false
    ∧ baselineOffender 10000 4801 = true
    ∧ baselineOffender 199 199 = false
    ∧ baselineOffender 1000001 1000001 = false
    ∧ baselineOffender 10000 10001 = false
    ∧ cdfLogcUnitsPerEvidence = 36
    ∧ 32 * cdfLogcUnitsPerEvidence * (1000000 / 2 + 1)
        = 576001152 := by
  refine ⟨?_, fun r => by simp [summaryNamed], rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  intro r hfast hpass
  cases hfast with
  | inl hconf =>
      have hle := hpass.2.2.2.2.2.2.2.2.2.2.2.1
      omega
  | inr hrest =>
      cases hrest with
      | inl hev =>
          have hle := hpass.2.2.2.2.2.2.2.2.2.2.2.2.1
          omega
      | inr hover =>
          obtain ⟨c, hc, hlen⟩ := hover
          have hle :=
            hpass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc
          omega

/-- A concrete offender evidence (baseline 9999/10000). -/
def offenderEv : Evidence :=
  { honestEv with
    chanceSource :=
      some (.baseline 10000 9999 10000000 10010000 none) }

/-- R24 (refutation, diverse5): a fast-path record with an
    offender is refused -- the bounded summary naming it
    does not mint a pass. -/
theorem r24_diverse5_fast_path_offender_refused :
    offenderCount [offenderEv] = 1
    ∧ summaryNamed
        { honestBound with
          confounds := List.replicate 33 "partial-read guessing"
          evidence := [offenderEv] } = true
    ∧ ¬ ValidityPasses "noise"
        { honestBound with
          confounds := List.replicate 33 "partial-read guessing"
          evidence := [offenderEv] } := by
  refine ⟨rfl, rfl, ?_⟩
  exact t7_diverse5_fast_path_contract.1 _ (Or.inl (by simp))

/-- R25 (refutation, diverse5): a no-offender over-cap
    record is still refused on the bound, with no summary
    named. -/
theorem r25_diverse5_no_offender_over_cap_refused :
    offenderCount [honestEv] = 0
    ∧ summaryNamed
        { honestBound with
          confounds := List.replicate 33 "partial-read guessing" }
        = false
    ∧ ¬ ValidityPasses "noise"
        { honestBound with
          confounds := List.replicate 33 "partial-read guessing" } := by
  refine ⟨rfl, rfl, ?_⟩
  exact t7_diverse5_fast_path_contract.1 _ (Or.inl (by simp))

/-- R26 (honest-scope refutation, diverse5): fabricated
    but internally consistent provenance still PASSES the
    abstract normal leg (r18/r23 restated under the
    diverse5 bar tag); shipped registry stays Unmeasured. -/
theorem r26_diverse5_fabricated_provenance_still_passes :
    ValidityPasses "noise" honestBound
    ∧ honestEv.provenance
        = some { fixtureProv with
            runDigest := evidenceDigest honestEvBase } :=
  r18_fabricated_consistent_provenance_passes

#print axioms t1_permit_implies_measured_validity
#print axioms t2_validity_branch_binding
#print axioms t3_unmeasured_or_declared_only_no_permit
#print axioms t4_exactly_at_bar_refused_by_ci
#print axioms r1_anticheat_alone_not_sufficient
#print axioms r2_declaration_is_not_validity
#print axioms r3_shared_evidence_two_confounds_refused
#print axioms r4_bare_or_nonrecomputing_chance_refused
#print axioms r5_stale_fingerprint_refused
#print axioms r6_reviewer_equals_declarant_refused
#print axioms r7_chance_cap_refused
#print axioms stale_fingerprint_no_pass
#print axioms missing_review_no_pass
#print axioms t5_fingerprint_boundary_and_honest_control
#print axioms r8_same_attacker_disjoint_seeds_refused
#print axioms r9_baseline_on_other_evidence_refused
#print axioms r10_confound_cap_refused
#print axioms r11_baseline_baseline_overlap_refused
#print axioms r12_overlong_name_or_identifier_refused
#print axioms r13_over_cap_no_evidence_verdict_unknown
#print axioms r14_verdict_continuity
#print axioms r15_alias_same_code_fingerprint_refused
#print axioms r16_noncanonical_identifier_refused
#print axioms r17_runner_equals_reviewer_refused
#print axioms r18_fabricated_consistent_provenance_passes
#print axioms r19_repair1_a11_a15_refused
#print axioms r20_repair2_roots2_5_refused
#print axioms t6_diverse4_regime_total_and_corners
#print axioms r21_diverse4_old_corner_refused
#print axioms r22_diverse4_point_rate_cap_flips_c5_c6
#print axioms r23_diverse4_fabricated_provenance_still_passes
#print axioms t7_diverse5_fast_path_contract
#print axioms r24_diverse5_fast_path_offender_refused
#print axioms r25_diverse5_no_offender_over_cap_refused
#print axioms r26_diverse5_fabricated_provenance_still_passes

end BranchValidity
