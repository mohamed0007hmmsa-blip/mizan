//! Branch-validity leg of headline issuance (Track C, 2026-12-28).
//!
//! **The hole this closes.** A [`crate::headline::HeadlinePermit`]
//! used to mint on the anti-cheat / memorization gate alone. No
//! leg asked which capability component a branch claims to
//! measure, which named confound could explain its score, or
//! whether removing part of the input (partial ablation) was ever
//! measured. A branch passing anti-cheat tomorrow would have
//! minted a headline with zero construct-validity evidence.
//!
//! **What this leg requires.** For the requested branch, an entry
//! of the audited shipped registry [`CURRENT_VALIDITY`] (pointer
//! identity, same source binding as the anti-cheat registry: a
//! caller-constructed record mints nothing) whose status is
//! [`ValidityStatus::Measured`], with a declared component, at
//! least one named confound, and measured partial-ablation
//! evidence under the inherited bar: `n >= GATE_MIN_N` (200) and
//! ablation-attacker success `<= max(8%, chance + 2pp)`
//! (`CEILING_BAR_PCT` / `CHANCE_MARGIN_PP`, inherited, not
//! weakened). Diverse2 lock (2026-12-28) tightens what counts
//! as that evidence, without weakening the bar: (1) every named
//! confound carries its OWN ablation evidence (`n >= 200` each;
//! one shared evidence covering many confounds, a duplicate
//! measurement tuple, or evidence for an unnamed confound
//! refuses); (2) every `chance` value carries a source binding
//! ([`ChanceSource`]: answer-space derivation identifier, or a
//! measured random baseline with its seed range; a bare
//! self-declared chance refuses); (3) the one-sided
//! Clopper-Pearson upper bound
//! ([`crate::anticheat_gate::clopper_pearson_upper_pct`], the
//! existing product function) of attacker successes must be
//! `<= max(8%, chance + 2pp)`, not the point estimate alone --
//! a point estimate exactly at the bar now refuses, because its
//! upper bound is above the bar; (4) a semantic-review
//! attestation ([`SemanticReview`]) binds a reviewer id, distinct
//! from the declarant id, to the SHA-256 fingerprint
//! ([`validity_fingerprint`]) of exactly (branch, component,
//! confounds, evidence): missing, stale or mismatched
//! fingerprint refuses, and name syntax alone never measures.
//! The point-estimate comparison stays exact integer arithmetic
//! in basis points with no tolerance. Two red-repair guards
//! (2026-12-28, yellow C-repair2): declared `chance` is capped
//! at 48.00% ([`MAX_CHANCE_BP`], C-A16 -- the bar
//! `max(8%, chance + 2pp)` is then at most 50.00%, so a
//! majority-successful ablation attacker never passes), and
//! component/confound names must pass a closed Arabic/Latin
//! allowlist syntactic check with at least 3 letters (C-A14 --
//! an invisible or off-script name is not a declaration; this
//! is a syntactic check only, never proof the name has meaning
//! or is true, assumption A1). Restatement/duplicate comparison
//! uses a normalization key (case, Latin diacritic, every
//! allowlisted Arabic variant letter folded to its base, and
//! separators dropped so their position/insertion/deletion is
//! inert -- repair3, red C3-10 / blind C-REVIEW3), not `trim`.
//!
//! **Honest current state.** All 11 required branches are
//! [`ValidityStatus::Unmeasured`] with empty component /
//! confounds / evidence / review. Nothing is declared from our
//! side as if it were evidence. One real partial-ablation
//! measurement (spatial, local-greedy attacker, fresh seeds) is
//! pinned as a test below and reported in the diverse2 blue
//! EXECUTION report; it is one confound of one branch with no
//! semantic review, so the shipped registry stays `Unmeasured`
//! 11/11. Headline stays 0/11 PASS, 11/11 FAIL, refused;
//! sculpting 28/73 and the 12 conditions 0/12 are unchanged.
//!
//! **Repair1 (2026-12-28, red held-out H1-H3 + blind central
//! refutation).** H1: the same normalized `attacker_id` under
//! two different confounds refuses regardless of seed ranges
//! (disjoint/adjacent seeds no longer split one attacker into
//! two confounds' evidence). H2: a measured-baseline seed range
//! must be disjoint from EVERY evidence seed range in the
//! record, not only its own confound's. H3: CI work is bounded
//! -- at most [`MAX_CONFOUNDS`] confounds/evidence records, and
//! the Clopper-Pearson decision is the exact CDF-at-bar test
//! ([`binomial_cdf_le`], O(successes) simple steps, early exit
//! -- historical wording superseded by diverse5: the current
//! bound is the smaller tail, at most `floor(n/2)+1` terms)
//! instead of 80 bisection steps each summing successes+1
//! lgamma terms; the bar itself is unchanged and no epsilon
//! slack is added (a declared conservative guard refuses
//! borderline CDF values, tightening only).
//!
//! **Repair2 (2026-12-28, red REATTACK2 \u00a72.1-\u00a72.3).** (2.1) Two
//! measured-baseline seed ranges in one record must also be
//! disjoint from EACH OTHER (overlapping-but-distinct and
//! identically shared baselines refuse; touching passes);
//! a baseline overlapping ANOTHER branch's evidence or a prior
//! run's seeds is unchecked by construction (the leg sees one
//! record) and is a process/provenance residual, declared here.
//! (2.2) Declaration names and source identifiers are length
//! capped ([`MAX_DECLARATION_NAME_LEN`] /
//! [`MAX_SOURCE_IDENTIFIER_LEN`] bytes, checked before any
//! normalization/fingerprint work) and normalized keys are
//! computed once per record and cached, so the work bound
//! below is true as written. (2.3) The confound/evidence-count
//! work bound refuses fast with verdict `Unknown` when the
//! record carries no evidence (nothing measured is not positive
//! evidence against) and `Fail` when it does; the cheap
//! source-binding/branch/status defects are named in the same
//! refusal instead of being masked by the bound.
//!
//! **Explicit assumptions (also in `rust/lean/BranchValidity.lean`).**
//! A1: a declared component name is a declaration, not evidence;
//! the ablation measurement is the evidence, and neither this
//! module nor the Lean model proves the name is true in reality.
//! A2: the partial-ablation attacker represents the *named*
//! confound only; a different real confound is a declared
//! residual this leg does not close. The semantic-review
//! attestation binds who reviewed exactly what (fingerprint);
//! it does not prove the reviewer actually understood it, ids
//! are self-declared and unauthenticated, and chance-source
//! parameters are arithmetic, not evidence: a fabricated
//! baseline recomputes perfectly and a derivation's answer-
//! space model may not match reality (red C6 residual).
//! Provenance lives in the measurement report + reproducible
//! command, not in this leg. A3: pointer-identity source
//! binding stops in-process record fabrication; editing the
//! audited registry in source is a reviewed change, exactly as
//! for the anti-cheat registry. A4: sufficiency of the inherited
//! 8% / n>=200 bar for construct validity is an assumption
//! needing two real model families, not proven here.
//! A8 (attacker-alias residual, red R1 + blind central
//! refutation): attacker distinctness in this leg is normalized
//! STRING distinctness only. The record carries no attacker
//! definition or measurement provenance, so one measurement
//! relabelled under two confounds with two different
//! `attacker_id` strings (an alias) passes every coded
//! predicate here; "shared evidence refuses" is therefore true
//! only for the same normalized attacker id (H1), never as a
//! claim that distinct measurements are proven. A derivation
//! identifier that is syntax only (red R3) is likewise a
//! reviewer-asserted residual; baseline ranges overlapping
//! across records/runs are the cross-record residual declared
//! under repair2 (2.1) above. Closing A8 needs provenance
//! binding (attacker code/measurement identity) in a new lock,
//! not another string check.
//!
//! **Diverse3 (2026-12-28, yellow lock).** (1) Verdict
//! semantics are a single path-independent table on the CLAIM
//! as presented: zero defects passes; `Measured` with >=1
//! defect of any class is `Fail` (a Measured claim its own
//! record contradicts is positive evidence against the claim,
//! including source-binding/branch mismatch alone -- Fail is
//! never by itself a measured confound success; the reasons
//! name the defect); `Unmeasured`/`DeclaredOnly` with >=1
//! defect is `Unknown` whatever the evidence contains, with
//! over-bar defects still named. Shipped `Unmeasured` 11/11
//! stays `Unknown` per leg; the headline aggregate stays
//! pass 0/11, fail 11/11, refused -- never conflated. Verdict
//! depends only on (status, defects-empty), so adding a 33rd
//! confound, an overlong name, or removing evidence never
//! flips Fail<->Unknown at fixed status. CI reasons label the
//! early-exit partial binomial CDF sum as partial (full CDF
//! >= partial; superseded by diverse5 universal labelling:
//! direct-partial / reflected-full, below), and
//! guard-band refusals are worded as guard
//! refusals, never as an exact CDF above 5%. No silent reason
//! masking: baseline disjointness is checked whenever the
//! baseline seed range is well-formed, fingerprint staleness
//! whenever a review is present, and fast work/length-bound
//! refusals name the bound, every cheap defect, and an
//! explicit further-checks-not-evaluated reason. Sole declared
//! exception: a CI reason is required only when the point
//! estimate is at or below the bar (the point-above-bar reason
//! already decides). (2) Provenance-bound evidence: every
//! ablation evidence and every measured-random-baseline chance
//! source carries [`RunProvenance`] (runner pairwise distinct
//! from declarant/reviewer, attacker code fingerprint -- the
//! same fingerprint under two confounds refuses regardless of
//! attacker-id strings, closing the honest-fingerprint alias
//! case of A8 -- generator/scorer ids, pre-registration hash,
//! per-seed outcomes hash, code fingerprint, and a run digest
//! recomputed by this leg over all of it; the same run digest
//! under two confounds refuses, and a baseline digest must
//! differ from every ablation digest). The derivation
//! identifier must equal the canonical
//! `answer-space:{options}x{choices}` recomputed from its
//! parameters. Cross-record/prior-run seed overlap is a
//! process bar (pre-registration lists every seed range and
//! asserts disjointness; this leg sees one record and does
//! not check it). Honest limit: without an external anchor
//! this is SELF-ATTESTED provenance. It proves internal
//! consistency, alias-resistance under honest fingerprints,
//! and exact rerunnability from seeds+code fingerprint; it
//! does NOT prove the run happened, who the runner/reviewer
//! is, or that pre-registration preceded the run (hashes can
//! be fabricated/backdated by the declarant). An external
//! anchor is a pending Mohamed decision; no key generation,
//! signing, or external service this round. The shipped
//! registry therefore stays `Unmeasured` 11/11 regardless; a
//! provenance-complete record may pass only in a test
//! registry, labelled fixture/self-attested, never as proven
//! measurement without that scope on the same line. A8 is
//! narrowed to the dishonest-fingerprint residual: a declarant
//! inventing distinct fingerprints for one aliased attacker
//! still passes every coded predicate (see Lean refutation).
//!
//! **Diverse3 repair1 (2026-12-29, red held-out A11-A15 +
//! blind narrow findings).** Honest-field channels closed:
//! a measured baseline whose attacker code fingerprint equals
//! ANY ablation's refuses (the baseline is not the ablation
//! attacker itself, A12); baseline generator id/params and
//! scorer id must equal its own ablation's, so chance is
//! comparable (same task distribution + success predicate,
//! A13); an identical `outcomes_hash` across any two runs
//! (ablation-ablation A11, baseline-ablation A14,
//! baseline-baseline A15) refuses whenever (seed range, n,
//! successes) differ -- an honest per-seed outcomes record
//! contains the seed, so that combination is impossible
//! barring a hash collision. Identical outcomes hash with
//! identical (seed range, n, successes) is NOT refused by
//! this check (two attackers can honestly share an outcome
//! record, e.g. both 0 successes on the same seeds; other
//! checks -- baseline disjointness, alias -- still apply).
//! First-only reason masking closed for duplicate confounds
//! and baseline overlaps (every instance named). CI reasons
//! print CDF percentages to 8 decimals so a guard-band /
//! just-above-5% value never rounds to the threshold as
//! printed. M4/M5 harness chance is the honest pool-match
//! derivation (1/26 = 384bp, 1/32 = 312bp floor), not the
//! uniform-cell-guessing 0bp; bar floor 800bp is unchanged,
//! so M1-M6 leg outcomes/successes are unaffected (declared
//! in blue EXECUTION; measurement not rerun for this repair).
//!
//! **Diverse3 repair2 (2026-12-29, red re-attack roots 1-5).**
//! (Root 2) `code_fingerprint` and `pre_registration_hash`
//! must be IDENTICAL across every run in the record -- every
//! ablation and every measured baseline -- so chance cannot
//! come from another executed-code version or another
//! pre-registration (selection across pre-registrations)
//! while the generator/scorer strings match. (Root 3) The
//! identical-`outcomes_hash` honest guard now applies only
//! when (seed range, n, successes) AND generator id, generator
//! params, and scorer id are all equal; identical outcomes
//! claimed for two different task distributions or success
//! predicates refuse at any success count. (Root 4) Two
//! measured baselines sharing an attacker code fingerprint
//! refuse, whatever their outcomes hashes or seed ranges: one
//! baseline attacker cannot set chance for every confound.
//! (Root 5) Measured-baseline chance is no longer the point
//! estimate: `chance_bp` is the floor in basis points of the
//! one-sided 95% Clopper-Pearson LOWER bound of the baseline
//! rate, so a lucky or seed-shopped small baseline cannot
//! loosen the bar beyond what its own sampling uncertainty
//! justifies (80/200 point 4000bp -> chance 3419bp, bar
//! 3619bp; 96/200 point 4800bp -> chance 4199bp, bar 4399bp;
//! the inflated point estimate itself no longer recomputes).
//! (Root 1, explicit scope cut) Alias-resistance and baseline
//! comparability in this leg are EXACT STRING/HASH EQUALITY
//! ONLY. This leg does not prove semantic independence of
//! two attackers, does not prove a baseline attacker is
//! random, and does not prove equal generator/scorer strings
//! denote equal distributions: a wrapper/comment-mutated copy
//! of the ablation attacker, or a distinct strong solver
//! declared as the random baseline, passes every coded
//! predicate here if its honestly-computed fingerprint
//! differs from every ablation's and the shared-field checks
//! above hold. Baseline randomness and semantic independence
//! are self-attested residuals (assumptions A8/A9), named in
//! [`VALIDITY_BAR_VERSION`] so no attestation can silently
//! claim more; closing them needs a registered
//! random-attacker definition or an external anchor, a
//! yellow/Mohamed decision, not another string check. The
//! cheap guards that are feasible in-code are the ones above:
//! baseline code differs from every ablation and every other
//! baseline, and code/pre-registration/generator/scorer are
//! shared exactly across the record.
//!
//! **Diverse4 (2026-12-29, yellow lock; new root after the
//! diverse3 chance-computation root was killed).** The killed
//! root -- downward probability recurrence from
//! `exp(log pmf at k-1)` with a Hoeffding bracket deciding the
//! search -- collapsed to 0bp at extreme k/n (starting term
//! underflowed to 0, the predicate read false; red C23/C23c:
//! baseline 999999/1000000 or 1000000/1000000 declared 0bp
//! passed). It is replaced, not patched: measured-baseline
//! chance is computed in log-space (log-sum-exp over log pmf
//! terms, [`log_binomial_tail_le`]) with binomial symmetry
//! reflection for the upper regime, total over every
//! `(n, successes)` with `200 <= n <= MAX_EVIDENCE_N` and every
//! probed bp in `[0, 10000]` including p=0 and p=1 (regime
//! table on [`baseline_chance_lower95_bp`]). A Hoeffding width
//! remains only as non-load-bearing search narrowing whose
//! lower invariant is verified by the new predicate, with
//! fallback lo=0; it never decides correctness. Literature
//! line: TAKE log-sum-exp + symmetry reflection (exact
//! identity, small reflected tail); LEAVE incomplete-beta
//! continued fraction (new unproven iteration surface at
//! a,b up to 1e6, no crate may be added) and LEAVE
//! Hoeffding-bracket-as-correctness (killed root). Explicit
//! bar change (tightens, never loosens): a measured baseline
//! whose POINT rate exceeds the 4800bp cap refuses in exact
//! u128 arithmetic (`successes*10000 > 4800*n`; exactly
//! 4800bp allowed), regardless of declared/recomputed chance
//! -- defense-in-depth independent of the CDF computation, so
//! no numeric corner can reopen the cap. This flips the
//! diverse3 declared residuals C5 (108/200, point 5400bp) and
//! C6 (4883/10000, point 4883bp) from PASS to REFUSE; honest
//! point-exactly-4800bp controls still pass, and
//! derivation-sourced chance (no point rate) is unchanged.
//!
//! **Diverse5 (2026-12-29, yellow lock).** (1) Bounded
//! fast-path point-rate naming
//! (bounded-fast-path-point-summary): both fast paths
//! (>32 confounds/evidence, or any overlong field at <=32
//! shape) run a point scan over ALL evidence in order
//! (no truncation at 32) and, iff at least one measured
//! baseline is well-formed (n in [200, 1,000,000],
//! successes <= n) with point rate above the 4800bp cap in
//! exact u128 arithmetic, add exactly ONE summary reason
//! with the exact offender count and the first offender by
//! evidence order (index + integers only, no supplied
//! string formatted); offenders beyond the first are
//! counted, not individually named, and individual
//! per-offender point reasons on a fast path are always 0.
//! Exactly 4800bp is not an offender; ill-formed,
//! derivation-sourced and bare chance never are; seed-range
//! mismatch, missing provenance, non-recomputing or
//! over-cap declared chance do not remove an offender.
//! The bound, overlong, cheap and
//! further-checks-not-evaluated reasons are retained.
//! Claim scope (inseparable): point-rate naming is an
//! individual reason per offender on the normal path plus
//! one count+first-offender summary on either fast path;
//! "every applicable reason named on all paths" remains
//! forbidden (other checks are still not evaluated on fast
//! paths). No verdict changes: fast-path records already
//! refused. (2) Reflected-branch CI wording
//! (reflected-full-cdf-wording): direct regime
//! (successes*2 <= n) keeps partial-sum labelling;
//! reflected regime (successes*2 > n) reports the computed
//! binomial CDF as the full CDF by symmetry reflection,
//! not a partial sum; guard-band wording in both regimes
//! asserts no "> 5.00%" fact and carries no partial label.
//! Values and verdicts unchanged. (3) Corrected work
//! formula (corrected-work-formula): the audited normal-path
//! bound is 36 CDF/logC units per evidence (see
//! [`MAX_CONFOUNDS`]), bounding CDF/logC steps only, with
//! fast-path work and the carried overlong reason-scaling
//! debt stated in the same place. Headline stays pass
//! 0/11, fail 11/11, refused; shipped registry stays
//! `Unmeasured` 11/11; no leg closure is claimed.
//!
//! Registration debt (declared, not this round): this module and
//! `BranchValidity.lean` are not yet registered in proof-map /
//! lean INDEX; that is the Atlas/coordinator owner's follow-up,
//! and no proof-map-green claim is made here.

use crate::anticheat_gate::{Verdict, GATE_MIN_N, REQUIRED_BRANCHES};
use crate::headline::HeadlineRefusal;

/// Ceiling bar in basis points: `CEILING_BAR_PCT` = 8.00%.
const CEILING_BAR_BP: u32 = 800;
/// Chance margin in basis points: `CHANCE_MARGIN_PP` = 2.00pp.
const CHANCE_MARGIN_BP: u32 = 200;
/// 100.00% in basis points; a chance above this is invalid.
const FULL_BP: u32 = 10_000;
/// Declared-chance cap in basis points: 48.00% (red C-A16,
/// yellow C-repair2 decision 1). Justification: `chance` is
/// self-declared in the audited registry with no source field,
/// so an uncapped declaration trivializes the bar
/// (`chance = 98%` made the bar 100% and a 200/200 ablation
/// attacker passed). The previous 50.00% cap still licensed a
/// majority attacker at the boundary (bar 52%, 104/200 passed),
/// contradicting its own justification. At 48.00% the inherited
/// bar `max(8%, chance + 2pp)` is at most 50.00% exactly:
/// exactly half passes the leg, a majority (>50%) never does.
/// A branch whose true chance is above 48% must be redesigned
/// (larger answer space), not declared past the leg. Declared
/// residual: since diverse2, `chance` must additionally carry
/// a recomputable source per confound ([`ChanceSource`]); the
/// cap still stops bar inflation above 50% after sourcing, and
/// neither cap nor source certifies that the derivation's
/// answer-space model matches reality.
pub const MAX_CHANCE_BP: u32 = 4_800;

/// True iff `c` is an allowed declaration-name letter: Latin
/// `A-Z a-z`, U+00C0..=U+00FF except multiplication/division
/// signs, U+0100..=U+017F, Arabic U+0621..=U+064A except
/// tatweel U+0640, and U+066E..=U+06D3 except U+0670 (yellow
/// C-repair2 decision 2, closed allowlist, no new dependency).
/// Every other script or character class -- combining marks,
/// format/zero-width, private use, tags, braille, emoji,
/// fullwidth, Cyrillic/Greek/Hebrew/Hangul -- is refused. A new
/// script requires a new yellow lock, never a silent widening.
fn is_allowed_name_letter(c: char) -> bool {
    matches!(c,
        'A'..='Z'
        | 'a'..='z'
        | '\u{00c0}'..='\u{00ff}'
        | '\u{0100}'..='\u{017f}'
        | '\u{0621}'..='\u{064a}'
        | '\u{066e}'..='\u{06d3}')
        && !matches!(c, '\u{00d7}' | '\u{00f7}' | '\u{0640}' | '\u{0670}')
}

/// Syntactic declaration-name check (red C-A14, yellow
/// C-repair2 decision 2): at least 3 allowed letters, ASCII
/// digits allowed, and single separators (space, `-`, `_`)
/// only between letters/digits -- never first, last, or
/// repeated. This is a syntactic allowlist check only: a
/// meaningless 3-letter name passes it, and it proves neither
/// meaning nor truth (assumption A1).
fn is_valid_declaration_name(s: &str) -> bool {
    let mut letters = 0usize;
    // A separator is allowed only after a letter/digit, which
    // also forbids a leading separator and an empty name.
    let mut after_alnum = false;
    for c in s.chars() {
        if is_allowed_name_letter(c) {
            letters += 1;
            after_alnum = true;
        } else if c.is_ascii_digit() {
            after_alnum = true;
        } else if matches!(c, ' ' | '-' | '_') {
            if !after_alnum {
                return false;
            }
            after_alnum = false;
        } else {
            return false;
        }
    }
    letters >= 3 && after_alnum
}

/// Fold one name character into the normalization key:
/// lowercase, Latin diacritics to their base letter
/// (`\u{e9}` -> `e`, `\u{df}` -> `ss`, `\u{e6}` -> `ae`,
/// `\u{153}` -> `oe`), and EVERY allowlisted Arabic letter to
/// one canonical base letter (red C3-10 / blind C-REVIEW3,
/// repair3): alef family incl. alef maksura -> \u{627},
/// teh marbuta and heh variants -> \u{647}, waw variants ->
/// \u{648}, yeh variants (Farsi/Urdu forms) -> \u{64a}, kaf
/// variants (keheh/gaf/...) -> \u{643}, and likewise every
/// dotted/ringed variant in U+066E..=U+06D3 to its skeleton
/// base. The fold is deliberately coarse: distinct
/// Persian/Urdu phonemes sharing a skeleton (e.g. peh/beh,
/// gaf/kaf) are the same declaration name here, so an honest
/// declarant must pick names differing beyond a variant --
/// a variant spelling can never mint a "new" confound.
fn fold_name_char(c: char, out: &mut String) {
    let folded: &str = match c {
        '\u{c0}'..='\u{c5}' | '\u{e0}'..='\u{e5}' | '\u{100}'..='\u{105}' => "a",
        '\u{c6}' | '\u{e6}' => "ae",
        '\u{c7}' | '\u{e7}' | '\u{106}'..='\u{10d}' => "c",
        '\u{d0}' | '\u{f0}' | '\u{10e}'..='\u{111}' => "d",
        '\u{c8}'..='\u{cb}' | '\u{e8}'..='\u{eb}' | '\u{112}'..='\u{11b}' => "e",
        '\u{11c}'..='\u{123}' => "g",
        '\u{124}'..='\u{127}' => "h",
        '\u{cc}'..='\u{cf}' | '\u{ec}'..='\u{ef}' | '\u{128}'..='\u{131}' => "i",
        '\u{132}' | '\u{133}' => "ij",
        '\u{134}' | '\u{135}' => "j",
        '\u{136}'..='\u{138}' => "k",
        '\u{139}'..='\u{142}' => "l",
        '\u{d1}' | '\u{f1}' | '\u{143}'..='\u{14b}' => "n",
        '\u{d2}'..='\u{d6}' | '\u{f2}'..='\u{f6}' | '\u{d8}' | '\u{f8}' | '\u{14c}'..='\u{151}' => {
            "o"
        }
        '\u{152}' | '\u{153}' => "oe",
        '\u{154}'..='\u{159}' => "r",
        '\u{15a}'..='\u{161}' | '\u{17f}' => "s",
        '\u{df}' => "ss",
        '\u{162}'..='\u{167}' => "t",
        '\u{de}' | '\u{fe}' => "th",
        '\u{d9}'..='\u{dc}' | '\u{f9}'..='\u{fc}' | '\u{168}'..='\u{173}' => "u",
        '\u{174}' | '\u{175}' => "w",
        '\u{dd}' | '\u{fd}' | '\u{ff}' | '\u{176}'..='\u{178}' => "y",
        '\u{179}'..='\u{17e}' => "z",
        // Arabic: every allowlisted letter -> canonical base.
        '\u{674}' => "\u{621}", // high hamza -> hamza
        '\u{622}' | '\u{623}' | '\u{625}' | '\u{649}' | '\u{671}'..='\u{673}' | '\u{675}' => {
            "\u{627}"
        } // alef family incl. alef maksura -> alef
        '\u{66e}' | '\u{67b}' | '\u{67e}' | '\u{680}' => "\u{628}", // beh variants
        '\u{629}' | '\u{6be}' | '\u{6c0}'..='\u{6c3}' => "\u{647}", // teh marbuta/heh -> heh
        '\u{679}' | '\u{67a}' | '\u{67c}' | '\u{67d}' | '\u{67f}' => "\u{62a}", // teh variants
        '\u{686}' | '\u{687}' | '\u{698}' | '\u{6bf}' => "\u{62c}", // jeem variants
        '\u{681}'..='\u{685}' => "\u{62d}", // hah variants
        '\u{688}'..='\u{690}' => "\u{62f}", // dal variants
        '\u{691}'..='\u{697}' | '\u{699}' => "\u{631}", // reh variants
        '\u{69a}'..='\u{69c}' => "\u{633}", // seen variants
        '\u{69d}' | '\u{69e}' => "\u{635}", // sad variants
        '\u{69f}' => "\u{637}", // tah variant
        '\u{6a0}' => "\u{639}", // ain variant
        '\u{6a1}'..='\u{6a6}' => "\u{641}", // feh variants
        '\u{66f}' | '\u{6a7}' | '\u{6a8}' => "\u{642}", // qaf variants
        '\u{63b}' | '\u{63c}' | '\u{6a9}'..='\u{6b4}' => "\u{643}", // kaf variants
        '\u{6b5}'..='\u{6b8}' => "\u{644}", // lam variants
        '\u{6b9}'..='\u{6bd}' => "\u{646}", // noon variants
        '\u{624}' | '\u{676}' | '\u{677}' | '\u{6c4}'..='\u{6cb}' | '\u{6cf}' => "\u{648}",
        // waw variants
        '\u{626}'
        | '\u{63d}'..='\u{63f}'
        | '\u{678}'
        | '\u{6cc}'..='\u{6ce}'
        | '\u{6d0}'..='\u{6d3}' => "\u{64a}", // yeh variants
        _ => {
            out.extend(c.to_lowercase());
            return;
        }
    };
    out.push_str(folded);
}

/// Normalization key for restatement/duplicate comparison
/// (yellow C-repair2 decision 2, repair3 red C3-10): case,
/// diacritic and Arabic folding via [`fold_name_char`], and
/// separators dropped entirely -- the key is insensitive to
/// separator kind, position, insertion and deletion, so
/// `plan-ning`, `partial read` and `partialread` are the same
/// name as `planning` / each other, never a new confound.
fn normalized_name_key(s: &str) -> String {
    let mut key = String::new();
    for c in s.chars() {
        if matches!(c, ' ' | '-' | '_') {
            continue;
        }
        fold_name_char(c, &mut key);
    }
    key
}

/// How far a branch's construct-validity evidence has got.
/// Declaration is not evidence: only `Measured` can pass.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValidityStatus {
    /// No component/confound/ablation evidence measured.
    Unmeasured,
    /// Component/confounds declared, ablation not measured.
    DeclaredOnly,
    /// Ablation measured; still must clear the bar below.
    Measured,
}

impl ValidityStatus {
    /// Stable name for refusal reasons.
    pub fn name(&self) -> &'static str {
        match self {
            ValidityStatus::Unmeasured => "Unmeasured",
            ValidityStatus::DeclaredOnly => "DeclaredOnly",
            ValidityStatus::Measured => "Measured",
        }
    }
}

/// Bar version bound into every review fingerprint (yellow
/// AUDIT T8): changing any bar constant changes every
/// fingerprint, so an attestation made under an old bar is
/// stale under a new one.
pub const VALIDITY_BAR_VERSION: &str = "diverse5-20261229:verdict-table=status-x-defects-empty;provenance=self-attested-run-provenance+leg-recomputed-run-digest;canonical-identifier=answer-space:{options}x{choices};bar=max(800bp,chance+200bp);cap=4800bp;min_n=200;max_n=1000000;max_confounds=32;max_name_len=128;max_identifier_len=128;ci=clopper-pearson-upper95-cdf-at-bar-direct-partial/reflected-full-labelled;same-attacker-or-code-fingerprint-or-run-digest-across-confounds-refuses;baseline-disjoint-all-evidence-and-baselines;repair1=baseline-code+generator-scorer+outcomes-reuse;repair2=shared-code-fingerprint+pre-registration-across-all-runs+outcomes-guard-needs-generator-scorer+baseline-baseline-code-refuses+baseline-chance=cp-lower95-floor-bp;diverse4=baseline-chance=log-space-log-sum-exp+symmetry-total-regime+point-rate-cap-4800bp-exact-u128;diverse5=bounded-fast-path-point-summary+reflected-full-cdf-wording+corrected-work-formula-36-units;scope=exact-string-equality-only-no-semantic-independence-or-baseline-randomness-proof";

/// Where a `chance` value came from (diverse2 bar 2, yellow
/// AUDIT T6). Closed kinds only, and the chance value must
/// RECOMPUTE from the carried parameters -- an opaque
/// identifier string alone is name syntax again and refuses.
/// Rounding is floor in both kinds, so rounding never raises
/// the bar.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChanceSource {
    /// Answer-space derivation: `independent_choices`
    /// independent choices of `options_per_choice` options each
    /// (a single choice from a space of size S is
    /// `options_per_choice = S, independent_choices = 1`).
    /// Recomputed chance_bp = floor(10000 /
    /// options_per_choice^independent_choices). `identifier`
    /// must equal the canonical string recomputed from the
    /// parameters, exactly
    /// `answer-space:{options_per_choice}x{independent_choices}`
    /// (diverse3: derived, not asserted; any other identifier
    /// refuses). The parameters bind chance.
    AnswerSpaceDerivation {
        /// Traceable derivation name (syntax-checked).
        identifier: &'static str,
        /// Options per independent choice.
        options_per_choice: u64,
        /// Number of independent choices.
        independent_choices: u64,
    },
    /// Measured random baseline: its own `successes`/`n` over
    /// the seed range `[seed_start, seed_end_exclusive)`, whose
    /// length must equal `n`. Recomputed chance_bp = floor in
    /// basis points of the one-sided 95% Clopper-Pearson LOWER
    /// bound of the baseline rate (repair2 root 5), never the
    /// point estimate: an inflated small baseline cannot
    /// loosen the bar. A point rate above the 4800bp cap
    /// refuses outright (diverse4 point-rate cap guard).
    /// Randomness of the baseline attacker
    /// itself is self-attested only (root 1 scope cut, module
    /// header).
    MeasuredRandomBaseline {
        /// Baseline tasks run.
        n: u64,
        /// Baseline successes.
        successes: u64,
        /// Baseline seed range start (inclusive).
        seed_start: u64,
        /// Baseline seed range end (exclusive); length = `n`.
        seed_end_exclusive: u64,
        /// Self-attested run provenance for the baseline run
        /// (diverse3); `None` refuses in the leg.
        provenance: Option<RunProvenance>,
    },
}

impl ChanceSource {
    /// Stable kind name for refusal reasons / fingerprints.
    pub fn kind_name(&self) -> &'static str {
        match self {
            ChanceSource::AnswerSpaceDerivation { .. } => "answer-space-derivation",
            ChanceSource::MeasuredRandomBaseline { .. } => "measured-random-baseline",
        }
    }
}

/// Sanity bound on evidence/baseline `n` (red C3): above this
/// the leg refuses fast instead of letting the exact CI /
/// baseline-chance computation hang the headline path.
/// Tightening only; a larger honest measurement needs a new
/// lock.
pub const MAX_EVIDENCE_N: u64 = 1_000_000;

/// Bound on confounds (and evidence records) per record (red
/// held-out H3): confound count was uncapped, so CI cost
/// multiplied without bound. Diverse5 corrected work formula
/// (audited call sites in `validity_leg_on`, per evidence
/// entry on the normal path, worst case): ablation CDF
/// 2 units (1 tail + 1 `log C`) + baseline chance recompute
/// 17 units (at most 16 predicate tails + 1 shared `log C`)
/// + baseline run-digest recompute of the same chance
/// another 17 units when baseline provenance is present
/// = `2 + 17 + 17 = 36` units, each unit at most
/// `floor(MAX_EVIDENCE_N/2)+1` steps (each tail at most
/// `floor(n/2)+1` terms by the smaller-tail bound, each
/// `log C` at most `floor(n/2)` terms; early exits make
/// typical records far cheaper). A whole normal record
/// therefore costs at most
/// `MAX_CONFOUNDS * 36 * (floor(MAX_EVIDENCE_N/2)+1)`
/// CDF/logC steps. Sub-cases with fewer units: derivation
/// source has no baseline units; no baseline provenance has
/// no digest units; CI is not evaluated (no ablation units)
/// when the point estimate is above the bar or `n` is
/// invalid (`n = 0`, `n > MAX_EVIDENCE_N`, or
/// successes > n); a `successes = 0` baseline evaluates no
/// tail/`log C` in either recompute; ill-formed baseline
/// parameters recompute to `None` before any tail/`log C`.
/// This formula bounds CDF/logC steps only, not total leg
/// work: name normalization (keys computed once per record
/// and cached, at most `MAX_DECLARATION_NAME_LEN` bytes per
/// name on the normal path), pairwise/quadratic pair checks
/// and pair reasons (496 unordered pairs at 32, several
/// pairwise checks), provenance/digest/fingerprint hashing,
/// and reason formatting are outside it. Fast paths
/// (>32 confounds/evidence, or any overlong field) do
/// zero CDF/logC work: the diverse5 point-rate scan is
/// O(evidence.len()) integer comparisons with at most 1
/// added summary reason and no per-offender allocation or
/// formatting (linear in supplied evidence, declared:
/// exact counting requires looking at every entry), and
/// the overlong scan is `.len()`-only per field. Carried
/// debt, unchanged and quantified: overlong-field reasons
/// are per-field, so in the >32 shape the total reason
/// count still scales with supplied fields (100,000
/// confounds class); the point summary does not fix that,
/// and no total-reason bound and no total-work bound is
/// claimed. Together with the name/identifier length caps
/// below (red REATTACK2 2.2) the leg refuses fast above
/// any cap. Tightening only; a branch honestly declaring
/// more confounds, or longer names, needs a new lock.
pub const MAX_CONFOUNDS: usize = 32;

/// Bound on every declaration name in a record, in BYTES
/// (red REATTACK2 2.2): branch, component, declarant,
/// confounds, evidence confound/attacker ids, reviewer id.
/// Checked by `.len()` before any normalization, fingerprint
/// hashing, or reason formatting of the name, so an overlong
/// name refuses fast however long it is. 128 bytes is far
/// above every honest name here (Arabic letters are 2 bytes,
/// so 64 Arabic letters still fit). Tightening only.
pub const MAX_DECLARATION_NAME_LEN: usize = 128;

/// Bound on a chance-source derivation identifier, in bytes
/// (red REATTACK2 2.2), same fast-refusal role as
/// [`MAX_DECLARATION_NAME_LEN`]. Tightening only.
pub const MAX_SOURCE_IDENTIFIER_LEN: usize = 128;

/// `log C(n, k)` by Kahan summation over `min(k, n-k)` terms
/// (logC is symmetric; diverse4 lock §1: no O(k) coefficient
/// with k near n). Shared by every CDF evaluation at the same
/// `(k, n)` (the baseline lower-bound search evaluates up to
/// 16 values of `p` at one `(k, n)`).
fn log_binom_coeff(k: u64, n: u64) -> f64 {
    let m = k.min(n - k);
    let mut log_c = 0.0f64;
    let mut comp = 0.0f64;
    for i in 1..=m {
        let term = ((n - m + i) as f64 / i as f64).ln();
        let y = term - comp;
        let t = log_c + y;
        comp = (t - log_c) - y;
        log_c = t;
    }
    log_c
}

/// Log-space binomial tail `log P(X <= k)`, `X ~ Bin(n, p)`,
/// by log-sum-exp over log pmf terms (diverse4 new root).
/// Assumes `k < n`, `0 < p < 1`, `n <= MAX_EVIDENCE_N`, and
/// `log_c = log C(n, k)`; callers choose the smaller tail
/// (direct `k <= n/2`, or the reflected tail), so terms
/// evaluated are at most `floor(n/2) + 1`.
///
/// Method: anchor at `log P(X = k)` (never exponentiated, so
/// an astronomically small starting term cannot underflow
/// into a false predicate -- the killed diverse3 root), then
/// downward log recurrence
/// `log P(X = i-1) = log P(X = i) + ln(i/(n-i+1)) + ln((1-p)/p)`
/// with Kahan compensation, accumulating a log-sum-exp
/// (running maximum + Kahan-summed scaled terms). Early exit:
/// once the partial sum (a subset of positive terms, so a
/// lower bound on the full tail) exceeds `stop_log`, its log
/// is returned immediately; callers that need a decision
/// against `stop_log` therefore never read a partial as the
/// full tail in the wrong direction. Negligible-term break:
/// once a term is 80 log-units below the running maximum and
/// terms are decreasing downward (downward ratios decrease
/// as `i` decreases), the remaining tail is below
/// `e^-80 / (1 - ratio)` relative to the maximum term --
/// negligible against the 1e-7 relative guard at every
/// `n <= MAX_EVIDENCE_N` -- and the accumulated log-sum is
/// returned as the full tail.
fn log_binomial_tail_le(k: u64, n: u64, p: f64, stop_log: f64, log_c: f64) -> f64 {
    let log_p = p.ln();
    let log_q = (-p).ln_1p();
    let mut log_term = log_c + k as f64 * log_p + (n - k) as f64 * log_q;
    let mut term_comp = 0.0f64;
    let mut max_log = log_term;
    let mut scaled_sum = 1.0f64;
    let mut sum_comp = 0.0f64;
    let log_ratio_qp = log_q - log_p;
    let mut i = k;
    loop {
        let partial_log = max_log + scaled_sum.ln();
        if partial_log > stop_log || i == 0 {
            return partial_log;
        }
        // Downward ratio P(X = i-1) / P(X = i); ratios decrease
        // as i decreases, so ratio < 1 here bounds every
        // remaining step.
        let ratio = (i as f64 / (n - i + 1) as f64) * ((1.0 - p) / p);
        let delta = (i as f64 / (n - i + 1) as f64).ln() + log_ratio_qp;
        let y = delta - term_comp;
        let t = log_term + y;
        term_comp = (t - log_term) - y;
        log_term = t;
        i -= 1;
        if log_term > max_log {
            scaled_sum *= (max_log - log_term).exp();
            sum_comp = 0.0;
            max_log = log_term;
            scaled_sum += 1.0;
        } else {
            let term = (log_term - max_log).exp();
            let y = term - sum_comp;
            let t = scaled_sum + y;
            sum_comp = (t - scaled_sum) - y;
            scaled_sum = t;
        }
        if log_term < max_log - 80.0 && ratio < 1.0 {
            return max_log + scaled_sum.ln();
        }
    }
}

/// Exact binomial CDF `P(X <= k)` for `X ~ Bin(n, p)` in the
/// diverse4 total regime (log-space + symmetry), at most
/// `floor(n/2) + 1` tail terms per evaluation.
///
/// Why this decides the Clopper-Pearson bar: for `k < n` the
/// one-sided 95% CP upper `U` solves `P(X <= k | p = U) = 0.05`
/// and the CDF is strictly decreasing in `p`, so
/// `U <= bar` iff `P(X <= k | p = bar) <= 0.05`. The leg
/// tests the CDF at the bar directly; same bar, same 0.05
/// level, no epsilon weakening (the caller applies a
/// conservative guard refusing CDF values within a relative
/// 1e-7 of 0.05, tightening only).
///
/// Regime: `k >= n` or `p <= 0` gives 1; `p >= 1` (k < n)
/// gives 0. `k <= n/2` (direct regime, `k*2 <= n`):
/// log-space tail, early-exiting with the partial sum once
/// it exceeds `stop_above` (remaining terms positive, full
/// CDF >= partial -- direct partial-sum labelling).
/// `k > n/2` (reflected regime, `k*2 > n`): symmetry
/// `P(X <= k | p) = 1 - P(Y <= n-k-1 | 1-p)`, the reflected
/// tail (at most `floor(n/2)` terms) in log-space with no
/// early exit and the 1-minus-tail in stable `expm1` form;
/// this branch returns the full CDF by symmetry reflection,
/// not a partial sum (diverse5 wording). The ablation caller
/// (successes at bar p, point not above bar) is covered in
/// both regimes, including bar p above 0.50 when declared
/// chance is over cap.
fn binomial_cdf_le(k: u64, n: u64, p: f64, stop_above: f64) -> f64 {
    if k >= n || p <= 0.0 {
        return 1.0;
    }
    if p >= 1.0 {
        return 0.0;
    }
    if k * 2 <= n {
        let log_cdf = log_binomial_tail_le(k, n, p, stop_above.ln(), log_binom_coeff(k, n));
        log_cdf.exp().min(1.0)
    } else {
        let reflected_k = n - k - 1;
        let log_tail = log_binomial_tail_le(
            reflected_k,
            n,
            1.0 - p,
            f64::INFINITY,
            log_binom_coeff(reflected_k, n),
        );
        if log_tail >= 0.0 {
            0.0
        } else {
            (-log_tail.exp_m1()).clamp(0.0, 1.0)
        }
    }
}

/// One-sided 95% Clopper-Pearson LOWER bound of a measured
/// baseline rate, floored to basis points: the largest
/// integer bp in `[0, 10000]` with guarded
/// `P(X <= successes-1 | Bin(n, bp/10000)) >= 0.95*(1+1e-7)`.
/// The guard may only lower chance, never raise the bar.
/// Same 95% one-sided level as the ablation CI bar, per
/// confound, no joint claim.
///
/// Diverse4 total regime table (every `200 <= n <=
/// MAX_EVIDENCE_N`, every probed bp in `[0, 10000]`):
/// - `successes = 0`: chance 0bp exactly, no CDF evaluated.
/// - `successes = 1`: direct regime below (single tail term
///   `P(X = 0) = (1-p)^n` in log-space); at `n =
///   MAX_EVIDENCE_N` the result is 0bp (E12).
/// - `1 <= successes <= n/2`: direct tail `P(X <=
///   successes-1)` in log-space (log-sum-exp; at most
///   `successes <= n/2` terms).
/// - `successes > n/2`: symmetry `P(X <= successes-1 | p) =
///   1 - P(Y <= n-successes | 1-p)`, reflected tail in
///   log-space (at most `floor(n/2)+1` terms); the predicate
///   `1 - T >= threshold` is decided as `log T <=
///   log(1 - threshold)`, the stable log-space equivalent of
///   the `expm1` form, so a tail near 0 or 1 cannot round
///   the predicate the wrong way past the guard.
/// - `successes = n-1` at MAX: reflected tail has
///   `n-successes = 1`; `successes = n` at MAX: reflected
///   tail has `n-successes = 0`, CDF `= 1 - p^n` decided in
///   log-space (E21/E22). `successes = 0, 1, n-1, n` at MAX
///   are all pinned (E11/E12/E21/E22).
/// - Probed bp `= 0` satisfies (CDF 1); bp `= 10000` does not
///   (CDF 0 for successes >= 1); neither evaluates a log of
///   0. `log C(n, k)` uses `min(k, n-k)` terms, computed once
///   per baseline and shared across probed bp values.
///
/// Search: the true CDF is strictly decreasing in bp, so the
/// guarded predicate is monotone up to float error far below
/// the 1e-7 guard. Binary search invariant is verified, not
/// assumed from a bracket: `lo` is a bp the predicate itself
/// confirmed satisfying (a Hoeffding-width narrowing of the
/// point estimate is tried first as non-load-bearing search
/// narrowing only, with fallback `lo = 0`, which satisfies by
/// construction), and `hi` is `point_bp + 1` only after the
/// predicate confirms it does not satisfy, else the
/// out-of-range sentinel 10001. At most 16 predicate
/// evaluations per baseline (lo check + hi check + at most
/// 14 bisection steps over a range of at most 10001), each
/// at most `floor(n/2)+1` tail terms.
fn baseline_chance_lower95_bp(n: u64, successes: u64) -> u32 {
    if successes == 0 {
        return 0;
    }
    let threshold: f64 = 0.95 * (1.0 + 1e-7);
    let direct = successes * 2 <= n;
    let tail_k = if direct { successes - 1 } else { n - successes };
    let log_c = log_binom_coeff(tail_k, n);
    let satisfies = |bp: u32| -> bool {
        if bp == 0 {
            return true;
        }
        if bp >= FULL_BP {
            return false;
        }
        let p = bp as f64 / FULL_BP as f64;
        if direct {
            log_binomial_tail_le(tail_k, n, p, threshold.ln(), log_c) >= threshold.ln()
        } else {
            let log_limit = (1.0 - threshold).ln();
            log_binomial_tail_le(tail_k, n, 1.0 - p, log_limit, log_c) <= log_limit
        }
    };
    let point_bp = ((successes as u128 * FULL_BP as u128) / n as u128) as u32;
    // Non-load-bearing Hoeffding narrowing: at
    // p = point_rate - sqrt(3/(2n)) the CP lower bound is
    // expected above p, but correctness never relies on it --
    // the predicate verifies the candidate lo, else lo = 0.
    let hoeffding_bp = (FULL_BP as f64 * (3.0 / (2.0 * n as f64)).sqrt()).ceil() as u32 + 2;
    let bracket_lo = point_bp.saturating_sub(hoeffding_bp);
    let mut lo = if bracket_lo > 0 && satisfies(bracket_lo) {
        bracket_lo
    } else {
        0
    };
    let mut hi = point_bp + 1;
    if hi <= FULL_BP && satisfies(hi) {
        hi = FULL_BP + 1;
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if satisfies(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Recompute chance in basis points from its source, or `None`
/// if the source parameters are invalid (zero options/choices,
/// baseline `n` below `GATE_MIN_N`, successes above `n`, or a
/// seed range whose length is not exactly `n`). Floor rounding:
/// the recomputed value never exceeds the exact chance, so it
/// never raises the bar. For a measured baseline the exact
/// chance is the CP lower95 bound above, not the point
/// estimate (repair2 root 5).
pub fn recompute_chance_basis_points(source: &ChanceSource) -> Option<u32> {
    match *source {
        ChanceSource::AnswerSpaceDerivation {
            identifier,
            options_per_choice,
            independent_choices,
        } => {
            // Identifier must equal the canonical string
            // recomputed from the parameters (diverse3:
            // derived, not asserted); parameters bind chance.
            if identifier
                != canonical_derivation_identifier(options_per_choice, independent_choices)
                || options_per_choice == 0
                || independent_choices == 0
            {
                return None;
            }
            // Single-option space: chance is 100%, immediately
            // (red C3: never loop choices times multiplying by 1).
            if options_per_choice == 1 {
                return Some(FULL_BP);
            }
            // space = options^choices, capped above 10000 (any
            // larger space floors to 0bp anyway).
            let mut space: u128 = 1;
            for _ in 0..independent_choices {
                space = space.saturating_mul(options_per_choice as u128);
                if space > FULL_BP as u128 {
                    return Some(0);
                }
            }
            Some((FULL_BP as u128 / space) as u32)
        }
        ChanceSource::MeasuredRandomBaseline {
            n,
            successes,
            seed_start,
            seed_end_exclusive,
            provenance: _,
        } => {
            if n < GATE_MIN_N
                || n > MAX_EVIDENCE_N
                || successes > n
                || seed_end_exclusive.checked_sub(seed_start) != Some(n)
            {
                return None;
            }
            Some(baseline_chance_lower95_bp(n, successes))
        }
    }
}

/// Self-attested run provenance (diverse3, modelled on
/// in-toto/SLSA subject/materials/builder: subject = run
/// outputs via `outcomes_hash`, materials = code + seeds +
/// pre-registration, builder = `runner_id`). All fields are
/// length-capped and bound into [`validity_fingerprint`].
/// Honest limit (module header): internal consistency,
/// alias-resistance under honest fingerprints, and exact
/// rerunnability only -- not proof a run happened, of runner/
/// reviewer identity, or of pre-registration time order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunProvenance {
    /// Who ran the measurement; pairwise normalized-distinct
    /// from declarant and reviewer (all three pairs).
    pub runner_id: &'static str,
    /// 64-char lowercase hex SHA-256 of the attacker
    /// definition source as executed (product attacker: its
    /// defining function source text; test-defined attacker:
    /// its source text in the test file).
    pub attacker_code_fingerprint: &'static str,
    /// Canonical generator id (e.g. crate + function).
    pub generator_id: &'static str,
    /// Canonical generator parameters (family/size/options).
    pub generator_params: &'static str,
    /// Canonical scorer id naming scorer + success predicate.
    pub scorer_id: &'static str,
    /// 64-hex SHA-256 of the pre-registration file content as
    /// written before the run (self-attested time order).
    pub pre_registration_hash: &'static str,
    /// 64-hex SHA-256 of the canonical per-seed outcome
    /// record (seed, attacker success bit, ideal-control bit
    /// per seed, length-prefixed).
    pub outcomes_hash: &'static str,
    /// 64-hex SHA-256 over the executed-path file hashes
    /// (canonical length-prefixed list).
    pub code_fingerprint: &'static str,
    /// 64-hex run digest recomputed by the leg over the run's
    /// bound fields; the carried value must equal it.
    pub run_digest: &'static str,
}

/// Exactly 64 lowercase hex chars (a SHA-256 hex digest).
fn is_hex64(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Canonical provenance id/parameter string: 3..=128 bytes of
/// `[A-Za-z0-9 _\-:.=,;()]`. Syntax only, never truth.
fn is_valid_provenance_id(s: &str) -> bool {
    (3..=MAX_DECLARATION_NAME_LEN).contains(&s.len())
        && s.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b' ' | b'-' | b'_' | b':' | b'.' | b'=' | b',' | b';' | b'(' | b')'
                )
        })
}

/// Canonical derivation identifier recomputed from parameters
/// (diverse3): exactly `answer-space:{options}x{choices}`.
pub fn canonical_derivation_identifier(
    options_per_choice: u64,
    independent_choices: u64,
) -> String {
    format!("answer-space:{options_per_choice}x{independent_choices}")
}

fn push_field(buf: &mut Vec<u8>, bytes: &[u8]) {
    buf.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
    buf.extend_from_slice(bytes);
}
fn push_str(buf: &mut Vec<u8>, s: &str) {
    push_field(buf, s.as_bytes());
}
fn push_u64(buf: &mut Vec<u8>, v: u64) {
    push_field(buf, &v.to_be_bytes());
}
fn push_provenance(buf: &mut Vec<u8>, provenance: Option<RunProvenance>) {
    match provenance {
        None => push_str(buf, "provenance:none"),
        Some(p) => {
            push_str(buf, "provenance:some");
            for field in [
                p.runner_id,
                p.attacker_code_fingerprint,
                p.generator_id,
                p.generator_params,
                p.scorer_id,
                p.pre_registration_hash,
                p.outcomes_hash,
                p.code_fingerprint,
                p.run_digest,
            ] {
                push_str(buf, field);
            }
        }
    }
}

/// Recompute an ablation evidence run digest (diverse3):
/// SHA-256 over length-prefixed (bar version, branch,
/// confound, attacker id, attacker code fingerprint,
/// generator id+params, scorer id, seed range, n, successes,
/// chance value + source parameters incl. baseline run
/// digest, runner id, pre-registration hash, outcomes hash,
/// code fingerprint). `None` without provenance. The carried
/// `run_digest` field itself is the only excluded field.
pub fn recompute_run_digest(branch: &str, ev: &AblationEvidence) -> Option<String> {
    let p = ev.provenance?;
    let mut buf: Vec<u8> = Vec::new();
    push_str(&mut buf, "run-digest:ablation");
    push_str(&mut buf, VALIDITY_BAR_VERSION);
    push_str(&mut buf, branch);
    push_str(&mut buf, ev.confound);
    push_str(&mut buf, ev.attacker_id);
    push_str(&mut buf, p.attacker_code_fingerprint);
    push_str(&mut buf, p.generator_id);
    push_str(&mut buf, p.generator_params);
    push_str(&mut buf, p.scorer_id);
    push_u64(&mut buf, ev.seed_start);
    push_u64(&mut buf, ev.seed_end_exclusive);
    push_u64(&mut buf, ev.n);
    push_u64(&mut buf, ev.attacker_successes);
    push_u64(&mut buf, ev.chance_basis_points as u64);
    match ev.chance_source {
        None => push_str(&mut buf, "chance-source:none"),
        Some(ChanceSource::AnswerSpaceDerivation {
            identifier,
            options_per_choice,
            independent_choices,
        }) => {
            push_str(&mut buf, "chance-source:answer-space-derivation");
            push_str(&mut buf, identifier);
            push_u64(&mut buf, options_per_choice);
            push_u64(&mut buf, independent_choices);
        }
        Some(ChanceSource::MeasuredRandomBaseline {
            n,
            successes,
            seed_start,
            seed_end_exclusive,
            provenance,
        }) => {
            push_str(&mut buf, "chance-source:measured-random-baseline");
            push_u64(&mut buf, n);
            push_u64(&mut buf, successes);
            push_u64(&mut buf, seed_start);
            push_u64(&mut buf, seed_end_exclusive);
            push_str(
                &mut buf,
                provenance
                    .map(|bp| bp.run_digest)
                    .unwrap_or("provenance:none"),
            );
        }
    }
    push_str(&mut buf, p.runner_id);
    push_str(&mut buf, p.pre_registration_hash);
    push_str(&mut buf, p.outcomes_hash);
    push_str(&mut buf, p.code_fingerprint);
    Some(engine_core::sha256_hex(&buf))
}

/// Recompute a measured-baseline run digest (diverse3):
/// SHA-256 over length-prefixed (bar version, branch,
/// confound, baseline attacker tag, attacker code
/// fingerprint, generator id+params, scorer id, seed range,
/// n, successes, recomputed chance bp, runner id,
/// pre-registration hash, outcomes hash, code fingerprint).
/// `None` without baseline provenance.
pub fn recompute_baseline_run_digest(
    branch: &str,
    confound: &str,
    source: &ChanceSource,
) -> Option<String> {
    let ChanceSource::MeasuredRandomBaseline {
        n,
        successes,
        seed_start,
        seed_end_exclusive,
        provenance: Some(p),
    } = *source
    else {
        return None;
    };
    let mut buf: Vec<u8> = Vec::new();
    push_str(&mut buf, "run-digest:measured-random-baseline");
    push_str(&mut buf, VALIDITY_BAR_VERSION);
    push_str(&mut buf, branch);
    push_str(&mut buf, confound);
    push_str(&mut buf, "measured-random-baseline-attacker");
    push_str(&mut buf, p.attacker_code_fingerprint);
    push_str(&mut buf, p.generator_id);
    push_str(&mut buf, p.generator_params);
    push_str(&mut buf, p.scorer_id);
    push_u64(&mut buf, seed_start);
    push_u64(&mut buf, seed_end_exclusive);
    push_u64(&mut buf, n);
    push_u64(&mut buf, successes);
    // Chance value as recomputed (floor); u64::MAX marker when
    // the parameters do not recompute, so the digest still
    // binds the invalid parameters distinctly.
    push_u64(
        &mut buf,
        recompute_chance_basis_points(source)
            .map(u64::from)
            .unwrap_or(u64::MAX),
    );
    push_str(&mut buf, p.runner_id);
    push_str(&mut buf, p.pre_registration_hash);
    push_str(&mut buf, p.outcomes_hash);
    push_str(&mut buf, p.code_fingerprint);
    Some(engine_core::sha256_hex(&buf))
}

/// Measured partial-ablation evidence for exactly ONE named
/// confound (diverse2 bar 1, yellow AUDIT T5): an attacker that
/// reads part of the task and guesses the rest (that confound's
/// representative, assumption A2), on fresh seeds. Every named
/// confound needs its own record; one shared record covering
/// many confounds refuses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AblationEvidence {
    /// The one named confound this evidence measures.
    pub confound: &'static str,
    /// Attacker definition id (what input is removed/kept).
    /// The same normalized attacker id under two confounds
    /// refuses regardless of seed ranges (red held-out H1);
    /// different attacker ids may share seeds. Residual A8:
    /// distinctness is string distinctness only -- an alias id
    /// for the same attacker is indistinguishable here.
    pub attacker_id: &'static str,
    /// Seed range start (inclusive); length must equal `n`, so
    /// `n` cannot be inflated beyond distinct seeds (red R1.7).
    pub seed_start: u64,
    /// Seed range end (exclusive).
    pub seed_end_exclusive: u64,
    /// Number of fresh tasks the ablation attacker was run on.
    pub n: u64,
    /// Tasks the ablation attacker solved (verdict = 1).
    pub attacker_successes: u64,
    /// Chance level in basis points (1000 = 10.00%). Integer
    /// basis points keep the bar comparison exact. Must equal
    /// [`recompute_chance_basis_points`] of `chance_source`.
    pub chance_basis_points: u32,
    /// Source binding for `chance_basis_points`; `None` (bare
    /// self-declared chance) refuses.
    pub chance_source: Option<ChanceSource>,
    /// Self-attested run provenance (diverse3); `None`
    /// refuses. See [`RunProvenance`] honest limit.
    pub provenance: Option<RunProvenance>,
}

/// Semantic-review attestation (diverse2 bar 4, yellow AUDIT
/// T8): a reviewer id distinct from the declarant id, bound to
/// the [`validity_fingerprint`] of exactly (branch, component,
/// confounds, every per-confound evidence incl. chance value
/// and source, bar version). Honest limit: ids are
/// self-declared and identity is not authenticated -- the
/// binding proves the attestation matches this exact record,
/// not who the reviewer is. A fixture attestation in a test
/// registry must never be copied into the shipped registry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SemanticReview {
    /// Reviewer id (self-declared, not authenticated).
    pub reviewer_id: &'static str,
    /// Lowercase hex SHA-256 from [`validity_fingerprint`].
    pub fingerprint: &'static str,
}

/// One branch's construct-validity record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BranchValidity {
    /// Branch name (one of [`REQUIRED_BRANCHES`]).
    pub branch: &'static str,
    /// Declared capability component, if any. Declaration only
    /// (assumption A1); `None` refuses.
    pub component: Option<&'static str>,
    /// Who declared component/confounds; the reviewer must
    /// differ. Self-declared, not authenticated (see
    /// [`SemanticReview`]).
    pub declarant_id: Option<&'static str>,
    /// Named confounds that could explain the score. Empty (or
    /// any blank entry) refuses.
    pub confounds: &'static [&'static str],
    /// Per-confound measured partial-ablation evidence: exactly
    /// one record per named confound.
    pub evidence: &'static [AblationEvidence],
    /// Semantic-review attestation; `None` refuses.
    pub review: Option<SemanticReview>,
    /// Evidence status; only `Measured` can pass the leg.
    pub status: ValidityStatus,
}

const fn unmeasured(branch: &'static str) -> BranchValidity {
    BranchValidity {
        branch,
        component: None,
        declarant_id: None,
        confounds: &[],
        evidence: &[],
        review: None,
        status: ValidityStatus::Unmeasured,
    }
}

/// Canonical fingerprint of a validity record's reviewed
/// content: SHA-256 (hex, `engine_core::sha256_hex`) over a
/// length-prefixed encoding of (bar version, branch, component,
/// declarant id, confound list, every evidence record incl.
/// attacker id, seed range, chance value and source
/// parameters, status, reviewer id). Length-prefixing makes
/// the encoding unambiguous: "ab"+"c" and "a"+"bc" fingerprint
/// differently. Declarant/status/reviewer are covered (red
/// C4): swapping declarant after attestation is stale, and the
/// attestation cannot replay under another reviewer. The
/// fingerprint field itself is the only excluded field.
pub fn validity_fingerprint(record: &BranchValidity) -> String {
    let mut buf: Vec<u8> = Vec::new();
    push_str(&mut buf, VALIDITY_BAR_VERSION);
    push_str(&mut buf, record.branch);
    match record.component {
        Some(c) => {
            push_str(&mut buf, "component:some");
            push_str(&mut buf, c);
        }
        None => push_str(&mut buf, "component:none"),
    }
    match record.declarant_id {
        Some(d) => {
            push_str(&mut buf, "declarant:some");
            push_str(&mut buf, d);
        }
        None => push_str(&mut buf, "declarant:none"),
    }
    push_u64(&mut buf, record.confounds.len() as u64);
    for c in record.confounds {
        push_str(&mut buf, c);
    }
    push_u64(&mut buf, record.evidence.len() as u64);
    for ev in record.evidence {
        push_str(&mut buf, ev.confound);
        push_str(&mut buf, ev.attacker_id);
        push_u64(&mut buf, ev.seed_start);
        push_u64(&mut buf, ev.seed_end_exclusive);
        push_u64(&mut buf, ev.n);
        push_u64(&mut buf, ev.attacker_successes);
        push_u64(&mut buf, ev.chance_basis_points as u64);
        match ev.chance_source {
            None => push_str(&mut buf, "chance-source:none"),
            Some(ChanceSource::AnswerSpaceDerivation {
                identifier,
                options_per_choice,
                independent_choices,
            }) => {
                push_str(&mut buf, "chance-source:answer-space-derivation");
                push_str(&mut buf, identifier);
                push_u64(&mut buf, options_per_choice);
                push_u64(&mut buf, independent_choices);
            }
            Some(ChanceSource::MeasuredRandomBaseline {
                n,
                successes,
                seed_start,
                seed_end_exclusive,
                provenance,
            }) => {
                push_str(&mut buf, "chance-source:measured-random-baseline");
                push_u64(&mut buf, n);
                push_u64(&mut buf, successes);
                push_u64(&mut buf, seed_start);
                push_u64(&mut buf, seed_end_exclusive);
                push_provenance(&mut buf, provenance);
            }
        }
        push_provenance(&mut buf, ev.provenance);
    }
    push_str(&mut buf, record.status.name());
    match record.review {
        Some(review) => {
            push_str(&mut buf, "reviewer:some");
            push_str(&mut buf, review.reviewer_id);
        }
        None => push_str(&mut buf, "reviewer:none"),
    }
    engine_core::sha256_hex(&buf)
}

/// The audited shipped branch-validity registry: all 11 required
/// branches, in [`REQUIRED_BRANCHES`] order, every one honestly
/// `Unmeasured` with empty fields. No component is written in
/// from our side as if it were evidence. `static`, not `const`
/// (yellow C-repair2 decision 3): pointer identity for source
/// binding must hold across crate boundaries, not depend on
/// how the compiler materializes a `const`.
pub static CURRENT_VALIDITY: [BranchValidity; 11] = [
    unmeasured("noise"),
    unmeasured("mixed"),
    unmeasured("glyph"),
    unmeasured("distortion"),
    unmeasured("crosslingual"),
    unmeasured("relational"),
    unmeasured("nested"),
    unmeasured("mosaic"),
    unmeasured("READ"),
    unmeasured("spatial"),
    unmeasured("semantic"),
];

/// The shipped validity record for `branch`, if it is a required
/// branch.
pub fn current_validity(branch: &str) -> Option<&'static BranchValidity> {
    CURRENT_VALIDITY.iter().find(|r| r.branch == branch)
}

/// The branch-validity leg for one required branch, against the
/// audited shipped registry. `Ok` only on a `Measured` record
/// with declared component, named confounds, and ablation
/// evidence under the inherited bar. Today this refuses 11/11.
pub fn validity_leg(branch: &str) -> Result<(), HeadlineRefusal> {
    match current_validity(branch) {
        Some(record) => validity_leg_on(branch, record, &CURRENT_VALIDITY),
        None => Err(HeadlineRefusal {
            branch: branch.to_string(),
            verdict: None,
            reasons: vec![format!(
                "branch-validity: unknown branch (required: {})",
                REQUIRED_BRANCHES.join(", ")
            )],
        }),
    }
}

/// The leg against an explicit registry slice, factored out so
/// the planted attacks and the honest control are testable on a
/// test registry without editing the shipped one (same pattern
/// as `headline::degeneracy_leg`). Source-bound: `record` must
/// literally be an entry of `registry` (pointer identity); a
/// caller-constructed complete record refuses. Reason contract
/// (diverse3, anti-masking): on the normal path every applicable
/// defect is named -- baseline disjointness whenever the
/// baseline seed range is well-formed, fingerprint staleness
/// whenever a review is present -- with the sole declared
/// exception that a CI reason is required only when the point
/// estimate is at or below the bar. Fast work/length-bound
/// refusals name the bound, every overlong field, every cheap
/// defect, one bounded point-rate cap summary when a
/// well-formed measured baseline exceeds the 4800bp cap
/// (diverse5, exact count + first offender), and an explicit
/// further-checks-not-evaluated reason; other checks are not
/// evaluated on fast paths.
/// Diverse3 verdict table, single and path-independent:
/// verdict depends only on (status, defects-empty). Zero
/// defects passes (`None` here); `Measured` with >=1 defect is
/// `Fail` (the claim as presented is contradicted by its own
/// record); `Unmeasured`/`DeclaredOnly` with >=1 defect is
/// `Unknown` whatever the evidence contains.
fn verdict_for(status: ValidityStatus, defects_empty: bool) -> Option<Verdict> {
    if defects_empty {
        None
    } else if status == ValidityStatus::Measured {
        Some(Verdict::Fail)
    } else {
        Some(Verdict::Unknown)
    }
}

/// CI refusal reason with regime-exact labelling (diverse5):
/// direct regime (`successes*2 <= n`, here
/// `successes <= n/2`): a returned CDF above 0.05 is the
/// early-exit PARTIAL sum (remaining terms positive, full
/// CDF >= partial), never presented as the exact full CDF.
/// Reflected regime (`successes*2 > n`): the returned value
/// is the full CDF by symmetry reflection, not a partial
/// sum, and is labelled so. A CDF in the guard band
/// `(0.05*(1-1e-7), 0.05]` is a guard refusal in both
/// regimes and must not assert the CDF exceeds 5% or carry
/// a partial label. Values print at 8 decimals. `None`
/// when the CI passes.
fn ci_refusal_reason(
    successes: u64,
    n: u64,
    bar_bp: u32,
    cdf_at_bar: f64,
    confound: &str,
    branch: &str,
) -> Option<String> {
    let bar_pct = bar_bp as f64 / 100.0;
    if cdf_at_bar > 0.05 && successes <= n / 2 {
        Some(format!(
            "branch-validity: ablation attacker {successes}/{n} Clopper-Pearson \
             upper95 above bar {bar_pct:.2}% (partial binomial CDF sum already \
             {:.8}% > 5.00%; full CDF >= partial, max(8%, chance+2pp), \
             no epsilon) for confound {confound:?} of {branch:?}",
            cdf_at_bar * 100.0
        ))
    } else if cdf_at_bar > 0.05 {
        Some(format!(
            "branch-validity: ablation attacker {successes}/{n} Clopper-Pearson \
             upper95 above bar {bar_pct:.2}% (computed binomial CDF \
             {:.8}% > 5.00%; full CDF by symmetry reflection, not a partial \
             sum, max(8%, chance+2pp), no epsilon) for confound \
             {confound:?} of {branch:?}",
            cdf_at_bar * 100.0
        ))
    } else if cdf_at_bar > 0.05 * (1.0 - 1e-7) {
        Some(format!(
            "branch-validity: ablation attacker {successes}/{n} Clopper-Pearson \
             upper95 guard-band refusal at bar {bar_pct:.2}% (computed binomial \
             CDF {:.8}% inside the conservative guard band at the 5.00% \
             threshold; refused conservatively, max(8%, chance+2pp), \
             no epsilon) for confound {confound:?} of {branch:?}",
            cdf_at_bar * 100.0
        ))
    } else {
        None
    }
}

/// Provenance field defects (diverse3), shared by ablation and
/// baseline provenance. Runner distinctness is checked by the
/// caller against declarant/reviewer.
fn provenance_defects(p: &RunProvenance, label: &str, confound: &str, branch: &str) -> Vec<String> {
    let mut out = Vec::new();
    if !is_valid_declaration_name(p.runner_id) {
        out.push(format!(
            "branch-validity: {label} provenance runner id not a meaningful \
             name for confound {confound:?} of {branch:?}"
        ));
    }
    for (field, value) in [
        ("attacker code fingerprint", p.attacker_code_fingerprint),
        ("pre-registration hash", p.pre_registration_hash),
        ("outcomes hash", p.outcomes_hash),
        ("code fingerprint", p.code_fingerprint),
        ("run digest", p.run_digest),
    ] {
        if !is_hex64(value) {
            out.push(format!(
                "branch-validity: {label} provenance {field} not 64-char \
                 lowercase hex sha256 for confound {confound:?} of {branch:?}"
            ));
        }
    }
    for (field, value) in [
        ("generator id", p.generator_id),
        ("generator params", p.generator_params),
        ("scorer id", p.scorer_id),
    ] {
        if !is_valid_provenance_id(value) {
            out.push(format!(
                "branch-validity: {label} provenance {field} not a canonical \
                 provenance id for confound {confound:?} of {branch:?}"
            ));
        }
    }
    out
}

/// Identical-`outcomes_hash` honest guard (repair1 A11/A14/
/// A15, narrowed repair2 root 3): two runs may honestly share
/// a per-seed outcomes record only when (seed range, n,
/// successes) AND generator id, generator params, and scorer
/// id are all equal -- the same tasks under the same success
/// predicate. Identical outcomes claimed across different
/// distributions/predicates refuse at any success count.
fn outcomes_guard_holds(
    a: &RunProvenance,
    a_tuple: (u64, u64, u64, u64),
    b: &RunProvenance,
    b_tuple: (u64, u64, u64, u64),
) -> bool {
    a_tuple == b_tuple
        && a.generator_id == b.generator_id
        && a.generator_params == b.generator_params
        && a.scorer_id == b.scorer_id
}

/// Bounded fast-path point-rate summary (diverse5): scan ALL
/// evidence entries in order (no truncation at
/// [`MAX_CONFOUNDS`]); an entry is an offender iff its chance
/// source is a measured random baseline with well-formed
/// parameters (`n` in [`GATE_MIN_N`], [`MAX_EVIDENCE_N`],
/// successes <= n) and point rate above the 4800bp cap in
/// exact u128 arithmetic (exactly 4800bp is not an
/// offender). Seed-range mismatch, missing/mismatched
/// provenance, declared-chance non-recompute or over-cap,
/// and ablation defects do not remove an offender;
/// ill-formed parameters, derivation-sourced and bare
/// chance are never offenders. Returns exactly one summary
/// reason (exact count + first offender by evidence order,
/// index and integers only -- no supplied string is
/// formatted or copied) when the count is at least 1, else
/// `None`. Work: O(evidence.len()) integer comparisons,
/// zero CDF/logC/chance-recompute/normalization/hashing,
/// zero per-offender allocation or formatting, O(1) added
/// reasons; linear in supplied evidence is declared, since
/// exact counting requires looking at every entry.
fn fast_path_point_rate_summary(record: &BranchValidity) -> Option<String> {
    let mut count: usize = 0;
    let mut first: Option<(usize, u64, u64)> = None;
    for (index, ev) in record.evidence.iter().enumerate() {
        if let Some(ChanceSource::MeasuredRandomBaseline { n, successes, .. }) = ev.chance_source {
            if (GATE_MIN_N..=MAX_EVIDENCE_N).contains(&n)
                && successes <= n
                && (successes as u128) * (FULL_BP as u128) > (MAX_CHANCE_BP as u128) * (n as u128)
            {
                count += 1;
                if first.is_none() {
                    first = Some((index, successes, n));
                }
            }
        }
    }
    first.map(|(index, successes, n)| {
        format!(
            "branch-validity: point-rate cap summary (work bound): \
             {count} measured-baseline offender(s) above point-rate cap \
             {MAX_CHANCE_BP}bp; first at evidence index {index} \
             ({successes}/{n}); offenders beyond the first are counted, \
             not individually named"
        )
    })
}

fn validity_leg_on(
    branch: &str,
    record: &BranchValidity,
    registry: &[BranchValidity],
) -> Result<(), HeadlineRefusal> {
    let mut reasons: Vec<String> = Vec::new();
    // Diverse3 verdict table: computed once from
    // (status, reasons.is_empty()) at each return via
    // verdict_for; no per-defect verdict assignment, so no
    // path can flip Fail<->Unknown at fixed status.

    // Cheap defects named even in a fast work-bound refusal
    // (red REATTACK2 2.3: the bound used to mask these). All
    // O(1)/bounded: pointer scan of the registry, length checks
    // before any string comparison or formatting, status tag.
    let cheap_reasons = |reasons: &mut Vec<String>| {
        if !registry.iter().any(|r| std::ptr::eq(r, record)) {
            reasons.push(
                "branch-validity: source-binding: record is not part of the audited \
                 shipped validity registry (caller-constructed/copied records cannot \
                 satisfy the validity leg)"
                    .to_string(),
            );
        }
        if record.branch.len() > MAX_DECLARATION_NAME_LEN || record.branch != branch {
            reasons.push(
                "branch-validity: record bound to a different branch than requested; \
                 validity evidence from another branch covers nothing here"
                    .to_string(),
            );
        }
        if record.status != ValidityStatus::Measured {
            reasons.push(format!(
                "branch-validity: status {}: declaration is not evidence, \
                 measured partial-ablation evidence is required",
                record.status.name()
            ));
        }
    };

    // Overlong-field scan (`.len()` only, bounded per field):
    // named in both fast paths so the bound never masks them.
    let overlong_reasons = |record: &BranchValidity| -> Vec<String> {
        let mut overlong: Vec<String> = Vec::new();
        fn check_len(overlong: &mut Vec<String>, field: &str, value: &str, cap: usize) {
            if value.len() > cap {
                overlong.push(format!(
                    "branch-validity: {field} length {} bytes above bound {cap} \
                     (name-length work bound; honest names are short)",
                    value.len()
                ));
            }
        }
        check_len(
            &mut overlong,
            "branch name",
            record.branch,
            MAX_DECLARATION_NAME_LEN,
        );
        if let Some(c) = record.component {
            check_len(&mut overlong, "component name", c, MAX_DECLARATION_NAME_LEN);
        }
        if let Some(d) = record.declarant_id {
            check_len(&mut overlong, "declarant id", d, MAX_DECLARATION_NAME_LEN);
        }
        for c in record.confounds {
            check_len(&mut overlong, "confound name", c, MAX_DECLARATION_NAME_LEN);
        }
        fn check_provenance_len(overlong: &mut Vec<String>, label: &str, p: &RunProvenance) {
            for (field, value) in [
                ("runner id", p.runner_id),
                ("attacker code fingerprint", p.attacker_code_fingerprint),
                ("generator id", p.generator_id),
                ("generator params", p.generator_params),
                ("scorer id", p.scorer_id),
                ("pre-registration hash", p.pre_registration_hash),
                ("outcomes hash", p.outcomes_hash),
                ("code fingerprint", p.code_fingerprint),
                ("run digest", p.run_digest),
            ] {
                if value.len() > MAX_DECLARATION_NAME_LEN {
                    overlong.push(format!(
                        "branch-validity: {label} provenance {field} length {} \
                         bytes above bound {MAX_DECLARATION_NAME_LEN} \
                         (name-length work bound; honest names are short)",
                        value.len()
                    ));
                }
            }
        }
        for ev in record.evidence {
            check_len(
                &mut overlong,
                "evidence confound name",
                ev.confound,
                MAX_DECLARATION_NAME_LEN,
            );
            check_len(
                &mut overlong,
                "attacker id",
                ev.attacker_id,
                MAX_DECLARATION_NAME_LEN,
            );
            if let Some(ChanceSource::AnswerSpaceDerivation { identifier, .. }) = ev.chance_source {
                check_len(
                    &mut overlong,
                    "chance-source identifier",
                    identifier,
                    MAX_SOURCE_IDENTIFIER_LEN,
                );
            }
            if let Some(ChanceSource::MeasuredRandomBaseline {
                provenance: Some(bp),
                ..
            }) = ev.chance_source
            {
                check_provenance_len(&mut overlong, "baseline", &bp);
            }
            if let Some(p) = ev.provenance {
                check_provenance_len(&mut overlong, "ablation", &p);
            }
        }
        if let Some(review) = record.review {
            check_len(
                &mut overlong,
                "reviewer id",
                review.reviewer_id,
                MAX_DECLARATION_NAME_LEN,
            );
            check_len(
                &mut overlong,
                "review fingerprint",
                review.fingerprint,
                MAX_SOURCE_IDENTIFIER_LEN,
            );
        }
        overlong
    };

    // Work bound first (red held-out H3): an over-cap record
    // refuses fast, before any per-confound/CI loop. Verdict
    // from the diverse3 table (status only): Measured over-cap
    // is Fail even with no evidence; Unmeasured/DeclaredOnly
    // is Unknown even with evidence. Cheap defects, every
    // overlong field, and the bounded point-rate summary
    // (diverse5) are named, plus the explicit
    // further-checks-not-evaluated declaration (anti-masking).
    if record.confounds.len() > MAX_CONFOUNDS || record.evidence.len() > MAX_CONFOUNDS {
        reasons.push(format!(
            "branch-validity: {} confounds / {} evidence records above \
             bound {MAX_CONFOUNDS} (CI work bound; a branch \
             declaring more confounds needs a new lock)",
            record.confounds.len(),
            record.evidence.len()
        ));
        reasons.extend(overlong_reasons(record));
        cheap_reasons(&mut reasons);
        if let Some(summary) = fast_path_point_rate_summary(record) {
            reasons.push(summary);
        }
        reasons.push("branch-validity: further checks not evaluated (work bound)".to_string());
        return Err(HeadlineRefusal {
            branch: branch.to_string(),
            verdict: verdict_for(record.status, false),
            reasons,
        });
    }

    // Name/identifier length bound next (red REATTACK2 2.2),
    // before any normalization, fingerprint hashing, or reason
    // formatting of a name. Verdict from the diverse3 table
    // (status only); cheap defects and the bounded point-rate
    // summary (diverse5) named and further checks explicitly
    // declared not evaluated (anti-masking).
    {
        let overlong = overlong_reasons(record);
        if !overlong.is_empty() {
            reasons.extend(overlong);
            cheap_reasons(&mut reasons);
            if let Some(summary) = fast_path_point_rate_summary(record) {
                reasons.push(summary);
            }
            reasons.push("branch-validity: further checks not evaluated (work bound)".to_string());
            return Err(HeadlineRefusal {
                branch: branch.to_string(),
                verdict: verdict_for(record.status, false),
                reasons,
            });
        }
    }

    // Normalized keys computed ONCE per record and cached (red
    // REATTACK2 2.2): every comparison below reuses these, so
    // name work is O(confounds + evidence) keys of at most
    // MAX_DECLARATION_NAME_LEN bytes, never O(C*E) recomputation.
    let component_key: Option<String> = record.component.map(normalized_name_key);
    let confound_keys: Vec<String> = record
        .confounds
        .iter()
        .map(|c| normalized_name_key(c))
        .collect();
    let evidence_confound_keys: Vec<String> = record
        .evidence
        .iter()
        .map(|ev| normalized_name_key(ev.confound))
        .collect();
    let evidence_attacker_keys: Vec<String> = record
        .evidence
        .iter()
        .map(|ev| normalized_name_key(ev.attacker_id))
        .collect();

    if !registry.iter().any(|r| std::ptr::eq(r, record)) {
        reasons.push(
            "branch-validity: source-binding: record is not part of the audited \
             shipped validity registry (caller-constructed/copied records cannot \
             satisfy the validity leg)"
                .to_string(),
        );
    }
    // Branch binding: one branch's record is no evidence for another.
    if record.branch != branch {
        reasons.push(format!(
            "branch-validity: record bound to branch {:?}, not {:?}; validity \
             evidence from another branch covers nothing here",
            record.branch, branch
        ));
    }
    if record.status != ValidityStatus::Measured {
        reasons.push(format!(
            "branch-validity: status {} for {:?}: declaration is not evidence, \
             measured partial-ablation evidence is required",
            record.status.name(),
            record.branch
        ));
    }
    match record.component {
        Some(c) if is_valid_declaration_name(c) => {}
        _ => reasons.push(format!(
            "branch-validity: capability component undeclared or not a \
             meaningful name for {:?}",
            record.branch
        )),
    }
    if record.confounds.is_empty()
        || record
            .confounds
            .iter()
            .any(|c| !is_valid_declaration_name(c))
    {
        reasons.push(format!(
            "branch-validity: confounds unnamed or not meaningful names \
             for {:?}",
            record.branch
        ));
    }
    // A confound that merely restates the component, or a repeated
    // confound, names no alternative explanation (red C-A14).
    if let Some(component_key) = &component_key {
        for (c, key) in record.confounds.iter().zip(confound_keys.iter()) {
            if key == component_key {
                reasons.push(format!(
                    "branch-validity: named confound {c:?} restates the \
                     declared component for {:?}",
                    record.branch
                ));
            }
        }
    }
    {
        let mut seen: Vec<&String> = Vec::new();
        for (c, key) in record.confounds.iter().zip(confound_keys.iter()) {
            if seen.contains(&key) {
                reasons.push(format!(
                    "branch-validity: duplicate named confound {:?} for {:?}",
                    c, record.branch
                ));
            } else {
                seen.push(key);
            }
        }
    }
    // Per-confound evidence (diverse2 bar 1, yellow AUDIT T5):
    // exactly one evidence record per named confound, each
    // passing individually -- no pooling, averaging, or
    // majority-of-confounds. One shared evidence covering many
    // confounds, evidence for an unnamed confound, a second
    // record for the same confound, or the identical measurement
    // tuple reused under two confound names all refuse.
    if record.evidence.is_empty() {
        reasons.push(format!(
            "branch-validity: partial-ablation evidence unmeasured for {:?}",
            record.branch
        ));
    }
    for (confound, key) in record.confounds.iter().zip(confound_keys.iter()) {
        let count = evidence_confound_keys.iter().filter(|k| *k == key).count();
        if count == 0 {
            reasons.push(format!(
                "branch-validity: confound {:?} has no own ablation evidence \
                 for {:?} (shared evidence covering many confounds refuses)",
                confound, record.branch
            ));
        } else if count > 1 {
            reasons.push(format!(
                "branch-validity: confound {:?} has {count} evidence records \
                 for {:?}; exactly one per confound",
                confound, record.branch
            ));
        }
    }
    for (i, ev) in record.evidence.iter().enumerate() {
        if !is_valid_declaration_name(ev.confound)
            || !confound_keys.contains(&evidence_confound_keys[i])
        {
            reasons.push(format!(
                "branch-validity: evidence names confound {:?} which is not a \
                 named confound for {:?}",
                ev.confound, record.branch
            ));
        }
        // Same normalized attacker under another confound name
        // refuses REGARDLESS of seed ranges (red held-out H1):
        // one attacker definition ablates one confound, and
        // splitting its runs over disjoint/adjacent seed halves
        // does not make it two confounds' evidence (jittered
        // numbers do not help either, red C1). Different
        // attacker ids on the same seeds may pass (honest
        // guard); alias ids are residual A8, declared above.
        if (0..i).any(|j| {
            evidence_confound_keys[j] != evidence_confound_keys[i]
                && evidence_attacker_keys[j] == evidence_attacker_keys[i]
        }) {
            reasons.push(format!(
                "branch-validity: evidence for confound {:?} reuses attacker \
                 {:?} already used for another confound for {:?} \
                 (same attacker across confounds refuses regardless of \
                 seeds; shared evidence refuses)",
                ev.confound, ev.attacker_id, record.branch
            ));
        }
        if !is_valid_declaration_name(ev.attacker_id) {
            reasons.push(format!(
                "branch-validity: attacker id not a meaningful name for \
                 confound {:?} of {:?}",
                ev.confound, record.branch
            ));
        }
        if ev.seed_end_exclusive.checked_sub(ev.seed_start) != Some(ev.n) {
            reasons.push(format!(
                "branch-validity: seed range length != n={} for confound {:?} \
                 of {:?} (n cannot exceed distinct seeds)",
                ev.n, ev.confound, record.branch
            ));
        }
        if ev.n > MAX_EVIDENCE_N {
            reasons.push(format!(
                "branch-validity: ablation n={} above sanity bound \
                 {MAX_EVIDENCE_N} for confound {:?} of {:?}",
                ev.n, ev.confound, record.branch
            ));
        }
        if ev.n < GATE_MIN_N {
            reasons.push(format!(
                "branch-validity: ablation n={} < {GATE_MIN_N} for confound {:?} \
                 of {:?}",
                ev.n, ev.confound, record.branch
            ));
        }
        if ev.attacker_successes > ev.n {
            reasons.push(format!(
                "branch-validity: ablation successes {}/{} impossible (> n) for \
                 confound {:?} of {:?}",
                ev.attacker_successes, ev.n, ev.confound, record.branch
            ));
        }
        if ev.chance_basis_points > FULL_BP {
            reasons.push(format!(
                "branch-validity: chance {}bp outside [0, {FULL_BP}]bp for \
                 confound {:?} of {:?}",
                ev.chance_basis_points, ev.confound, record.branch
            ));
        }
        // Provenance-bound evidence (diverse3): missing
        // provenance refuses; fields validated; runner pairwise
        // distinct from declarant/reviewer (each present role
        // checked, so a missing declarant does not mask
        // runner=reviewer); run digest recomputed by the leg;
        // same attacker code fingerprint or same run digest
        // under two confounds refuses regardless of attacker-id
        // strings/seeds (honest-fingerprint alias closure).
        let runner_distinct = |runner: &str, label: &str, reasons: &mut Vec<String>| {
            if let Some(declarant) = record.declarant_id {
                if normalized_name_key(runner) == normalized_name_key(declarant) {
                    reasons.push(format!(
                        "branch-validity: {label} provenance runner id equals \
                         declarant id for confound {:?} of {:?} (runner, \
                         declarant and reviewer must be pairwise distinct)",
                        ev.confound, record.branch
                    ));
                }
            }
            if let Some(review) = record.review {
                if normalized_name_key(runner) == normalized_name_key(review.reviewer_id) {
                    reasons.push(format!(
                        "branch-validity: {label} provenance runner id equals \
                         reviewer id for confound {:?} of {:?} (runner, \
                         declarant and reviewer must be pairwise distinct)",
                        ev.confound, record.branch
                    ));
                }
            }
        };
        match ev.provenance {
            None => reasons.push(format!(
                "branch-validity: ablation evidence provenance missing for \
                 confound {:?} of {:?} (self-attested run provenance \
                 required; missing provenance refuses)",
                ev.confound, record.branch
            )),
            Some(prov) => {
                reasons.extend(provenance_defects(
                    &prov,
                    "ablation",
                    ev.confound,
                    record.branch,
                ));
                runner_distinct(prov.runner_id, "ablation", &mut reasons);
                if recompute_run_digest(record.branch, ev).as_deref() != Some(prov.run_digest) {
                    reasons.push(format!(
                        "branch-validity: ablation provenance run digest mismatch \
                         for confound {:?} of {:?} (carried digest does not \
                         equal the leg-recomputed digest)",
                        ev.confound, record.branch
                    ));
                }
                for prev in &record.evidence[..i] {
                    if let Some(prev_prov) = prev.provenance {
                        // A11 + repair2 root 3: identical
                        // outcomes hash is honest only under
                        // the full guard (tuple + generator +
                        // scorer all equal).
                        if prev_prov.outcomes_hash == prov.outcomes_hash
                            && !outcomes_guard_holds(
                                &prev_prov,
                                (
                                    prev.seed_start,
                                    prev.seed_end_exclusive,
                                    prev.n,
                                    prev.attacker_successes,
                                ),
                                &prov,
                                (
                                    ev.seed_start,
                                    ev.seed_end_exclusive,
                                    ev.n,
                                    ev.attacker_successes,
                                ),
                            )
                        {
                            reasons.push(format!(
                                "branch-validity: evidence for confound {:?} reuses \
                                 outcomes hash already used for confound {:?} of {:?} \
                                 without identical seed range/n/successes and \
                                 generator/scorer (identical outcomes hash across \
                                 different seeds, successes, generator or scorer \
                                 refuses; honest per-seed outcome records contain \
                                 the seed)",
                                ev.confound, prev.confound, record.branch
                            ));
                        }
                    }
                    if normalized_name_key(prev.confound) == evidence_confound_keys[i] {
                        continue;
                    }
                    if let Some(prev_prov) = prev.provenance {
                        if prev_prov.attacker_code_fingerprint == prov.attacker_code_fingerprint {
                            reasons.push(format!(
                                "branch-validity: evidence for confound {:?} reuses \
                                 attacker code fingerprint already used for \
                                 confound {:?} of {:?} (same attacker code across \
                                 confounds refuses regardless of attacker id \
                                 strings or seeds; alias refuses)",
                                ev.confound, prev.confound, record.branch
                            ));
                        }
                        if prev_prov.run_digest == prov.run_digest {
                            reasons.push(format!(
                                "branch-validity: evidence for confound {:?} shares \
                                 run digest with confound {:?} of {:?} (same run \
                                 digest across confounds refuses)",
                                ev.confound, prev.confound, record.branch
                            ));
                        }
                    }
                }
            }
        }
        // Chance source binding (diverse2 bar 2 + diverse3):
        // bare chance refuses; sourced chance must recompute
        // exactly (floor); baseline disjointness is checked
        // whenever the baseline seed range is well-formed,
        // even if chance does not recompute or baseline n is
        // invalid (anti-masking); baseline provenance likewise
        // always checked when a baseline source is present.
        match ev.chance_source {
            None => {
                reasons.push(format!(
                    "branch-validity: bare self-declared chance {}bp with no \
                     source for confound {:?} of {:?} (chance source binding \
                     required)",
                    ev.chance_basis_points, ev.confound, record.branch
                ));
            }
            Some(source) => {
                if let ChanceSource::MeasuredRandomBaseline {
                    n: b_n,
                    successes: b_successes,
                    seed_start: b_start,
                    seed_end_exclusive: b_end,
                    provenance: baseline_provenance,
                } = source
                {
                    // Baseline provenance (diverse3).
                    match baseline_provenance {
                        None => reasons.push(format!(
                            "branch-validity: measured-baseline provenance missing \
                             for confound {:?} of {:?} (baseline without \
                             provenance refuses)",
                            ev.confound, record.branch
                        )),
                        Some(bp) => {
                            reasons.extend(provenance_defects(
                                &bp,
                                "measured-baseline",
                                ev.confound,
                                record.branch,
                            ));
                            runner_distinct(bp.runner_id, "measured-baseline", &mut reasons);
                            if recompute_baseline_run_digest(record.branch, ev.confound, &source)
                                .as_deref()
                                != Some(bp.run_digest)
                            {
                                reasons.push(format!(
                                    "branch-validity: measured-baseline provenance \
                                     run digest mismatch for confound {:?} of {:?} \
                                     (carried digest does not equal the \
                                     leg-recomputed digest)",
                                    ev.confound, record.branch
                                ));
                            }
                            for other in record.evidence {
                                if let Some(op) = other.provenance {
                                    if op.run_digest == bp.run_digest {
                                        reasons.push(format!(
                                            "branch-validity: measured-baseline run digest \
                                             shared with the ablation run digest for \
                                             confound {:?} (baseline digest must differ \
                                             from every ablation digest) for confound \
                                             {:?} of {:?}",
                                            other.confound, ev.confound, record.branch
                                        ));
                                    }
                                    // A12: baseline attacker is not
                                    // any ablation attacker itself.
                                    if op.attacker_code_fingerprint == bp.attacker_code_fingerprint
                                    {
                                        reasons.push(format!(
                                            "branch-validity: measured-baseline attacker \
                                             code fingerprint equals the ablation attacker \
                                             code fingerprint for confound {:?} (baseline \
                                             must not be the ablation attacker itself; \
                                             chance would pass by construction) for \
                                             confound {:?} of {:?}",
                                            other.confound, ev.confound, record.branch
                                        ));
                                    }
                                    // A14 + repair2 root 3:
                                    // outcomes-hash reuse baseline
                                    // vs ablation, guard needs
                                    // tuple + generator + scorer.
                                    if op.outcomes_hash == bp.outcomes_hash
                                        && !outcomes_guard_holds(
                                            &op,
                                            (
                                                other.seed_start,
                                                other.seed_end_exclusive,
                                                other.n,
                                                other.attacker_successes,
                                            ),
                                            &bp,
                                            (b_start, b_end, b_n, b_successes),
                                        )
                                    {
                                        reasons.push(format!(
                                            "branch-validity: measured-baseline outcomes \
                                             hash reuses the ablation outcomes hash for \
                                             confound {:?} without identical seed \
                                             range/n/successes and generator/scorer \
                                             (identical outcomes hash across different \
                                             seeds, successes, generator or scorer \
                                             refuses) for confound {:?} of {:?}",
                                            other.confound, ev.confound, record.branch
                                        ));
                                    }
                                }
                            }
                            // A13: baseline chance comparable
                            // only under the same generator +
                            // scorer as its own ablation.
                            if let Some(ap) = ev.provenance {
                                for (field, baseline_value, ablation_value) in [
                                    ("generator id", bp.generator_id, ap.generator_id),
                                    ("generator params", bp.generator_params, ap.generator_params),
                                    ("scorer id", bp.scorer_id, ap.scorer_id),
                                ] {
                                    if baseline_value != ablation_value {
                                        reasons.push(format!(
                                            "branch-validity: measured-baseline {field} \
                                             {baseline_value:?} does not match its \
                                             ablation {field} {ablation_value:?} for \
                                             confound {:?} of {:?} (chance from a \
                                             different generator/scorer is not \
                                             comparable)",
                                            ev.confound, record.branch
                                        ));
                                    }
                                }
                            }
                            // A15 + repair2 roots 3/4: baseline
                            // vs earlier baselines (outcomes
                            // reuse under the narrowed guard /
                            // shared digest / same baseline
                            // attacker code fingerprint).
                            for other in &record.evidence[..i] {
                                if let Some(ChanceSource::MeasuredRandomBaseline {
                                    n: o_n,
                                    successes: o_successes,
                                    seed_start: o_start,
                                    seed_end_exclusive: o_end,
                                    provenance: Some(op),
                                }) = other.chance_source
                                {
                                    if op.outcomes_hash == bp.outcomes_hash
                                        && !outcomes_guard_holds(
                                            &op,
                                            (o_start, o_end, o_n, o_successes),
                                            &bp,
                                            (b_start, b_end, b_n, b_successes),
                                        )
                                    {
                                        reasons.push(format!(
                                            "branch-validity: measured-baseline outcomes \
                                             hash reuses the measured-baseline outcomes \
                                             hash for confound {:?} without identical \
                                             seed range/n/successes and generator/scorer \
                                             (identical outcomes hash across different \
                                             seeds, successes, generator or scorer \
                                             refuses; baselines are not independent \
                                             chance sources) for confound {:?} of {:?}",
                                            other.confound, ev.confound, record.branch
                                        ));
                                    }
                                    // Root 4: same baseline
                                    // attacker code fingerprint
                                    // across baselines refuses
                                    // regardless of outcomes/seeds.
                                    if op.attacker_code_fingerprint == bp.attacker_code_fingerprint
                                    {
                                        reasons.push(format!(
                                            "branch-validity: measured-baseline attacker \
                                             code fingerprint shared with the \
                                             measured-baseline for confound {:?} \
                                             (same baseline attacker code across \
                                             baselines refuses regardless of outcomes \
                                             hash or seeds; one baseline attacker \
                                             cannot set chance for every confound) \
                                             for confound {:?} of {:?}",
                                            other.confound, ev.confound, record.branch
                                        ));
                                    }
                                    if op.run_digest == bp.run_digest {
                                        reasons.push(format!(
                                            "branch-validity: measured-baseline run digest \
                                             shared with the measured-baseline run digest \
                                             for confound {:?} for confound {:?} of {:?}",
                                            other.confound, ev.confound, record.branch
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    // Disjointness whenever the range is
                    // well-formed (anti-masking), vs every
                    // evidence range and every other baseline.
                    // Cross-record overlap is the declared
                    // process-bar residual (module header).
                    if b_end > b_start {
                        // Every overlapping range named
                        // (repair1: first-only masking closed).
                        for other in record.evidence.iter().filter(|other| {
                            b_start < other.seed_end_exclusive && other.seed_start < b_end
                        }) {
                            reasons.push(format!(
                                "branch-validity: measured-baseline seed range \
                                 overlaps evidence seeds for confound {:?} \
                                 (baseline must be disjoint from every \
                                 evidence seed range in the record) for \
                                 confound {:?} of {:?}",
                                other.confound, ev.confound, record.branch
                            ));
                        }
                        for other in record.evidence[..i].iter().filter(|other| {
                            matches!(
                                other.chance_source,
                                Some(ChanceSource::MeasuredRandomBaseline {
                                    seed_start: o_start,
                                    seed_end_exclusive: o_end,
                                    ..
                                }) if o_end > o_start && b_start < o_end && o_start < b_end
                            )
                        }) {
                            reasons.push(format!(
                                "branch-validity: measured-baseline seed range \
                                 overlaps the measured-baseline seed range \
                                 for confound {:?} (baselines must be \
                                 disjoint from each other; shared or \
                                 overlapping baselines are not independent \
                                 chance sources) for confound {:?} of {:?}",
                                other.confound, ev.confound, record.branch
                            ));
                        }
                    }
                }
                // Point-rate cap guard (diverse4 explicit bar
                // change, tightens only): a measured baseline
                // whose point rate exceeds the 4800bp cap
                // refuses in exact u128 arithmetic regardless
                // of declared/recomputed chance, named
                // whenever baseline parameters are well-formed
                // (n in [GATE_MIN_N, MAX_EVIDENCE_N],
                // successes <= n) even if chance also does not
                // recompute or exceeds the declared-chance cap
                // (no masking). Exactly 4800bp is allowed.
                // Defense-in-depth independent of the CDF
                // computation: no numeric corner can reopen
                // the cap. Derivation-sourced chance has no
                // point rate and is unchanged.
                if let ChanceSource::MeasuredRandomBaseline {
                    n: b_n,
                    successes: b_successes,
                    ..
                } = source
                {
                    if (GATE_MIN_N..=MAX_EVIDENCE_N).contains(&b_n)
                        && b_successes <= b_n
                        && (b_successes as u128) * (FULL_BP as u128)
                            > (MAX_CHANCE_BP as u128) * (b_n as u128)
                    {
                        reasons.push(format!(
                            "branch-validity: measured-baseline point rate {b_successes}/{b_n} ({:.4}%) above point-rate cap {MAX_CHANCE_BP}bp (48.00%) for confound {:?} of {:?}: a baseline whose point rate exceeds 48.00% must be redesigned, do not declare past the leg (distinct from the declared-chance cap and non-recompute reasons)",
                            b_successes as f64 * 100.0 / b_n as f64,
                            ev.confound,
                            record.branch
                        ));
                    }
                }
                match recompute_chance_basis_points(&source) {
                    None => {
                        reasons.push(format!(
                            "branch-validity: chance source {} parameters invalid \
                             for confound {:?} of {:?}",
                            source.kind_name(),
                            ev.confound,
                            record.branch
                        ));
                    }
                    Some(recomputed) if recomputed != ev.chance_basis_points => {
                        reasons.push(format!(
                            "branch-validity: chance {}bp does not recompute from \
                             its {} source (recomputed {recomputed}bp) for confound \
                             {:?} of {:?}",
                            ev.chance_basis_points,
                            source.kind_name(),
                            ev.confound,
                            record.branch
                        ));
                    }
                    Some(_) => {}
                }
            }
        }
        // Declared-chance cap (red C-A16, see MAX_CHANCE_BP),
        // applied after sourcing: chance above 48% refuses
        // outright, so the bar can never exceed 50%.
        if ev.chance_basis_points > MAX_CHANCE_BP {
            reasons.push(format!(
                "branch-validity: declared chance {}bp above cap \
                 {MAX_CHANCE_BP}bp (48.00%) for confound {:?} of {:?}: a \
                 majority-correct guessing baseline cannot evidence the \
                 declared component; redesign the branch, do not declare \
                 past the leg",
                ev.chance_basis_points, ev.confound, record.branch
            ));
        }
        // Exact integer point bar: successes/n <=
        // max(8%, chance+2pp), cross-multiplied in u128.
        let bar_bp = CEILING_BAR_BP.max(ev.chance_basis_points.saturating_add(CHANCE_MARGIN_BP));
        if ev.n > 0
            && (ev.attacker_successes as u128) * (FULL_BP as u128)
                > (bar_bp as u128) * (ev.n as u128)
        {
            reasons.push(format!(
                "branch-validity: ablation attacker {}/{} above bar {}.{:02}% \
                 (max(8%, chance+2pp)) for confound {:?} of {:?}",
                ev.attacker_successes,
                ev.n,
                bar_bp / 100,
                bar_bp % 100,
                ev.confound,
                record.branch
            ));
        }
        // CI bar (diverse2 bar 3, yellow AUDIT T7): one-sided
        // 95% Clopper-Pearson upper <= bar, no epsilon slack.
        // 95% per confound, not joint across confounds/branches.
        // A point estimate exactly at the bar refuses here.
        // Decided by the exact CDF-at-bar test (red held-out
        // H3, see binomial_cdf_le): upper95 <= bar iff
        // P(X <= successes | p = bar) <= 0.05. Conservative
        // guard: CDF within a relative 1e-7 of 0.05 refuses
        // (tightening only, never weakening; float error of
        // the CDF computation is ~1e-9 relative).
        let point_above_bar = ev.n > 0
            && (ev.attacker_successes as u128) * (FULL_BP as u128)
                > (bar_bp as u128) * (ev.n as u128);
        if ev.n > 0 && ev.n <= MAX_EVIDENCE_N && ev.attacker_successes <= ev.n && !point_above_bar {
            let cdf_at_bar = binomial_cdf_le(
                ev.attacker_successes,
                ev.n,
                bar_bp as f64 / FULL_BP as f64,
                0.05,
            );
            if let Some(reason) = ci_refusal_reason(
                ev.attacker_successes,
                ev.n,
                bar_bp,
                cdf_at_bar,
                ev.confound,
                record.branch,
            ) {
                reasons.push(reason);
            }
        }
    }
    // Shared executed code + pre-registration (repair2 root
    // 2): code_fingerprint and pre_registration_hash must be
    // identical across EVERY run in the record (ablations and
    // measured baselines alike), checked whenever provenance
    // is present even if other defects already refuse
    // (anti-masking). Every divergent run/field is named
    // against the first run; equality to the first run for
    // every run is equality across all runs.
    {
        let mut runs: Vec<(&str, &str, RunProvenance)> = Vec::new();
        for ev in record.evidence {
            if let Some(prov) = ev.provenance {
                runs.push(("ablation", ev.confound, prov));
            }
            if let Some(ChanceSource::MeasuredRandomBaseline {
                provenance: Some(bp),
                ..
            }) = ev.chance_source
            {
                runs.push(("measured-baseline", ev.confound, bp));
            }
        }
        if let Some((first_label, first_confound, first)) = runs.first().copied() {
            for (label, confound, prov) in runs.iter().skip(1) {
                for (field, value, first_value) in [
                    (
                        "code fingerprint",
                        prov.code_fingerprint,
                        first.code_fingerprint,
                    ),
                    (
                        "pre-registration hash",
                        prov.pre_registration_hash,
                        first.pre_registration_hash,
                    ),
                ] {
                    if value != first_value {
                        reasons.push(format!(
                            "branch-validity: {label} {field} for confound \
                             {confound:?} does not match the {first_label} \
                             {field} for confound {first_confound:?} of {:?} \
                             (shared {field} across all ablation and baseline \
                             runs required; chance or evidence from another \
                             code version or pre-registration is not \
                             comparable)",
                            record.branch
                        ));
                    }
                }
            }
        }
    }
    // Semantic-review attestation (diverse2 bar 4 + diverse3
    // anti-masking): every applicable defect named --
    // fingerprint staleness is checked whenever a review is
    // present, even if the declarant is missing/invalid or
    // reviewer equals declarant. Name syntax alone never
    // measures.
    if record.review.is_none() {
        reasons.push(format!(
            "branch-validity: semantic-review attestation missing for {:?} \
             (name syntax alone never measures)",
            record.branch
        ));
    }
    if record.declarant_id.is_none() {
        reasons.push(format!(
            "branch-validity: declarant id missing for {:?}; reviewer cannot \
             be shown distinct from declarant",
            record.branch
        ));
    }
    if let Some(declarant) = record.declarant_id {
        if !is_valid_declaration_name(declarant) {
            reasons.push(format!(
                "branch-validity: declarant id not a meaningful name for {:?}",
                record.branch
            ));
        }
    }
    if let Some(review) = record.review {
        if !is_valid_declaration_name(review.reviewer_id) {
            reasons.push(format!(
                "branch-validity: reviewer id not a meaningful name for {:?}",
                record.branch
            ));
        }
        if let Some(declarant) = record.declarant_id {
            if normalized_name_key(declarant) == normalized_name_key(review.reviewer_id) {
                reasons.push(format!(
                    "branch-validity: reviewer id {:?} equals declarant id \
                     for {:?} (reviewer must differ from declarant)",
                    review.reviewer_id, record.branch
                ));
            }
        }
        if review.fingerprint != validity_fingerprint(record) {
            reasons.push(format!(
                "branch-validity: semantic-review fingerprint stale or \
                 mismatched for {:?} (attestation does not bind this exact \
                 branch/component/confounds/evidence/bar version)",
                record.branch
            ));
        }
    }

    if reasons.is_empty() {
        Ok(())
    } else {
        Err(HeadlineRefusal {
            branch: branch.to_string(),
            verdict: verdict_for(record.status, false),
            reasons,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::anticheat_gate::{clopper_pearson_upper_pct, CEILING_BAR_PCT, CHANCE_MARGIN_PP};

    /// Honest complete test-registry record (fixture attestation,
    /// labelled fixture per yellow AUDIT T8; never shipped):
    /// one confound with own evidence, chance sourced from a
    /// measured random baseline whose point rate is
    /// `chance_basis_points` over n=100000; declared chance is
    /// the recomputed CP lower95 bound of that baseline
    /// (repair2 root 5, slightly below the point rate), so the
    /// record recomputes exactly. Reviewer distinct from
    /// declarant, fingerprint bound.
    fn leak_str(s: String) -> &'static str {
        Box::leak(s.into_boxed_str())
    }

    /// Fixture/self-attested provenance for honest test records
    /// (diverse3): hashes of labelled fixture strings, runner
    /// distinct from fixture declarant/reviewer. Never shipped.
    fn fixture_provenance(attacker_label: &str, outcomes_label: &str) -> RunProvenance {
        RunProvenance {
            runner_id: "fixture-runner",
            attacker_code_fingerprint: leak_str(engine_core::sha256_hex(
                format!("fixture attacker source:{attacker_label}").as_bytes(),
            )),
            generator_id: "fixture-generator:generate",
            generator_params: "family=fixture;width=13;height=13",
            scorer_id: "fixture-scorer:verdict==1.0",
            pre_registration_hash: leak_str(engine_core::sha256_hex(
                b"fixture pre-registration (self-attested)",
            )),
            outcomes_hash: leak_str(engine_core::sha256_hex(
                format!("fixture outcomes:{outcomes_label}").as_bytes(),
            )),
            code_fingerprint: leak_str(engine_core::sha256_hex(
                b"fixture code fingerprint (self-attested)",
            )),
            run_digest: "",
        }
    }

    /// Fill baseline provenance (if absent) and its leg digest.
    fn fill_baseline_provenance(
        branch: &str,
        confound: &str,
        source: Option<ChanceSource>,
    ) -> Option<ChanceSource> {
        match source {
            Some(ChanceSource::MeasuredRandomBaseline {
                n,
                successes,
                seed_start,
                seed_end_exclusive,
                provenance: None,
            }) => {
                let mut filled = ChanceSource::MeasuredRandomBaseline {
                    n,
                    successes,
                    seed_start,
                    seed_end_exclusive,
                    // Distinct fixture baseline attacker per
                    // confound/seed range (repair2 root 4:
                    // baselines sharing an attacker code
                    // fingerprint refuse).
                    provenance: Some(fixture_provenance(
                        &format!("measured-random-baseline-attacker:{confound}:{seed_start}"),
                        &format!("baseline:{seed_start}:{n}:{successes}"),
                    )),
                };
                let digest = recompute_baseline_run_digest(branch, confound, &filled)
                    .expect("baseline provenance present");
                if let ChanceSource::MeasuredRandomBaseline { provenance, .. } = &mut filled {
                    if let Some(prov) = provenance {
                        prov.run_digest = leak_str(digest);
                    }
                }
                Some(filled)
            }
            other => other,
        }
    }

    /// Fill ablation provenance (if absent) and its leg digest;
    /// baseline provenance is filled first (its digest is an
    /// ablation-digest input).
    fn fill_evidence_provenance(branch: &str, mut ev: AblationEvidence) -> AblationEvidence {
        ev.chance_source = fill_baseline_provenance(branch, ev.confound, ev.chance_source);
        if ev.provenance.is_none() {
            ev.provenance = Some(fixture_provenance(
                ev.attacker_id,
                &format!(
                    "{}:{}:{}:{}",
                    ev.confound, ev.seed_start, ev.n, ev.attacker_successes
                ),
            ));
        }
        let digest = recompute_run_digest(branch, &ev).expect("provenance present");
        if let Some(prov) = &mut ev.provenance {
            prov.run_digest = leak_str(digest);
        }
        ev
    }

    /// Rebind fixture attestation fingerprint to exactly this
    /// record (simulating a reviewer attesting it).
    fn rebind_fingerprint(mut record: BranchValidity) -> BranchValidity {
        if let Some(review) = record.review {
            let fingerprint = leak_str(validity_fingerprint(&record));
            record.review = Some(SemanticReview {
                fingerprint,
                ..review
            });
        }
        record
    }

    fn measured(
        branch: &'static str,
        n: u64,
        attacker_successes: u64,
        chance_basis_points: u32,
    ) -> BranchValidity {
        // Baseline point rate = chance_basis_points over
        // n=100000 (successes capped at n for above-100%
        // inputs, which refuse on the cap anyway); declared
        // chance is its CP lower95 recomputation.
        let baseline_successes = (chance_basis_points as u64).saturating_mul(10).min(100_000);
        let baseline_source = ChanceSource::MeasuredRandomBaseline {
            n: 100_000,
            successes: baseline_successes,
            seed_start: 1_000_000,
            seed_end_exclusive: 1_100_000,
            provenance: None,
        };
        let declared_chance_bp =
            recompute_chance_basis_points(&baseline_source).expect("fixture baseline recomputes");
        let evidence: &'static [AblationEvidence] = Box::leak(
            vec![AblationEvidence {
                confound: "partial-read guessing",
                attacker_id: "fixture-attacker",
                seed_start: 1_000,
                seed_end_exclusive: 1_000 + n,
                n,
                attacker_successes,
                chance_basis_points: declared_chance_bp,
                chance_source: Some(baseline_source),
                provenance: None,
            }]
            .into_iter()
            .map(|ev| fill_evidence_provenance(branch, ev))
            .collect::<Vec<_>>()
            .into_boxed_slice(),
        );
        let mut record = BranchValidity {
            branch,
            component: Some("planning"),
            declarant_id: Some("fixture-declarant"),
            confounds: &["partial-read guessing"],
            evidence,
            review: Some(SemanticReview {
                reviewer_id: "fixture-reviewer",
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let fingerprint: &'static str = Box::leak(validity_fingerprint(&record).into_boxed_str());
        record.review = Some(SemanticReview {
            reviewer_id: "fixture-reviewer",
            fingerprint,
        });
        record
    }

    fn leg_on(mut record: BranchValidity, branch: &str) -> Result<(), HeadlineRefusal> {
        // Test registry (not the shipped one): the record under
        // test is literally its entry, so source binding holds
        // and the field checks are what decide. Tests mutate
        // component/confounds after `measured(...)`; rebind the
        // fixture attestation (and evidence confound names when
        // counts match) to the mutated record, simulating a
        // reviewer attesting exactly that record -- otherwise
        // every name test would refuse on stale fingerprint and
        // mask the check under test. Stale-fingerprint tests
        // bypass this helper and call validity_leg_on directly.
        if record.evidence.len() == record.confounds.len() && !record.evidence.is_empty() {
            let renamed: Vec<AblationEvidence> = record
                .evidence
                .iter()
                .zip(record.confounds.iter())
                .map(|(ev, c)| {
                    let mut renamed = AblationEvidence { confound: c, ..*ev };
                    if let Some(ChanceSource::MeasuredRandomBaseline { provenance, .. }) =
                        &mut renamed.chance_source
                    {
                        *provenance = None;
                    }
                    fill_evidence_provenance(record.branch, renamed)
                })
                .collect();
            record.evidence = Box::leak(renamed.into_boxed_slice());
        }
        if let Some(review) = record.review {
            let fingerprint: &'static str =
                Box::leak(validity_fingerprint(&record).into_boxed_str());
            record.review = Some(SemanticReview {
                fingerprint,
                ..review
            });
        }
        let registry = [record];
        validity_leg_on(branch, &registry[0], &registry)
    }

    #[test]
    fn shipped_registry_11_unmeasured_empty_in_required_order() {
        assert_eq!(CURRENT_VALIDITY.len(), REQUIRED_BRANCHES.len());
        for (record, branch) in CURRENT_VALIDITY.iter().zip(REQUIRED_BRANCHES) {
            assert_eq!(record.branch, branch);
            assert_eq!(record.status, ValidityStatus::Unmeasured, "{branch}");
            assert_eq!(record.component, None, "{branch}");
            assert!(record.confounds.is_empty(), "{branch}");
            assert!(record.evidence.is_empty(), "{branch}");
            assert_eq!(record.declarant_id, None, "{branch}");
            assert_eq!(record.review, None, "{branch}");
            let r = validity_leg(branch).unwrap_err();
            assert!(
                r.reasons.iter().all(|x| x.starts_with("branch-validity:")),
                "{branch}: {r:?}"
            );
            assert!(
                r.reasons.iter().any(|x| x.contains("Unmeasured")),
                "{branch}: {r:?}"
            );
        }
        assert!(validity_leg("no-such-branch").is_err());
        // Basis-point constants are the inherited percent bars.
        assert_eq!(CEILING_BAR_BP as f64, CEILING_BAR_PCT * 100.0);
        assert_eq!(CHANCE_MARGIN_BP as f64, CHANCE_MARGIN_PP * 100.0);
    }

    #[test]
    fn c_p1_fabricated_complete_record_refused() {
        // Complete, passing fields, wrong source: refuses on
        // source-binding against both the shipped registry and a
        // test registry it is not part of.
        let fabricated = measured("noise", 400, 0, 0);
        let r = validity_leg_on("noise", &fabricated, &CURRENT_VALIDITY).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("source-binding")),
            "{r:?}"
        );
        let registry = [measured("noise", 400, 0, 0)];
        let r = validity_leg_on("noise", &fabricated, &registry).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("source-binding")),
            "{r:?}"
        );
    }

    #[test]
    fn c_p2_other_branch_record_refused() {
        let registry = [measured("mixed", 400, 0, 0)];
        let r = validity_leg_on("noise", &registry[0], &registry).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("bound to branch")),
            "{r:?}"
        );
    }

    #[test]
    fn c_p3_declared_only_refused() {
        let mut record = measured("noise", 400, 0, 0);
        record.status = ValidityStatus::DeclaredOnly;
        let r = leg_on(record, "noise").unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("DeclaredOnly")),
            "{r:?}"
        );
        // Unmeasured with filled fields refuses the same way.
        record.status = ValidityStatus::Unmeasured;
        assert!(leg_on(record, "noise").is_err());
    }

    #[test]
    fn c_p4_n_199_refused_n_200_at_bar_refused_by_ci() {
        let r = leg_on(measured("noise", 199, 0, 0), "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("n=199")), "{r:?}");
        // FLIP (diverse2 bar 3, yellow AUDIT T7): n=200,
        // 16/200 = 8.00% point estimate exactly at the bar
        // passed the old leg; its Clopper-Pearson upper95
        // (~11.90%) is above the bar, so it now refuses.
        let r = leg_on(measured("noise", 200, 16, 0), "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("upper95")), "{r:?}");
        // 0/200 (upper95 ~1.49%) passes.
        assert!(leg_on(measured("noise", 200, 0, 0), "noise").is_ok());
    }

    #[test]
    fn c_p5_eight_percent_refused_by_ci_8_01_refused() {
        // FLIP: 800/10000 = 8.00% exactly at bar passed old leg,
        // upper95 ~8.46% refuses now; 700/10000 (upper95 ~7.43%)
        // passes; 801/10000 = 8.01% refuses.
        assert!(leg_on(measured("noise", 10_000, 700, 0), "noise").is_ok());
        assert!(leg_on(measured("noise", 10_000, 800, 0), "noise").is_err());
        let r = leg_on(measured("noise", 10_000, 801, 0), "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("above bar")), "{r:?}");
    }

    #[test]
    fn c_p6_chance_10_twelve_percent_refused_by_ci() {
        // chance 10.00% -> bar 12.00%: FLIP 1200/10000 exactly at
        // bar passed old leg, upper95 ~12.55% refuses now;
        // 1100/10000 (upper95 ~11.53%) passes; 1201 refuses.
        assert!(leg_on(measured("noise", 10_000, 1_100, 1_000), "noise").is_ok());
        assert!(leg_on(measured("noise", 10_000, 1_200, 1_000), "noise").is_err());
        let r = leg_on(measured("noise", 10_000, 1_201, 1_000), "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("above bar")), "{r:?}");
    }

    #[test]
    fn c_p7_empty_confounds_refused() {
        let mut record = measured("noise", 400, 0, 0);
        record.confounds = &[];
        let r = leg_on(record, "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("confounds")), "{r:?}");
        record.confounds = &["  "];
        assert!(leg_on(record, "noise").is_err());
    }

    #[test]
    fn c_p8_empty_component_refused() {
        let mut record = measured("noise", 400, 0, 0);
        record.component = None;
        let r = leg_on(record, "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("component")), "{r:?}");
        record.component = Some("  ");
        assert!(leg_on(record, "noise").is_err());
    }

    #[test]
    fn c_h1_honest_measured_under_bar_passes_leg() {
        // Control: a test-registry Measured record under the bar
        // passes the leg (the shipped registry is untouched).
        assert!(leg_on(measured("noise", 400, 8, 0), "noise").is_ok());
        assert!(validity_leg("noise").is_err());
    }

    #[test]
    fn c_a14_zero_width_or_format_component_or_confound_refused() {
        // Red C-A14: U+200B is not Rust whitespace, so trim-only
        // non-empty checks let an invisible component/confound pass.
        const BAD: &[(&str, &[&str])] = &[
            ("\u{200b}", &["\u{200b}"]),
            ("\u{feff}", &["\u{feff}"]),
            ("\u{2060}", &["\u{2060}"]),
            ("\u{00ad}", &["\u{00ad}"]),
            ("plan\u{200b}ning", &["plan\u{200b}ning"]),
            ("\u{202e}planning", &["\u{202e}planning"]),
        ];
        for (bad, bad_slice) in BAD {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(bad);
            assert!(leg_on(record, "noise").is_err(), "component {bad:?}");
            let mut record = measured("noise", 400, 8, 0);
            record.confounds = bad_slice;
            assert!(leg_on(record, "noise").is_err(), "confound {bad:?}");
        }
        // Punctuation-only is not a meaningful declaration either.
        let mut record = measured("noise", 400, 8, 0);
        record.component = Some("---");
        assert!(leg_on(record, "noise").is_err());
        // Honest control still passes.
        assert!(leg_on(measured("noise", 400, 8, 0), "noise").is_ok());
    }

    #[test]
    fn c_a16_declared_chance_above_cap_cannot_pass_200_of_200() {
        // Red C-A16: chance=98% made the bar 100%, so a 200/200
        // ablation attacker passed. Declared chance above the cap
        // must refuse outright, whatever the successes.
        let r = leg_on(measured("noise", 200, 200, 9_800), "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("chance")), "{r:?}");
        assert!(leg_on(measured("noise", 400, 0, 5_001), "noise").is_err());
        // Yellow C-repair2: cap 48.00%, bar at most 50.00%.
        // FLIP (diverse2 CI): exactly half 100/200 passed the
        // old leg; upper95 ~56.04% > 50% refuses now. 80/200
        // (upper95 ~46.03%) passes; a majority never does; the
        // old 52% licence (104/200 at chance=5000) refuses.
        assert!(leg_on(measured("noise", 200, 80, 4_800), "noise").is_ok());
        assert!(leg_on(measured("noise", 200, 100, 4_800), "noise").is_err());
        assert!(leg_on(measured("noise", 200, 101, 4_800), "noise").is_err());
        assert!(leg_on(measured("noise", 200, 104, 5_000), "noise").is_err());
        assert!(leg_on(measured("noise", 200, 200, 4_800), "noise").is_err());
    }

    #[test]
    fn c2_chance_cap_4800_bar_never_above_50_percent() {
        // Yellow C-repair2 decision 1: cap 4800bp, so the bar
        // max(8%, chance+2pp) is at most 50.00% and a majority
        // attacker (>50%) never passes. Diverse2 CI flip:
        // exactly half now refuses (upper95 above bar).
        assert_eq!(MAX_CHANCE_BP, 4_800);
        assert!(leg_on(measured("noise", 200, 80, 4_800), "noise").is_ok());
        assert!(leg_on(measured("noise", 200, 100, 4_800), "noise").is_err());
        let r = leg_on(measured("noise", 200, 101, 4_800), "noise").unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("above bar")), "{r:?}");
        // The old cap licensed 104/200 = 52% at chance=5000.
        assert!(leg_on(measured("noise", 200, 104, 5_000), "noise").is_err());
        // Baseline point rates whose CP lower95 declared chance
        // is itself above the 4800bp cap (repair2 root 5: a
        // 4801bp point rate now declares 4774bp and is under
        // the cap, so it is not in this list).
        for chance in [4_900, 4_999, 5_000, 9_800, 10_000, u32::MAX] {
            let r = leg_on(measured("noise", 400, 0, chance), "noise").unwrap_err();
            assert!(
                r.reasons.iter().any(|x| x.contains("above cap 4800bp")),
                "chance {chance}: {r:?}"
            );
        }
        // Sweep (diverse2): at-bar point estimate refuses at
        // every chance (CI upper > point = bar), and above-cap
        // chance refuses; sampled every 100bp to keep the exact
        // CP bisection in the product fn affordable in tests.
        let mut cases = 0u32;
        for chance in (0..=10_000u32).step_by(100) {
            let bar_bp = 800u32.max(chance + 200);
            let at_bar = (bar_bp as u64) / 5; // bar_bp of n=2000
            cases += 1;
            assert!(
                leg_on(measured("noise", 2_000, at_bar, chance), "noise").is_err(),
                "at-bar chance {chance} must refuse under CI/cap"
            );
        }
        assert_eq!(cases, 101);
    }

    #[test]
    fn c2_name_allowlist_red_candidates_56_of_56_refused() {
        // Yellow C-repair2 decision 2: red's 28 candidates x
        // (component + confound) = 56/56 refused under the closed
        // Arabic/Latin allowlist with a 3-letter minimum.
        const CANDIDATES: &[(&str, &[&str])] = &[
            ("\u{0301}", &["\u{0301}"]),     // combining acute alone
            ("\u{064b}", &["\u{064b}"]),     // arabic fatha alone
            ("\u{05b0}", &["\u{05b0}"]),     // hebrew point alone
            ("\u{3164}", &["\u{3164}"]),     // hangul filler
            ("\u{ffa0}", &["\u{ffa0}"]),     // halfwidth hangul filler
            ("\u{115f}", &["\u{115f}"]),     // choseong filler
            ("\u{1160}", &["\u{1160}"]),     // jungseong filler
            ("\u{fe0f}", &["\u{fe0f}"]),     // variation selector alone
            ("a\u{e0061}", &["a\u{e0061}"]), // tag char
            ("a\u{1bca0}", &["a\u{1bca0}"]), // shorthand format
            ("a\u{1d173}", &["a\u{1d173}"]), // musical format
            ("a\u{034f}", &["a\u{034f}"]),   // grapheme joiner
            ("a\u{17b4}", &["a\u{17b4}"]),   // khmer inherent
            ("a\u{2800}", &["a\u{2800}"]),   // braille blank
            ("a\u{e000}", &["a\u{e000}"]),   // private use
            ("a\u{fff9}", &["a\u{fff9}"]),   // interlinear annotation
            ("a\u{206a}", &["a\u{206a}"]),   // deprecated format
            ("a\u{fffc}", &["a\u{fffc}"]),   // object replacement
            ("0", &["0"]),                   // digit only
            ("\u{0665}", &["\u{0665}"]),     // arabic-indic digit only
            ("\u{00b2}", &["\u{00b2}"]),     // superscript two only
            ("\u{2460}", &["\u{2460}"]),     // circled one only
            ("x", &["x"]),                   // single letter
            ("\u{1f600}0", &["\u{1f600}0"]), // emoji + digit
            ("a\u{200b}", &["a\u{200b}"]),   // zwsp control
            ("a\u{202e}", &["a\u{202e}"]),   // bidi override control
            ("plan\nning", &["plan\nning"]), // newline control
            ("---", &["---"]),               // punct-only control
        ];
        assert_eq!(CANDIDATES.len(), 28);
        let mut refused = 0u32;
        for (bad, bad_slice) in CANDIDATES {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(bad);
            if leg_on(record, "noise").is_err() {
                refused += 1;
            }
            let mut record = measured("noise", 400, 8, 0);
            record.confounds = bad_slice;
            if leg_on(record, "noise").is_err() {
                refused += 1;
            }
        }
        assert_eq!(refused, 56, "name candidates refused {refused}/56");
    }

    #[test]
    fn c2_name_restate_duplicate_8_of_8_refused() {
        // Yellow C-repair2 decision 2: red's 8 restatement /
        // duplicate bypasses refused (allowlist + normalization
        // key, not trim-only equality).
        const RESTATE: &[(&str, &[&str])] = &[
            ("planning", &["pl\u{0430}nning"]), // cyrillic homoglyph
            ("planning", &["Planning"]),        // case
            ("planning", &["planning."]),       // punct
            (
                "planning",
                &["\u{ff50}\u{ff4c}\u{ff41}\u{ff4e}\u{ff4e}\u{ff69}\u{ff4e}\u{ff47}"],
            ), // fullwidth
            ("caf\u{00e9}", &["cafe\u{0301}"]), // decomposed vs composed
            ("planning", &["guessing", "Guessing"]), // duplicate case
            ("planning", &["guessing", "guessing."]), // duplicate punct
            ("planning", &["guessing", "guessin\u{0433}"]), // duplicate homoglyph
        ];
        assert_eq!(RESTATE.len(), 8);
        let mut refused = 0u32;
        for (component, confounds) in RESTATE {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(component);
            record.confounds = confounds;
            if leg_on(record, "noise").is_err() {
                refused += 1;
            }
        }
        assert_eq!(refused, 8, "restate/duplicate refused {refused}/8");
        // Normalization beyond red's 8: separator, diacritic and
        // Arabic-letter folds are the same name, not a new one.
        const FOLDED: &[(&str, &[&str])] = &[
            ("partial read", &["partial-read"]),
            ("partial read", &["partial_read"]),
            ("caf\u{00e9}", &["cafe"]),
            ("stra\u{00df}e", &["strasse"]),
            (
                "\u{0625}\u{062f}\u{0631}\u{0627}\u{0643}",
                &["\u{0627}\u{062f}\u{0631}\u{0627}\u{0643}"],
            ), // إدراك / ادراك
            (
                "\u{0645}\u{062f}\u{0631}\u{0633}\u{0629}",
                &["\u{0645}\u{062f}\u{0631}\u{0633}\u{0647}"],
            ), // مدرسة / مدرسه
            ("planning", &["guessing", "guess\u{00ed}ng"]), // duplicate diacritic fold
        ];
        for (component, confounds) in FOLDED {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(component);
            record.confounds = confounds;
            assert!(
                leg_on(record, "noise").is_err(),
                "folded restate {component:?} {confounds:?} must refuse"
            );
        }
    }

    #[test]
    fn c2_name_honest_controls_pass_and_syntax_edges() {
        // Honest controls (yellow): all must pass, else the
        // repair breaks honest declarations and does not pass.
        const HONEST: &[(&str, &[&str])] = &[
            ("planning", &["partial-read guessing"]),
            // التخطيط / تخمين جزئي
            (
                "\u{0627}\u{0644}\u{062a}\u{062e}\u{0637}\u{064a}\u{0637}",
                &["\u{062a}\u{062e}\u{0645}\u{064a}\u{0646} \u{062c}\u{0632}\u{0626}\u{064a}"],
            ),
            ("\u{00dc}bung", &["stra\u{00df}e"]), // Übung / straße (ü/ß)
            ("caf\u{00e9}", &["guessing"]),       // café composed
        ];
        for (component, confounds) in HONEST {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(component);
            record.confounds = confounds;
            assert!(
                leg_on(record, "noise").is_ok(),
                "honest control {component:?} {confounds:?} must pass"
            );
        }
        // Syntax edges: >= 3 letters; single separators between
        // letters/digits only; ASCII digits allowed after letters.
        for ok_name in ["abc", "ab-cd", "ab_cd", "ab cd", "abc123", "xyz"] {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(ok_name);
            assert!(
                leg_on(record, "noise").is_ok(),
                "{ok_name:?} syntactic pass"
            );
        }
        for bad_name in [
            "ab",
            "a1b",
            "ab123",
            "-abc",
            "abc-",
            "ab--cd",
            "ab  cd",
            "ab\u{00d7}cd",
            "ab\u{00f7}cd",
            "abc\u{0640}",
            "\u{0627}\u{0670}\u{0628}\u{062a}",
        ] {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(bad_name);
            assert!(leg_on(record, "noise").is_err(), "{bad_name:?} must refuse");
        }
    }

    #[test]
    fn c3_name_restate_duplicate_12_plus_4_refused() {
        // Red C3-10 held-out restatement/duplicate forms (12/12
        // passed the leg before repair3): intra-word separator
        // insertion/deletion and Arabic-script variant letters
        // inside the allowlist must be the same name, not a new
        // confound. Blind C-REVIEW3 held-out forms (4/4) below.
        const RED12: &[(&str, &[&str])] = &[
            ("planning", &["plan-ning"]),             // intra-word separator
            ("partial read", &["partialread"]),       // separator deleted
            ("planning", &["guessing", "gues-sing"]), // duplicate separator
            // تخطيط (yeh U+064A) / تخطیط (Farsi yeh U+06CC)
            (
                "\u{62a}\u{62e}\u{637}\u{64a}\u{637}",
                &["\u{62a}\u{62e}\u{637}\u{6cc}\u{637}"],
            ),
            // كتاب (kaf U+0643) / کتاب (keheh U+06A9)
            (
                "\u{643}\u{62a}\u{627}\u{628}",
                &["\u{6a9}\u{62a}\u{627}\u{628}"],
            ),
            // فهم (heh U+0647) / فھم (heh doachashmee U+06BE)
            ("\u{641}\u{647}\u{645}", &["\u{641}\u{6be}\u{645}"]),
            // مدرسة (teh marbuta U+0629) / مدرسۃ (U+06C3)
            (
                "\u{645}\u{62f}\u{631}\u{633}\u{629}",
                &["\u{645}\u{62f}\u{631}\u{633}\u{6c3}"],
            ),
            // ادراك (alef U+0627) / ٲدراك (U+0672)
            (
                "\u{627}\u{62f}\u{631}\u{627}\u{643}",
                &["\u{672}\u{62f}\u{631}\u{627}\u{643}"],
            ),
            // سؤال (waw hamza U+0624) / سٶال (U+0676)
            (
                "\u{633}\u{624}\u{627}\u{644}",
                &["\u{633}\u{676}\u{627}\u{644}"],
            ),
            // رئيس (yeh hamza U+0626) / رٸيس (U+0678)
            (
                "\u{631}\u{626}\u{64a}\u{633}",
                &["\u{631}\u{678}\u{64a}\u{633}"],
            ),
            // مصطفى (alef maksura U+0649) / مصطفا (alef)
            (
                "\u{645}\u{635}\u{637}\u{641}\u{649}",
                &["\u{645}\u{635}\u{637}\u{641}\u{627}"],
            ),
            // duplicate: تخمين with yeh U+064A and Farsi yeh U+06CC
            (
                "planning",
                &[
                    "\u{62a}\u{62e}\u{645}\u{64a}\u{646}",
                    "\u{62a}\u{62e}\u{645}\u{6cc}\u{646}",
                ],
            ),
        ];
        assert_eq!(RED12.len(), 12);
        let mut refused = 0u32;
        for (component, confounds) in RED12 {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(component);
            record.confounds = confounds;
            if leg_on(record, "noise").is_err() {
                refused += 1;
            }
        }
        assert_eq!(refused, 12, "red C3-10 restate/duplicate {refused}/12");
        // Blind C-REVIEW3 held-out 4/4.
        const BLIND4: &[(&str, &[&str])] = &[
            // التخطيط with yeh U+064A / Farsi yeh U+06CC
            (
                "\u{627}\u{644}\u{62a}\u{62e}\u{637}\u{64a}\u{637}",
                &["\u{627}\u{644}\u{62a}\u{62e}\u{637}\u{6cc}\u{637}"],
            ),
            // كلام (kaf) / کلام (keheh)
            (
                "\u{643}\u{644}\u{627}\u{645}",
                &["\u{6a9}\u{644}\u{627}\u{645}"],
            ),
            // فهم (heh) / فہم (heh goal U+06C1)
            ("\u{641}\u{647}\u{645}", &["\u{641}\u{6c1}\u{645}"]),
            // duplicate confound, Farsi yeh
            (
                "planning",
                &[
                    "\u{62a}\u{62e}\u{645}\u{64a}\u{646}",
                    "\u{62a}\u{62e}\u{645}\u{6cc}\u{646}",
                ],
            ),
        ];
        assert_eq!(BLIND4.len(), 4);
        let mut refused = 0u32;
        for (component, confounds) in BLIND4 {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(component);
            record.confounds = confounds;
            if leg_on(record, "noise").is_err() {
                refused += 1;
            }
        }
        assert_eq!(refused, 4, "blind restate/duplicate {refused}/4");
    }

    #[test]
    fn c3_name_key_folds_every_allowlisted_arabic_letter() {
        // Every allowlisted Arabic letter folds to one canonical
        // base letter (U+0621..=U+064A skeleton set): no variant
        // inside the allowlist can mint a "new" name. Separators
        // are dropped, so position/insertion/deletion is inert.
        assert_eq!(normalized_name_key("plan-ning"), "planning");
        assert_eq!(normalized_name_key("partial read"), "partialread");
        assert_eq!(normalized_name_key("partial_read"), "partialread");
        let mut checked = 0u32;
        for cp in (0x0621..=0x064a).chain(0x066e..=0x06d3) {
            if matches!(cp, 0x0640 | 0x0670) {
                continue;
            }
            let c = char::from_u32(cp).expect("arabic codepoint");
            assert!(is_allowed_name_letter(c), "U+{cp:04X} allowlisted");
            let key = normalized_name_key(&c.to_string());
            let folded: Vec<char> = key.chars().collect();
            assert_eq!(folded.len(), 1, "U+{cp:04X} folds to one letter");
            assert!(
                ('\u{621}'..='\u{64a}').contains(&folded[0]),
                "U+{cp:04X} folds into canonical set, got U+{:04X}",
                folded[0] as u32
            );
            checked += 1;
        }
        // 41 (0621..=064A minus tatweel) + 101 (066E..=06D3
        // minus superscript alef) = 142 allowlisted letters.
        assert_eq!(checked, 142);
    }

    #[test]
    fn c3_name_honest_controls_still_pass() {
        // Honest controls must survive separator-dropping and
        // coarse Arabic folding: genuinely different names stay
        // different. Any fall here is an honest break.
        const HONEST: &[(&str, &[&str])] = &[
            ("planning", &["partial-read guessing"]),
            (
                "\u{627}\u{644}\u{62a}\u{62e}\u{637}\u{64a}\u{637}",
                &["\u{62a}\u{62e}\u{645}\u{64a}\u{646} \u{62c}\u{632}\u{626}\u{64a}"],
            ), // التخطيط / تخمين جزئي
            ("\u{00dc}bung", &["stra\u{00df}e"]), // Übung / straße
            ("M\u{00fc}ller", &["Gr\u{00f6}\u{00df}e"]), // Müller / Größe
            ("caf\u{00e9}", &["guessing"]),       // café composed
            ("planning", &["guessing2"]),         // name with digit
            ("indicator", &["guessing"]),
            // تخطيط / ذاكرة: different Arabic base letters
            (
                "\u{62a}\u{62e}\u{637}\u{64a}\u{637}",
                &["\u{630}\u{627}\u{643}\u{631}\u{629}"],
            ),
            ("partial read", &["guessing"]), // separator in honest name
        ];
        for (component, confounds) in HONEST {
            let mut record = measured("noise", 400, 8, 0);
            record.component = Some(component);
            record.confounds = confounds;
            assert!(
                leg_on(record, "noise").is_ok(),
                "honest control {component:?} {confounds:?} must pass"
            );
        }
    }

    #[test]
    fn invalid_ablation_evidence_refused() {
        // Successes above n and chance above 100% are invalid
        // evidence, never a pass.
        assert!(leg_on(measured("noise", 400, 401, 0), "noise").is_err());
        assert!(leg_on(measured("noise", 400, 0, 10_001), "noise").is_err());
        // Extreme chance must refuse, not overflow the bar sum.
        assert!(leg_on(measured("noise", 400, 0, u32::MAX), "noise").is_err());
        let mut record = measured("noise", 400, 0, 0);
        record.evidence = &[];
        assert!(leg_on(record, "noise").is_err());
    }

    // ---- Diverse2 flips + honest control (yellow AUDIT T5-T8) ----

    fn evidence_for(
        confound: &'static str,
        attacker_id: &'static str,
        seed_start: u64,
        n: u64,
        successes: u64,
        chance_bp: u32,
        source: Option<ChanceSource>,
    ) -> AblationEvidence {
        fill_evidence_provenance(
            "noise",
            AblationEvidence {
                confound,
                attacker_id,
                seed_start,
                seed_end_exclusive: seed_start + n,
                n,
                attacker_successes: successes,
                chance_basis_points: chance_bp,
                chance_source: source,
                provenance: None,
            },
        )
    }

    fn derivation(identifier: &'static str, options: u64, choices: u64) -> Option<ChanceSource> {
        Some(ChanceSource::AnswerSpaceDerivation {
            identifier,
            options_per_choice: options,
            independent_choices: choices,
        })
    }

    /// Record with given confounds/evidence and a fixture
    /// attestation bound to exactly it.
    fn record_with(
        confounds: &'static [&'static str],
        evidence: Vec<AblationEvidence>,
    ) -> BranchValidity {
        let mut record = BranchValidity {
            branch: "noise",
            component: Some("planning"),
            declarant_id: Some("fixture-declarant"),
            confounds,
            evidence: Box::leak(evidence.into_boxed_slice()),
            review: Some(SemanticReview {
                reviewer_id: "fixture-reviewer",
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let fingerprint: &'static str = Box::leak(validity_fingerprint(&record).into_boxed_str());
        record.review = Some(SemanticReview {
            reviewer_id: "fixture-reviewer",
            fingerprint,
        });
        record
    }

    fn leg_direct(record: BranchValidity) -> Result<(), HeadlineRefusal> {
        let registry = [record];
        validity_leg_on("noise", &registry[0], &registry)
    }

    #[test]
    fn diverse2_honest_two_confounds_own_evidence_passes() {
        // Honest control: 2 confounds, each own evidence n>=200,
        // sourced recomputing chance, CP upper95 <= bar, fixture
        // attestation reviewer != declarant. Test registry only;
        // shipped registry stays Unmeasured 11/11.
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    400,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
                evidence_for(
                    "template shape guessing",
                    "template attacker",
                    1_000,
                    400,
                    4,
                    84,
                    Some(ChanceSource::MeasuredRandomBaseline {
                        n: 10_000,
                        successes: 100,
                        seed_start: 2_000_000,
                        seed_end_exclusive: 2_010_000,
                        provenance: None,
                    }),
                ),
            ],
        );
        assert!(leg_direct(record).is_ok());
        assert!(validity_leg("noise").is_err());
    }

    #[test]
    fn diverse2_shared_evidence_two_confounds_refused() {
        // FLIP (a): one shared evidence for 2 confounds passed
        // the old leg (single ablation field); now refuses.
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                400,
                8,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("no own ablation")),
            "{r:?}"
        );
        // Jittered shared measurement (red C1): same attacker,
        // cosmetic n/successes jitter under a second confound
        // name also refuses (since repair1 H1, regardless of
        // seed overlap).
        let ev = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "partial-read attacker",
            1_000,
            401,
            7,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        ev2.confound = "template shape guessing";
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev, ev2],
        );
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("same attacker across confounds")),
            "{r:?}"
        );
        // Evidence for an unnamed confound refuses; per-confound
        // n<200 refuses even if the other confound is large (no
        // pooling).
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    10_000,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
                evidence_for(
                    "template shape guessing",
                    "template attacker",
                    1_000,
                    199,
                    0,
                    0,
                    derivation("answer-space:17x100", 17, 100),
                ),
            ],
        );
        assert!(leg_direct(record).is_err());
    }

    #[test]
    fn diverse2_bare_and_nonrecomputing_chance_refused() {
        // FLIP (b): bare chance passed old leg; sourced but not
        // recomputing also refuses. Floor rounding recomputes:
        // space 3 -> floor(10000/3)=3333bp, not 3334.
        assert_eq!(
            recompute_chance_basis_points(&derivation("answer-space:3x1", 3, 1).unwrap()),
            Some(3_333)
        );
        assert_eq!(
            recompute_chance_basis_points(&derivation("answer-space:17x169", 17, 169).unwrap()),
            Some(0)
        );
        // Repair2 root 5: baseline chance is the CP lower95
        // floor, not the point estimate (1/300 point 33bp ->
        // lower95 1bp).
        assert_eq!(
            recompute_chance_basis_points(&ChanceSource::MeasuredRandomBaseline {
                n: 300,
                successes: 1,
                seed_start: 5,
                seed_end_exclusive: 305,
                provenance: None,
            }),
            Some(1)
        );
        // Seed range length != n, baseline n<200, zero options.
        assert_eq!(
            recompute_chance_basis_points(&ChanceSource::MeasuredRandomBaseline {
                n: 300,
                successes: 1,
                seed_start: 5,
                seed_end_exclusive: 304,
                provenance: None,
            }),
            None
        );
        assert_eq!(
            recompute_chance_basis_points(&derivation("answer-space:0x1", 0, 1).unwrap()),
            None
        );
        // Red C3/C5: options=1 with huge choices returns 10000bp
        // immediately (no hang); empty/short identifier refuses.
        assert_eq!(
            recompute_chance_basis_points(
                &derivation("answer-space:1x18446744073709551615", 1, u64::MAX).unwrap()
            ),
            Some(10_000)
        );
        assert_eq!(
            recompute_chance_basis_points(&derivation("", 17, 169).unwrap()),
            None
        );
        assert_eq!(
            recompute_chance_basis_points(&derivation("x", 17, 169).unwrap()),
            None
        );
        for (chance, source) in [
            (0, None),
            (100, derivation("answer-space:17x169", 17, 169)),
            (3_334, derivation("answer-space:3x1", 3, 1)),
        ] {
            let record = record_with(
                &["partial-read guessing"],
                vec![evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    400,
                    8,
                    chance,
                    source,
                )],
            );
            let r = leg_direct(record).unwrap_err();
            assert!(
                r.reasons.iter().any(|x| x.contains("chance")),
                "chance {chance}: {r:?}"
            );
        }
    }

    #[test]
    fn diverse2_cp_reference_and_exactly_at_bar_flip() {
        // Reference value (yellow AUDIT T7): 0/200 upper95 ~1.49%
        // so a silently broken CI fn cannot pass everything.
        let upper = clopper_pearson_upper_pct(0, 200);
        assert!((upper - 1.49).abs() < 0.01, "upper95 0/200 = {upper}");
        // FLIP (c): 16/200 chance 0 exactly at bar refuses.
        let record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                200,
                16,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        let r = leg_direct(record).unwrap_err();
        assert!(r.reasons.iter().any(|x| x.contains("upper95")), "{r:?}");
    }

    #[test]
    fn diverse2_attestation_missing_stale_reviewer_eq_refused() {
        // FLIP (d): missing attestation, stale fingerprint after
        // a field change, reviewer == declarant (incl. separator
        // variant) all refuse; name syntax alone never measures.
        let honest = || {
            record_with(
                &["partial-read guessing"],
                vec![evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    400,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                )],
            )
        };
        let mut record = honest();
        record.review = None;
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("attestation missing")),
            "{r:?}"
        );
        // Stale: change successes after attestation.
        let mut record = honest();
        let changed: Vec<AblationEvidence> = record
            .evidence
            .iter()
            .map(|ev| AblationEvidence {
                attacker_successes: ev.attacker_successes + 1,
                ..*ev
            })
            .collect();
        record.evidence = Box::leak(changed.into_boxed_slice());
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("fingerprint stale")),
            "{r:?}"
        );
        // Declarant swap after attestation is stale (red C4).
        let mut record = honest();
        record.declarant_id = Some("other-declarant");
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("fingerprint stale")),
            "{r:?}"
        );
        // Reviewer == declarant, and separator variant of it.
        for reviewer in [
            "fixture-declarant",
            "fixture declarant",
            "Fixture-Declarant",
        ] {
            let mut record = honest();
            record.review = Some(SemanticReview {
                reviewer_id: reviewer,
                fingerprint: record.review.unwrap().fingerprint,
            });
            assert!(leg_direct(record).is_err(), "reviewer {reviewer:?}");
        }
        // Concatenation-boundary pair: "ab"+"c" vs "a"+"bc" in
        // component/confound fields fingerprint differently.
        let mut a = honest();
        a.component = Some("planningab");
        a.confounds = &["cguessing"];
        let mut b = honest();
        b.component = Some("planninga");
        b.confounds = &["bcguessing"];
        assert_ne!(validity_fingerprint(&a), validity_fingerprint(&b));
        // Fixed test vector: fingerprint of the honest fixture
        // record is pinned (SHA-256, length-prefixed encoding;
        // repinned at diverse3, diverse3 repair1 (A11-A15
        // clauses), diverse3 repair2 (roots 1-5 clauses),
        // diverse4 (log-space regime + point-rate cap bar
        // version), and diverse5 (bounded fast-path point
        // summary + reflected-full CI wording + corrected work
        // formula bar version), so earlier attestations are
        // stale; value read from the leg's own output after
        // the encoding change, declared).
        assert_eq!(validity_fingerprint(&honest()), HONEST_FIXTURE_FINGERPRINT);
    }

    const HONEST_FIXTURE_FINGERPRINT: &str =
        "c51921025b7aca53d4c30fc2ac864fe41b0fe1630217dc83085cbfdac5dcc4ac";

    #[test]
    fn repair1_h1_same_attacker_disjoint_seeds_refused() {
        // FLIP (red held-out H1): same attacker, ADJACENT
        // disjoint seeds 5000..5400 / 5400..5800, two confounds
        // passed before repair1; now refuses regardless of seeds.
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "same attacker",
                    5_000,
                    400,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
                evidence_for(
                    "template shape guessing",
                    "same attacker",
                    5_400,
                    400,
                    7,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
            ],
        );
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("same attacker across confounds")),
            "{r:?}"
        );
        // Normalized variant, far-disjoint seeds: still refuses.
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "Same-Attacker",
                    5_000,
                    400,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
                evidence_for(
                    "template shape guessing",
                    "same attacker",
                    900_000,
                    400,
                    7,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
            ],
        );
        assert!(leg_direct(record).is_err());
        // Honest controls: distinct attackers on disjoint seeds
        // pass, and on identical seeds pass (existing control).
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    5_000,
                    400,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
                evidence_for(
                    "template shape guessing",
                    "template attacker",
                    5_400,
                    400,
                    7,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
            ],
        );
        assert!(leg_direct(record).is_ok());
    }

    #[test]
    fn repair1_h2_baseline_disjoint_from_all_evidence() {
        // FLIP (red held-out H2): confound A's baseline seeds
        // 9000..9400 sit exactly on confound B's evidence seeds;
        // own-confound disjointness held, leg passed before
        // repair1; now refuses.
        let baseline = |seed_start: u64| {
            Some(ChanceSource::MeasuredRandomBaseline {
                n: 400,
                successes: 4,
                seed_start,
                seed_end_exclusive: seed_start + 400,
                provenance: None,
            })
        };
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    5_000,
                    400,
                    8,
                    34,
                    baseline(9_000),
                ),
                evidence_for(
                    "template shape guessing",
                    "template attacker",
                    9_000,
                    400,
                    7,
                    34,
                    baseline(20_000),
                ),
            ],
        );
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("disjoint from every")),
            "{r:?}"
        );
        // Overlap by one seed with the OTHER confound's evidence
        // also refuses (boundary exact).
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    5_000,
                    400,
                    8,
                    34,
                    baseline(8_601),
                ),
                evidence_for(
                    "template shape guessing",
                    "template attacker",
                    9_000,
                    400,
                    7,
                    34,
                    baseline(20_000),
                ),
            ],
        );
        assert!(leg_direct(record).is_err());
        // Honest control: baselines adjacent (touching) to every
        // evidence range pass.
        let record = record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    5_000,
                    400,
                    8,
                    34,
                    baseline(8_600),
                ),
                evidence_for(
                    "template shape guessing",
                    "template attacker",
                    9_000,
                    400,
                    7,
                    34,
                    baseline(9_400),
                ),
            ],
        );
        assert!(leg_direct(record).is_ok());
    }

    #[test]
    fn repair1_h3_ci_fast_exact_and_work_bounded() {
        // Fast CDF-at-bar decision == product CP-upper decision
        // on a grid spanning pass/refuse boundaries (no epsilon
        // weakening: same bar, same 0.05 level).
        let grid: &[(u64, u64, u32)] = &[
            (0, 200, 800),
            (9, 200, 800),
            (10, 200, 800),
            (16, 200, 800),
            (8, 400, 800),
            (25, 500, 800),
            (32, 500, 800),
            (80, 200, 5_000),
            (90, 200, 5_000),
            (100, 200, 5_000),
            (100, 1_000, 1_200),
            (110, 1_000, 1_200),
            (700, 10_000, 800),
            (800, 10_000, 800),
        ];
        let (mut passes, mut refuses) = (0u32, 0u32);
        for &(k, n, bar_bp) in grid {
            let fast_pass =
                binomial_cdf_le(k, n, bar_bp as f64 / FULL_BP as f64, 0.05) <= 0.05 * (1.0 - 1e-7);
            let cp_pass = clopper_pearson_upper_pct(k, n) <= bar_bp as f64 / 100.0;
            assert_eq!(fast_pass, cp_pass, "k={k} n={n} bar_bp={bar_bp}");
            if fast_pass {
                passes += 1;
            } else {
                refuses += 1;
            }
        }
        assert!(passes > 0 && refuses > 0, "grid {passes}/{refuses}");

        // Timing (red held-out H3): n=1,000,000 at the declared
        // bound, successes=430,000, chance 4199bp sourced by
        // baseline 96/200 CP lower95 (repair2 root 5; point
        // 4800bp no longer recomputes), bar 4399bp. Old CI:
        // 33.8s optimized for ONE confound. Now the whole leg
        // must finish far inside 5s even in a debug build,
        // with the same PASS.
        let big = |successes: u64| {
            record_with(
                &["partial-read guessing"],
                vec![evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    0,
                    1_000_000,
                    successes,
                    4_199,
                    Some(ChanceSource::MeasuredRandomBaseline {
                        n: 200,
                        successes: 96,
                        seed_start: 2_000_000,
                        seed_end_exclusive: 2_000_200,
                        provenance: None,
                    }),
                )],
            )
        };
        let start = std::time::Instant::now();
        assert!(leg_direct(big(430_000)).is_ok());
        let red_case = start.elapsed();
        // Near-boundary honest pass (CDF at bar ~2.3%, full
        // smaller-tail sum, no underflow shortcut) and a
        // near-boundary refuse (CDF ~15.9%).
        let start = std::time::Instant::now();
        assert!(leg_direct(big(438_900)).is_ok());
        let near_pass = start.elapsed();
        let start = std::time::Instant::now();
        assert!(leg_direct(big(439_400)).is_err());
        let near_refuse = start.elapsed();
        println!(
            "repair1 H3 timing: red_case={red_case:?} near_pass={near_pass:?} \
             near_refuse={near_refuse:?}"
        );
        assert!(red_case.as_secs() < 5, "red case {red_case:?}");
        assert!(near_pass.as_secs() < 5, "near pass {near_pass:?}");
        assert!(near_refuse.as_secs() < 5, "near refuse {near_refuse:?}");

        // Confound-count bound: 33 confounds/evidence records
        // refuse fast (before any CI work), however large each
        // n is; exactly MAX_CONFOUNDS honest confounds pass.
        let make = |count: usize, n: u64, successes: u64| {
            let confounds: Vec<&'static str> = (0..count)
                .map(|i| &*Box::leak(format!("confound number {i}").into_boxed_str()))
                .collect();
            let confounds: &'static [&'static str] = Box::leak(confounds.into_boxed_slice());
            let evidence: Vec<AblationEvidence> = confounds
                .iter()
                .enumerate()
                .map(|(i, c)| {
                    let attacker: &'static str =
                        Box::leak(format!("attacker number {i}").into_boxed_str());
                    evidence_for(
                        c,
                        attacker,
                        1_000,
                        n,
                        successes,
                        0,
                        derivation("answer-space:17x169", 17, 169),
                    )
                })
                .collect();
            record_with(confounds, evidence)
        };
        let start = std::time::Instant::now();
        let r = leg_direct(make(MAX_CONFOUNDS + 1, 1_000_000, 480_000)).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("CI work bound")),
            "{r:?}"
        );
        assert!(start.elapsed().as_secs() < 5);
        assert!(leg_direct(make(MAX_CONFOUNDS, 400, 8)).is_ok());
    }

    #[test]
    fn repair2_baseline_baseline_overlap_refused() {
        // FLIP (red REATTACK2 2.1): confound A baseline seeds
        // 30000..30400, confound B baseline 30200..30600
        // (overlap 200), both disjoint from all evidence,
        // chance 34bp each (4/400 CP lower95), PASSED before
        // repair2; now refuses.
        // Identically shared baseline refuses too (was residual
        // R2). Honest touching baselines pass.
        let baseline = |seed_start: u64| {
            Some(ChanceSource::MeasuredRandomBaseline {
                n: 400,
                successes: 4,
                seed_start,
                seed_end_exclusive: seed_start + 400,
                provenance: None,
            })
        };
        let make = |a_base: u64, b_base: u64| {
            record_with(
                &["partial-read guessing", "template shape guessing"],
                vec![
                    evidence_for(
                        "partial-read guessing",
                        "partial-read attacker",
                        5_000,
                        400,
                        8,
                        34,
                        baseline(a_base),
                    ),
                    evidence_for(
                        "template shape guessing",
                        "template attacker",
                        9_000,
                        400,
                        7,
                        34,
                        baseline(b_base),
                    ),
                ],
            )
        };
        let r = leg_direct(make(30_000, 30_200)).unwrap_err();
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("baselines must be disjoint from each other")),
            "{r:?}"
        );
        assert_eq!(r.verdict, Some(Verdict::Fail));
        // One-seed overlap and identical sharing refuse.
        assert!(leg_direct(make(30_000, 30_399)).is_err());
        assert!(leg_direct(make(30_000, 30_000)).is_err());
        // Honest controls: touching (adjacent) baselines pass,
        // and far-disjoint baselines pass.
        assert!(leg_direct(make(30_000, 30_400)).is_ok());
        assert!(leg_direct(make(30_400, 30_000)).is_ok());
        assert!(leg_direct(make(30_000, 40_000)).is_ok());
    }

    #[test]
    fn repair2_name_length_capped_and_fast() {
        // FLIP (red REATTACK2 2.2): 32 confounds with 100KB
        // confound/attacker names, honest otherwise, PASSED in
        // 47.2s wall optimized before repair2 (repeated
        // normalization of unbounded strings). Now refuses by
        // `.len()` before any normalization/fingerprint work.
        let long_confounds: Vec<&'static str> = (0..MAX_CONFOUNDS)
            .map(|i| &*Box::leak(format!("confound{i} {}", "a".repeat(100_000)).into_boxed_str()))
            .collect();
        let long_confounds: &'static [&'static str] = Box::leak(long_confounds.into_boxed_slice());
        let evidence: Vec<AblationEvidence> = long_confounds
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let attacker: &'static str =
                    Box::leak(format!("attacker{i} {}", "b".repeat(100_000)).into_boxed_str());
                evidence_for(
                    c,
                    attacker,
                    1_000,
                    400,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                )
            })
            .collect();
        // Fingerprint deliberately unbound: the length bound
        // must fire before fingerprint hashing is even reached.
        let record = BranchValidity {
            branch: "noise",
            component: Some("planning"),
            declarant_id: Some("fixture-declarant"),
            confounds: long_confounds,
            evidence: Box::leak(evidence.into_boxed_slice()),
            review: Some(SemanticReview {
                reviewer_id: "fixture-reviewer",
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let start = std::time::Instant::now();
        let r = leg_direct(record).unwrap_err();
        let elapsed = start.elapsed();
        println!("repair2 2.2 long-name refusal elapsed={elapsed:?}");
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("name-length work bound")),
            "reasons must name the length bound"
        );
        assert_eq!(r.verdict, Some(Verdict::Fail));
        assert!(elapsed.as_secs() < 5, "long-name refusal {elapsed:?}");

        // Every name field is capped: overlong component,
        // declarant, reviewer, attacker, or identifier refuses;
        // identifier recompute refuses by length alone.
        let over: &'static str =
            Box::leak("a".repeat(MAX_DECLARATION_NAME_LEN + 1).into_boxed_str());
        let mut record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                400,
                8,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        record.component = Some(over);
        assert!(leg_direct(record).is_err(), "overlong component");
        let over_id: &'static str =
            Box::leak("a".repeat(MAX_SOURCE_IDENTIFIER_LEN + 1).into_boxed_str());
        assert_eq!(
            recompute_chance_basis_points(&derivation(over_id, 17, 169).unwrap()),
            None,
            "overlong identifier recomputes to None"
        );
        let record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                400,
                8,
                0,
                derivation(over_id, 17, 169),
            )],
        );
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("chance-source identifier length")),
            "{r:?}"
        );

        // Honest control at exactly the cap passes: component,
        // confound, attacker, declarant and reviewer exactly
        // MAX bytes, distinct names (diverse3: the derivation
        // identifier is canonical, so it cannot be at cap).
        let at_cap = |ch: char| -> &'static str {
            Box::leak(
                ch.to_string()
                    .repeat(MAX_DECLARATION_NAME_LEN)
                    .into_boxed_str(),
            )
        };
        let confound = at_cap('b');
        let confounds: &'static [&'static str] = Box::leak(vec![confound].into_boxed_slice());
        let mut record = record_with(
            confounds,
            vec![evidence_for(
                confound,
                at_cap('c'),
                1_000,
                400,
                8,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        record.component = Some(at_cap('a'));
        record.declarant_id = Some(at_cap('e'));
        record.review = Some(SemanticReview {
            reviewer_id: at_cap('f'),
            fingerprint: "",
        });
        let fingerprint: &'static str = Box::leak(validity_fingerprint(&record).into_boxed_str());
        record.review = Some(SemanticReview {
            reviewer_id: at_cap('f'),
            fingerprint,
        });
        assert!(leg_direct(record).is_ok(), "at-cap honest names pass");
    }

    #[test]
    fn repair2_over_cap_verdict_unknown_when_no_evidence() {
        // FLIP (red REATTACK2 2.3): 33 confounds, status
        // Unmeasured, zero evidence refused with verdict Fail
        // before repair2; nothing measured is Unknown, and the
        // cheap status/source defects are named, not masked.
        let confounds: Vec<&'static str> = (0..=MAX_CONFOUNDS)
            .map(|i| &*Box::leak(format!("confound number {i}").into_boxed_str()))
            .collect();
        let confounds: &'static [&'static str] = Box::leak(confounds.into_boxed_slice());
        let record = BranchValidity {
            branch: "noise",
            component: None,
            declarant_id: None,
            confounds,
            evidence: &[],
            review: None,
            status: ValidityStatus::Unmeasured,
        };
        // Caller-constructed (not in registry) + wrong branch
        // requested: both cheap defects named beside the bound.
        let registry = [unmeasured("noise")];
        let r = validity_leg_on("mixed", &record, &registry).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Unknown), "{r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("CI work bound")),
            "{r:?}"
        );
        assert!(
            r.reasons.iter().any(|x| x.contains("source-binding")),
            "{r:?}"
        );
        assert!(
            r.reasons.iter().any(|x| x.contains("different branch")),
            "{r:?}"
        );
        assert!(r.reasons.iter().any(|x| x.contains("Unmeasured")), "{r:?}");
        // DeclaredOnly with zero evidence is likewise Unknown.
        let mut declared = record;
        declared.status = ValidityStatus::DeclaredOnly;
        let r = leg_direct(declared).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Unknown), "{r:?}");
        // Over-cap WITH evidence stays Fail (invalid as
        // measured), and overlong-name with no evidence is
        // Unknown by the same rule.
        let evidence: Vec<AblationEvidence> = confounds
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let attacker: &'static str =
                    Box::leak(format!("attacker number {i}").into_boxed_str());
                evidence_for(
                    c,
                    attacker,
                    1_000,
                    400,
                    8,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                )
            })
            .collect();
        let mut measured_over = record;
        measured_over.status = ValidityStatus::Measured;
        measured_over.evidence = Box::leak(evidence.into_boxed_slice());
        let r = leg_direct(measured_over).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        let over: &'static str =
            Box::leak("a".repeat(MAX_DECLARATION_NAME_LEN + 1).into_boxed_str());
        let long_no_evidence = BranchValidity {
            branch: "noise",
            component: Some(over),
            declarant_id: None,
            confounds: &["partial-read guessing"],
            evidence: &[],
            review: None,
            status: ValidityStatus::Unmeasured,
        };
        let r = leg_direct(long_no_evidence).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Unknown), "{r:?}");
    }

    // ---- Diverse3 flips (yellow lock §1/§2/§4) ----
    // Declared flip scope: verdict-table, CI-wording, masking
    // and provenance tests below fail on the diverse2 semantics
    // where the old code had a verdict/reason to compare
    // (Measured declaration-only defects were Unknown, partial
    // CDF was labelled exact, overlap/stale were masked);
    // provenance fields did not exist in diverse2, so those
    // tests are new-field tests, not old-code flips.

    fn honest_record() -> BranchValidity {
        record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                400,
                8,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        )
    }

    #[test]
    fn diverse3_verdict_table_continuity_pins() {
        // Measured / 1 confound / no evidence = Fail.
        let r = leg_direct(record_with(&["partial-read guessing"], vec![])).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        // Measured / 33 confounds / no evidence = Fail (adding
        // the 33rd confound must not flip Fail -> Unknown).
        let confounds: Vec<&'static str> = (0..=MAX_CONFOUNDS)
            .map(|i| leak_str(format!("confound number {i}")))
            .collect();
        let confounds: &'static [&'static str] = Box::leak(confounds.into_boxed_slice());
        let r = leg_direct(record_with(confounds, vec![])).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("further checks not evaluated (work bound)")),
            "{r:?}"
        );
        // Measured / overlong component / no evidence = Fail.
        let mut record = record_with(&["partial-read guessing"], vec![]);
        record.component = Some(leak_str("a".repeat(MAX_DECLARATION_NAME_LEN + 1)));
        let r = leg_direct(record).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        // Unmeasured / passing evidence = Unknown; adding an
        // overlong name must not flip Unknown -> Fail.
        let mut record = honest_record();
        record.status = ValidityStatus::Unmeasured;
        let r = leg_direct(rebind_fingerprint(record)).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Unknown), "{r:?}");
        let mut record = honest_record();
        record.status = ValidityStatus::Unmeasured;
        record.component = Some(leak_str("a".repeat(MAX_DECLARATION_NAME_LEN + 1)));
        let r = leg_direct(record).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Unknown), "{r:?}");
        // DeclaredOnly with over-bar evidence = Unknown, with
        // the over-bar defect still named.
        let mut record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                200,
                34,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        record.status = ValidityStatus::DeclaredOnly;
        let r = leg_direct(rebind_fingerprint(record)).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Unknown), "{r:?}");
        assert!(r.reasons.iter().any(|x| x.contains("above bar")), "{r:?}");
        // Measured declaration/attestation defects, evidence
        // otherwise passing: Fail each.
        let restating = record_with(
            &["planning"],
            vec![evidence_for(
                "planning",
                "partial-read attacker",
                1_000,
                400,
                8,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        let mut invalid_component = honest_record();
        invalid_component.component = Some("x");
        let mut invalid_reviewer = honest_record();
        invalid_reviewer.review = Some(SemanticReview {
            reviewer_id: "x",
            fingerprint: "",
        });
        let mut missing_declarant = honest_record();
        missing_declarant.declarant_id = None;
        let mut missing_attestation = honest_record();
        missing_attestation.review = None;
        for (label, record) in [
            ("restating confound", restating),
            ("invalid component", rebind_fingerprint(invalid_component)),
            ("invalid reviewer", rebind_fingerprint(invalid_reviewer)),
            ("missing declarant", rebind_fingerprint(missing_declarant)),
            ("missing attestation", missing_attestation),
        ] {
            let r = leg_direct(record).unwrap_err();
            assert_eq!(r.verdict, Some(Verdict::Fail), "{label}: {r:?}");
        }
        // Source-binding only = Fail (claim as presented).
        let fabricated = honest_record();
        let registry = [honest_record()];
        let r = validity_leg_on("noise", &fabricated, &registry).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        assert_eq!(r.reasons.len(), 1, "{r:?}");
        assert!(r.reasons[0].contains("source-binding"), "{r:?}");
        // Branch-mismatch only = Fail.
        let registry = [honest_record()];
        let r = validity_leg_on("mixed", &registry[0], &registry).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("bound to branch")),
            "{r:?}"
        );
        // Shipped registry: Unknown per leg (Unmeasured 11/11),
        // headline aggregate fail 11/11 refused is headline's.
        for branch in REQUIRED_BRANCHES {
            let r = validity_leg(branch).unwrap_err();
            assert_eq!(r.verdict, Some(Verdict::Unknown), "{branch}: {r:?}");
        }
    }

    #[test]
    fn diverse3_ci_wording_and_reason_masking() {
        // 16/200 at 8%: partial sum labelled partial, never an
        // exact CDF claim (true CDF 56.6020%, partial 10.3438%).
        let record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                200,
                16,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        let r = leg_direct(record).unwrap_err();
        let ci = r
            .reasons
            .iter()
            .find(|x| x.contains("upper95"))
            .expect("CI reason named");
        assert!(ci.contains("partial binomial CDF sum already"), "{ci}");
        assert!(ci.contains("10.34376796%"), "{ci}");
        assert!(ci.contains("full CDF >= partial"), "{ci}");
        assert!(!ci.contains("binomial CDF at bar"), "{ci}");
        // Guard-band refusal wording: no "> 5.00%" fact claim.
        let guard = ci_refusal_reason(
            9,
            200,
            800,
            0.05 * (1.0 - 5e-8),
            "partial-read guessing",
            "noise",
        )
        .expect("guard refusal");
        assert!(guard.contains("guard-band refusal"), "{guard}");
        assert!(!guard.contains("> 5.00%"), "{guard}");
        // Repair1 CI rounding: 8 decimals, so the guard value
        // 4.99999975% never prints as the 5.00% threshold.
        assert!(guard.contains("4.99999975%"), "{guard}");
        let just_above =
            ci_refusal_reason(9, 200, 800, 0.050000001, "partial-read guessing", "noise")
                .expect("partial refusal");
        assert!(just_above.contains("5.00000010% > 5.00%"), "{just_above}");
        assert!(ci_refusal_reason(0, 200, 800, 0.001, "c", "noise").is_none());
        // Masking combo: overlong + baseline overlap + stale
        // fingerprint on the fast path: bound and overlong
        // named, rest explicitly declared not evaluated.
        let mut record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                5_000,
                400,
                8,
                34,
                Some(ChanceSource::MeasuredRandomBaseline {
                    n: 400,
                    successes: 4,
                    seed_start: 5_000,
                    seed_end_exclusive: 5_400,
                    provenance: None,
                }),
            )],
        );
        record.component = Some(leak_str("a".repeat(MAX_DECLARATION_NAME_LEN + 1)));
        let r = leg_direct(record).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("component name length")),
            "{r:?}"
        );
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("further checks not evaluated (work bound)")),
            "{r:?}"
        );
        // Overlap + non-recomputing chance: both named.
        let record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                5_000,
                400,
                8,
                999,
                Some(ChanceSource::MeasuredRandomBaseline {
                    n: 400,
                    successes: 4,
                    seed_start: 5_000,
                    seed_end_exclusive: 5_400,
                    provenance: None,
                }),
            )],
        );
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("disjoint from every evidence")),
            "{r:?}"
        );
        assert!(
            r.reasons.iter().any(|x| x.contains("does not recompute")),
            "{r:?}"
        );
        // Missing declarant + stale fingerprint: both named.
        let mut record = honest_record();
        record.declarant_id = None;
        record.review = Some(SemanticReview {
            reviewer_id: "fixture-reviewer",
            fingerprint: leak_str("0".repeat(64)),
        });
        let r = leg_direct(record).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("declarant id missing")),
            "{r:?}"
        );
        assert!(
            r.reasons.iter().any(|x| x.contains("fingerprint stale")),
            "{r:?}"
        );
    }

    #[test]
    fn diverse3_provenance_flips_and_honest_fixture() {
        // Honest provenance-complete fixture passes the test
        // leg, labelled fixture/self-attested; shipped stays
        // Unmeasured.
        assert!(leg_direct(honest_record()).is_ok());
        assert_eq!(
            current_validity("noise").map(|r| r.status),
            Some(ValidityStatus::Unmeasured)
        );
        // Missing ablation provenance refuses.
        let mut ev = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        ev.provenance = None;
        let r = leg_direct(record_with(&["partial-read guessing"], vec![ev])).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("provenance missing")),
            "{r:?}"
        );
        // Run-digest mismatch refuses.
        let mut ev = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        if let Some(prov) = &mut ev.provenance {
            prov.run_digest = leak_str(engine_core::sha256_hex(b"not the digest"));
        }
        let r = leg_direct(record_with(&["partial-read guessing"], vec![ev])).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("run digest mismatch")),
            "{r:?}"
        );
        // Alias: distinct attacker ids, same attacker code
        // fingerprint under two confounds refuses.
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "totally different attacker",
            1_000,
            400,
            4,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        if let (Some(p1), Some(p2)) = (ev1.provenance, &mut ev2.provenance) {
            p2.attacker_code_fingerprint = p1.attacker_code_fingerprint;
        }
        let ev2 = fill_evidence_provenance("noise", ev2);
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, ev2],
        ))
        .unwrap_err();
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("attacker code fingerprint")),
            "{r:?}"
        );
        // Shared run digest across confounds refuses.
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "template attacker",
            1_000,
            400,
            4,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        if let (Some(p1), Some(p2)) = (ev1.provenance, &mut ev2.provenance) {
            p2.run_digest = p1.run_digest;
        }
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, ev2],
        ))
        .unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("shares run digest")),
            "{r:?}"
        );
        // Runner = declarant and runner = reviewer refuse.
        for runner in ["fixture-declarant", "fixture-reviewer"] {
            let mut ev = evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                400,
                8,
                0,
                derivation("answer-space:17x169", 17, 169),
            );
            if let Some(prov) = &mut ev.provenance {
                prov.runner_id = runner;
            }
            let ev = fill_evidence_provenance("noise", ev);
            let r = leg_direct(record_with(&["partial-read guessing"], vec![ev])).unwrap_err();
            assert!(
                r.reasons.iter().any(|x| x.contains("pairwise distinct")),
                "runner {runner}: {r:?}"
            );
        }
        // Non-canonical derivation identifiers refuse.
        for identifier in ["........abc", "12345 abc", "answer-space:17-options"] {
            assert_eq!(
                recompute_chance_basis_points(&derivation(identifier, 17, 169).unwrap()),
                None,
                "{identifier}"
            );
        }
        assert_eq!(
            recompute_chance_basis_points(&derivation("answer-space:17x169", 17, 169).unwrap()),
            Some(0)
        );
        // Baseline without provenance refuses.
        let mut ev = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            34,
            Some(ChanceSource::MeasuredRandomBaseline {
                n: 400,
                successes: 4,
                seed_start: 20_000,
                seed_end_exclusive: 20_400,
                provenance: None,
            }),
        );
        if let Some(ChanceSource::MeasuredRandomBaseline { provenance, .. }) = &mut ev.chance_source
        {
            *provenance = None;
        }
        let digest = recompute_run_digest("noise", &ev).expect("ablation provenance");
        if let Some(prov) = &mut ev.provenance {
            prov.run_digest = leak_str(digest);
        }
        let r = leg_direct(record_with(&["partial-read guessing"], vec![ev])).unwrap_err();
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("measured-baseline provenance missing")),
            "{r:?}"
        );
    }

    #[test]
    fn diverse3_repair1_a11_a15_and_first_only_masking() {
        // Rebind baseline + ablation digests after mutating a
        // provenance field (honest-field attacks: digests are
        // recomputed correctly, only the cross-field
        // inconsistency is the defect).
        fn rebind_digests(mut ev: AblationEvidence) -> AblationEvidence {
            if let Some(source) = ev.chance_source {
                if let Some(digest) = recompute_baseline_run_digest("noise", ev.confound, &source) {
                    if let Some(ChanceSource::MeasuredRandomBaseline {
                        provenance: Some(bp),
                        ..
                    }) = &mut ev.chance_source
                    {
                        bp.run_digest = leak_str(digest);
                    }
                }
            }
            let digest = recompute_run_digest("noise", &ev).expect("ablation provenance");
            if let Some(prov) = &mut ev.provenance {
                prov.run_digest = leak_str(digest);
            }
            ev
        }
        fn baseline_source(n: u64, successes: u64, seed_start: u64) -> Option<ChanceSource> {
            Some(ChanceSource::MeasuredRandomBaseline {
                n,
                successes,
                seed_start,
                seed_end_exclusive: seed_start + n,
                provenance: None,
            })
        }
        let count = |r: &HeadlineRefusal, needle: &str| {
            r.reasons.iter().filter(|x| x.contains(needle)).count()
        };

        // A11: same outcomes hash, different seeds/successes.
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "template attacker",
            5_000,
            400,
            9,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        if let (Some(p1), Some(p2)) = (ev1.provenance, &mut ev2.provenance) {
            p2.outcomes_hash = p1.outcomes_hash;
        }
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, rebind_digests(ev2)],
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        assert_eq!(count(&r, "reuses outcomes hash"), 1, "{r:?}");
        // Honest guard: identical outcomes hash with identical
        // (seed range, n, successes) does not refuse.
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "template attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        if let (Some(p1), Some(p2)) = (ev1.provenance, &mut ev2.provenance) {
            p2.outcomes_hash = p1.outcomes_hash;
        }
        assert!(leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, rebind_digests(ev2)],
        ))
        .is_ok());

        // A12: baseline attacker code == ablation attacker code
        // (red numbers: baseline 4000/10000, ablation 40%;
        // declared chance is its CP lower95, 3919bp).
        let mut ev = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            10_000,
            4_000,
            3_919,
            baseline_source(10_000, 4_000, 100_000),
        );
        if let (
            Some(ap),
            Some(ChanceSource::MeasuredRandomBaseline {
                provenance: Some(bp),
                ..
            }),
        ) = (ev.provenance, &mut ev.chance_source)
        {
            bp.attacker_code_fingerprint = ap.attacker_code_fingerprint;
        }
        let r = leg_direct(record_with(
            &["partial-read guessing"],
            vec![rebind_digests(ev)],
        ))
        .unwrap_err();
        assert_eq!(
            count(&r, "baseline must not be the ablation attacker"),
            1,
            "{r:?}"
        );

        // A13: baseline generator params + scorer mismatch.
        let mut ev = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            34,
            baseline_source(400, 4, 20_000),
        );
        if let Some(ChanceSource::MeasuredRandomBaseline {
            provenance: Some(bp),
            ..
        }) = &mut ev.chance_source
        {
            bp.generator_params = "family=tiny;width=1;height=1";
            bp.scorer_id = "fixture-scorer:verdict==0.5";
        }
        let r = leg_direct(record_with(
            &["partial-read guessing"],
            vec![rebind_digests(ev)],
        ))
        .unwrap_err();
        assert_eq!(count(&r, "does not match its ablation"), 2, "{r:?}");

        // A14: baseline outcomes hash == ablation outcomes hash
        // over disjoint seed ranges.
        let mut ev = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            34,
            baseline_source(400, 4, 20_000),
        );
        if let (
            Some(ap),
            Some(ChanceSource::MeasuredRandomBaseline {
                provenance: Some(bp),
                ..
            }),
        ) = (ev.provenance, &mut ev.chance_source)
        {
            bp.outcomes_hash = ap.outcomes_hash;
        }
        let r = leg_direct(record_with(
            &["partial-read guessing"],
            vec![rebind_digests(ev)],
        ))
        .unwrap_err();
        assert_eq!(count(&r, "measured-baseline outcomes"), 1, "{r:?}");

        // A15: two baselines, same outcomes hash, disjoint seeds.
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            34,
            baseline_source(400, 4, 20_000),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "template attacker",
            5_000,
            400,
            4,
            34,
            baseline_source(400, 4, 30_000),
        );
        let first_baseline_outcomes = match ev1.chance_source {
            Some(ChanceSource::MeasuredRandomBaseline {
                provenance: Some(bp),
                ..
            }) => bp.outcomes_hash,
            _ => unreachable!(),
        };
        if let Some(ChanceSource::MeasuredRandomBaseline {
            provenance: Some(bp),
            ..
        }) = &mut ev2.chance_source
        {
            bp.outcomes_hash = first_baseline_outcomes;
        }
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, rebind_digests(ev2)],
        ))
        .unwrap_err();
        assert_eq!(
            count(&r, "reuses the measured-baseline outcomes hash"),
            1,
            "{r:?}"
        );

        // First-only masking: duplicate confound x3 names both
        // duplicate instances; baseline overlapping two evidence
        // ranges names both overlaps.
        let r = leg_direct(record_with(
            &[
                "partial-read guessing",
                "partial-read guessing",
                "partial-read guessing",
            ],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                400,
                8,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        ))
        .unwrap_err();
        assert_eq!(count(&r, "duplicate named confound"), 2, "{r:?}");
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    5_000,
                    400,
                    8,
                    49,
                    baseline_source(800, 8, 5_000),
                ),
                evidence_for(
                    "template shape guessing",
                    "template attacker",
                    5_400,
                    400,
                    4,
                    0,
                    derivation("answer-space:17x169", 17, 169),
                ),
            ],
        ))
        .unwrap_err();
        assert_eq!(count(&r, "overlaps evidence seeds"), 2, "{r:?}");

        // M4/M5 honest pool-match chance (floor): 1/26, 1/32.
        assert_eq!(
            recompute_chance_basis_points(&derivation("answer-space:26x1", 26, 1).unwrap()),
            Some(384)
        );
        assert_eq!(
            recompute_chance_basis_points(&derivation("answer-space:32x1", 32, 1).unwrap()),
            Some(312)
        );
    }

    #[test]
    fn diverse3_repair2_roots2_5_and_root1_scope() {
        // Red re-attack B3-B9/B19 shapes (honest fields, digests
        // rebound correctly; only the cross-field inconsistency
        // or inflated baseline is the defect), plus honest
        // controls and the root-1 scope pin.
        fn rebind_digests(mut ev: AblationEvidence) -> AblationEvidence {
            if let Some(source) = ev.chance_source {
                if let Some(digest) = recompute_baseline_run_digest("noise", ev.confound, &source) {
                    if let Some(ChanceSource::MeasuredRandomBaseline {
                        provenance: Some(bp),
                        ..
                    }) = &mut ev.chance_source
                    {
                        bp.run_digest = leak_str(digest);
                    }
                }
            }
            let digest = recompute_run_digest("noise", &ev).expect("ablation provenance");
            if let Some(prov) = &mut ev.provenance {
                prov.run_digest = leak_str(digest);
            }
            ev
        }
        fn baseline_source(n: u64, successes: u64, seed_start: u64) -> Option<ChanceSource> {
            Some(ChanceSource::MeasuredRandomBaseline {
                n,
                successes,
                seed_start,
                seed_end_exclusive: seed_start + n,
                provenance: None,
            })
        }
        fn other_hash(label: &str) -> &'static str {
            leak_str(engine_core::sha256_hex(label.as_bytes()))
        }
        let count = |r: &HeadlineRefusal, needle: &str| {
            r.reasons.iter().filter(|x| x.contains(needle)).count()
        };
        // Honest baseline-sourced evidence, chance 34bp =
        // CP lower95 of 4/400.
        let honest = |confound: &'static str, attacker: &'static str, seed: u64, base_seed: u64| {
            evidence_for(
                confound,
                attacker,
                seed,
                400,
                8,
                34,
                baseline_source(400, 4, base_seed),
            )
        };

        // Root 2 / B3: baseline code_fingerprint from another
        // code version refuses; B4: baseline pre-registration
        // differs refuses. Each named once.
        for field in ["code", "prereg"] {
            let mut ev = honest(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                20_000,
            );
            if let Some(ChanceSource::MeasuredRandomBaseline {
                provenance: Some(bp),
                ..
            }) = &mut ev.chance_source
            {
                if field == "code" {
                    bp.code_fingerprint = other_hash("other code version");
                } else {
                    bp.pre_registration_hash = other_hash("other pre-registration");
                }
            }
            let r = leg_direct(record_with(
                &["partial-read guessing"],
                vec![rebind_digests(ev)],
            ))
            .unwrap_err();
            assert_eq!(r.verdict, Some(Verdict::Fail), "{field}: {r:?}");
            assert_eq!(
                count(&r, "across all ablation and baseline runs required"),
                1,
                "{field}: {r:?}"
            );
        }
        // Root 2 / B5: two ablations differing in both fields.
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            8,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "template attacker",
            5_000,
            400,
            4,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        if let Some(prov) = &mut ev2.provenance {
            prov.code_fingerprint = other_hash("ev2 code");
            prov.pre_registration_hash = other_hash("ev2 prereg");
        }
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, rebind_digests(ev2)],
        ))
        .unwrap_err();
        assert_eq!(
            count(&r, "across all ablation and baseline runs required"),
            2,
            "{r:?}"
        );
        // Root 2 / B19: every run after the first differs in
        // both fields (2 confounds, 4 runs): 3 runs x 2 fields
        // named, no first-only masking.
        let mut ev1 = honest(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            20_000,
        );
        if let Some(ChanceSource::MeasuredRandomBaseline {
            provenance: Some(bp),
            ..
        }) = &mut ev1.chance_source
        {
            bp.code_fingerprint = other_hash("base1 code");
            bp.pre_registration_hash = other_hash("base1 prereg");
        }
        let mut ev2 = honest(
            "template shape guessing",
            "template attacker",
            5_000,
            30_000,
        );
        if let Some(prov) = &mut ev2.provenance {
            prov.code_fingerprint = other_hash("abl2 code");
            prov.pre_registration_hash = other_hash("abl2 prereg");
        }
        if let Some(ChanceSource::MeasuredRandomBaseline {
            provenance: Some(bp),
            ..
        }) = &mut ev2.chance_source
        {
            bp.code_fingerprint = other_hash("base2 code");
            bp.pre_registration_hash = other_hash("base2 prereg");
        }
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![rebind_digests(ev1), rebind_digests(ev2)],
        ))
        .unwrap_err();
        assert_eq!(
            count(&r, "across all ablation and baseline runs required"),
            6,
            "{r:?}"
        );
        // Honest control: shared code/pre-registration across
        // 2 ablations + 2 baselines passes.
        assert!(leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![
                honest(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    20_000
                ),
                honest(
                    "template shape guessing",
                    "template attacker",
                    5_000,
                    30_000
                ),
            ],
        ))
        .is_ok());

        // Root 3 / B6: identical outcomes hash + identical
        // (seeds, n=10000, successes=4000) across ablations
        // whose generator params/scorer differ (each baseline
        // matching its own ablation) refuses.
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            10_000,
            4_000,
            3_919,
            baseline_source(10_000, 4_000, 100_000),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "template attacker",
            1_000,
            10_000,
            4_000,
            3_919,
            baseline_source(10_000, 4_000, 200_000),
        );
        let first_outcomes = ev1.provenance.expect("provenance").outcomes_hash;
        if let Some(prov) = &mut ev2.provenance {
            prov.outcomes_hash = first_outcomes;
            prov.generator_params = "family=other;width=13;height=13";
            prov.scorer_id = "fixture-scorer:verdict==0.5";
        }
        if let Some(ChanceSource::MeasuredRandomBaseline {
            provenance: Some(bp),
            ..
        }) = &mut ev2.chance_source
        {
            bp.generator_params = "family=other;width=13;height=13";
            bp.scorer_id = "fixture-scorer:verdict==0.5";
        }
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, rebind_digests(ev2)],
        ))
        .unwrap_err();
        assert_eq!(count(&r, "reuses outcomes hash"), 1, "{r:?}");

        // Root 4 / B7: two baselines, same attacker code
        // fingerprint, different outcomes, disjoint seeds.
        let ev1 = honest(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            20_000,
        );
        let mut ev2 = honest(
            "template shape guessing",
            "template attacker",
            5_000,
            30_000,
        );
        let first_baseline_code = match ev1.chance_source {
            Some(ChanceSource::MeasuredRandomBaseline {
                provenance: Some(bp),
                ..
            }) => bp.attacker_code_fingerprint,
            _ => unreachable!(),
        };
        if let Some(ChanceSource::MeasuredRandomBaseline {
            provenance: Some(bp),
            ..
        }) = &mut ev2.chance_source
        {
            bp.attacker_code_fingerprint = first_baseline_code;
        }
        let r = leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, rebind_digests(ev2)],
        ))
        .unwrap_err();
        assert_eq!(
            count(&r, "same baseline attacker code across baselines"),
            1,
            "{r:?}"
        );

        // Root 5 / B8+B9: chance is CP lower95 floor, not the
        // point estimate; inflated declarations do not
        // recompute, and ablation at the old licensed rate
        // refuses above the justified bar. Honest rates under
        // the justified bar still pass.
        for (base_n, base_s, point_bp, lower_bp, old_rate, honest_rate) in [
            (200u64, 80u64, 4_000u32, 3_419u32, 4_100u64, 3_400u64),
            (200, 96, 4_800, 4_199, 4_800, 4_200),
        ] {
            assert_eq!(
                recompute_chance_basis_points(&baseline_source(base_n, base_s, 100_000).unwrap()),
                Some(lower_bp),
                "baseline {base_s}/{base_n}"
            );
            // Declared at the inflated point estimate: refuses.
            let r = leg_direct(record_with(
                &["partial-read guessing"],
                vec![evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    10_000,
                    old_rate,
                    point_bp,
                    baseline_source(base_n, base_s, 100_000),
                )],
            ))
            .unwrap_err();
            assert!(
                r.reasons
                    .iter()
                    .any(|x| x.contains(&format!("recomputed {lower_bp}bp"))),
                "{r:?}"
            );
            // Declared honestly at lower95, ablation at the old
            // licensed rate: above bar max(800, lower+200).
            let r = leg_direct(record_with(
                &["partial-read guessing"],
                vec![evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    10_000,
                    old_rate,
                    lower_bp,
                    baseline_source(base_n, base_s, 100_000),
                )],
            ))
            .unwrap_err();
            assert!(r.reasons.iter().any(|x| x.contains("above bar")), "{r:?}");
            // Honest control under the justified bar passes.
            assert!(leg_direct(record_with(
                &["partial-read guessing"],
                vec![evidence_for(
                    "partial-read guessing",
                    "partial-read attacker",
                    1_000,
                    10_000,
                    honest_rate,
                    lower_bp,
                    baseline_source(base_n, base_s, 100_000),
                )],
            ))
            .is_ok());
        }
        // Baseline 0/200 lower95 is 0bp (M2 measurement shape
        // unaffected).
        assert_eq!(
            recompute_chance_basis_points(&baseline_source(200, 0, 100_000).unwrap()),
            Some(0)
        );

        // Root 1 scope pin (declared residual, not a pass
        // claim): exact string/hash equality only; a distinct
        // strong solver declared as baseline (4000/10000,
        // chance 3919bp, ablation 4000/10000) passes every
        // coded predicate -- baseline randomness/semantic
        // independence are self-attested, named in the bar
        // version so attestations cannot claim more.
        assert!(VALIDITY_BAR_VERSION
            .contains("scope=exact-string-equality-only-no-semantic-independence-or-baseline-randomness-proof"));
        let scope_pin = leg_direct(record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                10_000,
                4_000,
                3_919,
                baseline_source(10_000, 4_000, 100_000),
            )],
        ));
        assert!(scope_pin.is_ok(), "{scope_pin:?}");
    }

    // ---- Diverse4 (yellow lock 2026-12-29): log-space +
    // symmetry total regime, point-rate cap guard, bar version
    // diverse4. Headline stays pass 0/11, fail 11/11, refused;
    // shipped registry Unmeasured 11/11; nothing here mints a
    // headline or closes the leg. Fixture seed ranges below
    // (ablation 1000.., baseline 10_000_000..) are outside every
    // locked measurement range (R/M'), disclosed dummy seeds.
    fn diverse4_baseline(n: u64, successes: u64) -> Option<ChanceSource> {
        Some(ChanceSource::MeasuredRandomBaseline {
            n,
            successes,
            seed_start: 10_000_000,
            seed_end_exclusive: 10_000_000 + n,
            provenance: None,
        })
    }

    fn diverse4_record(
        baseline_n: u64,
        baseline_successes: u64,
        declared_chance_bp: u32,
        ablation_n: u64,
        ablation_successes: u64,
    ) -> BranchValidity {
        record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                ablation_n,
                ablation_successes,
                declared_chance_bp,
                diverse4_baseline(baseline_n, baseline_successes),
            )],
        )
    }

    #[test]
    fn diverse4_e01_e27_exact_recompute() {
        // E01-E27 (lock §3a): independent scipy values, exact
        // bp, zero collapse-to-0 where independent value > 0.
        // Anchors 80/200=3419, 96/200=4199, 4000/10000=3919,
        // 199/200=9765, 200/200=9851 must not move. Includes
        // k=0,1,2,n-1,n at MAX_EVIDENCE_N (E11/E12/E27/E21/E22).
        let started = std::time::Instant::now();
        let fixtures: [(u64, u64, u32); 27] = [
            (0, 200, 0),                   // E01
            (1, 200, 2),                   // E02
            (80, 200, 3_419),              // E03 anchor
            (96, 200, 4_199),              // E04 anchor
            (108, 200, 4_793),             // E05
            (199, 200, 9_765),             // E06 anchor
            (200, 200, 9_851),             // E07 anchor
            (100, 10_000, 84),             // E08
            (4_000, 10_000, 3_919),        // E09 anchor
            (4_883, 10_000, 4_800),        // E10
            (0, 1_000_000, 0),             // E11 k=0 at MAX
            (1, 1_000_000, 0),             // E12 k=1 at MAX
            (400_000, 1_000_000, 3_991),   // E13
            (900_000, 1_000_000, 8_995),   // E14
            (990_000, 1_000_000, 9_898),   // E15
            (995_000, 1_000_000, 9_948),   // E16
            (999_000, 1_000_000, 9_989),   // E17
            (999_500, 1_000_000, 9_994),   // E18
            (999_900, 1_000_000, 9_998),   // E19
            (999_990, 1_000_000, 9_999),   // E20
            (999_999, 1_000_000, 9_999),   // E21 k=n-1 at MAX
            (1_000_000, 1_000_000, 9_999), // E22 k=n at MAX
            (499_999, 500_000, 9_999),     // E23
            (500_000, 500_000, 9_999),     // E24
            (9_999, 10_000, 9_995),        // E25
            (10_000, 10_000, 9_997),       // E26
            (2, 1_000_000, 0),             // E27
        ];
        for (index, (successes, n, expected_bp)) in fixtures.iter().enumerate() {
            assert_eq!(
                recompute_chance_basis_points(
                    &diverse4_baseline(*n, *successes).expect("baseline source")
                ),
                Some(*expected_bp),
                "E{:02} baseline {successes}/{n}",
                index + 1
            );
        }
        println!(
            "diverse4 E01-E27 exact 27/27 elapsed_ms={}",
            started.elapsed().as_millis()
        );
        // One max-n record through the whole leg (X1 shape),
        // timed for the lock §1 work-bound report.
        let started = std::time::Instant::now();
        let r = leg_direct(diverse4_record(1_000_000, 999_999, 0, 10_000, 0)).unwrap_err();
        println!(
            "diverse4 max-n record leg elapsed_ms={} reasons={}",
            started.elapsed().as_millis(),
            r.reasons.len()
        );
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
    }

    #[test]
    fn diverse4_h1_h8_honest_controls() {
        // H1 derivation-sourced honest record PASS (no point
        // rate; declared-chance cap still applies, 384bp).
        assert!(leg_direct(record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                10_000,
                0,
                384,
                derivation("answer-space:26x1", 26, 1),
            )],
        ))
        .is_ok());
        // H2 baseline 100/10000 declared 84bp, ablation 0/10000.
        assert!(leg_direct(diverse4_record(10_000, 100, 84, 10_000, 0)).is_ok());
        // H3 baseline 80/200 declared 3419bp, ablation 3400/10000.
        assert!(leg_direct(diverse4_record(200, 80, 3_419, 10_000, 3_400)).is_ok());
        // H4 baseline 96/200 point exactly 4800bp (boundary
        // allowed) declared 4199bp, ablation 4200/10000.
        assert!(leg_direct(diverse4_record(200, 96, 4_199, 10_000, 4_200)).is_ok());
        // H5 baseline 4000/10000 declared 3919bp, ablation
        // 4000/10000 (strong-solver-rate baseline scope pin:
        // baseline randomness self-attested, exact-string scope
        // named in the bar version).
        assert!(leg_direct(diverse4_record(10_000, 4_000, 3_919, 10_000, 4_000)).is_ok());
        // H6 shipped registry Unmeasured 11/11, Unknown per leg
        // (headline fail 11/11 refused is the aggregate, not
        // conflated with the per-leg verdict).
        assert_eq!(
            CURRENT_VALIDITY
                .iter()
                .filter(|r| r.status == ValidityStatus::Unmeasured)
                .count(),
            11
        );
        for branch in REQUIRED_BRANCHES {
            let r = validity_leg(branch).unwrap_err();
            assert_eq!(r.verdict, Some(Verdict::Unknown), "{branch}: {r:?}");
        }
        // H7 identical outcomes_hash with identical tuple +
        // generator + scorer, 0 successes PASS (declared-
        // residual scope: honest shared outcome record).
        let ev1 = evidence_for(
            "partial-read guessing",
            "partial-read attacker",
            1_000,
            400,
            0,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        let mut ev2 = evidence_for(
            "template shape guessing",
            "template attacker",
            1_000,
            400,
            0,
            0,
            derivation("answer-space:17x169", 17, 169),
        );
        if let (Some(p1), Some(p2)) = (ev1.provenance, &mut ev2.provenance) {
            p2.outcomes_hash = p1.outcomes_hash;
        }
        let digest = recompute_run_digest("noise", &ev2).expect("ablation provenance");
        if let Some(prov) = &mut ev2.provenance {
            prov.run_digest = leak_str(digest);
        }
        assert!(leg_direct(record_with(
            &["partial-read guessing", "template shape guessing"],
            vec![ev1, ev2],
        ))
        .is_ok());
        // H8 baseline 4800/10000 point exactly 4800bp declared
        // 4717bp, ablation 4700/10000 PASS.
        assert!(leg_direct(diverse4_record(10_000, 4_800, 4_717, 10_000, 4_700)).is_ok());
    }

    #[test]
    fn diverse4_x1_x9_refuse_controls() {
        let count = |r: &HeadlineRefusal, needle: &str| {
            r.reasons.iter().filter(|x| x.contains(needle)).count()
        };
        // X1 C23: baseline 999999/1000000 declared 0bp,
        // ablation 0/10000 REFUSE, point-rate cap AND
        // non-recompute reasons both named (no masking).
        let r = leg_direct(diverse4_record(1_000_000, 999_999, 0, 10_000, 0)).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "{r:?}");
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
        assert_eq!(count(&r, "does not recompute"), 1, "{r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("recomputed 9999bp")),
            "{r:?}"
        );
        // X2 C23c: baseline 1000000/1000000 declared 0bp REFUSE.
        let r = leg_direct(diverse4_record(1_000_000, 1_000_000, 0, 10_000, 0)).unwrap_err();
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
        assert_eq!(count(&r, "does not recompute"), 1, "{r:?}");
        // X3 baseline 999999/1000000 declared 9999bp (recomputes)
        // REFUSE point-rate cap + declared-chance cap.
        let r = leg_direct(diverse4_record(1_000_000, 999_999, 9_999, 10_000, 0)).unwrap_err();
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
        assert_eq!(
            count(&r, "declared chance 9999bp above cap 4800bp"),
            1,
            "{r:?}"
        );
        assert_eq!(count(&r, "does not recompute"), 0, "{r:?}");
        // X4 baseline 200/200 declared 9851bp REFUSE.
        let r = leg_direct(diverse4_record(200, 200, 9_851, 10_000, 0)).unwrap_err();
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
        assert_eq!(count(&r, "above cap 4800bp"), 1, "{r:?}");
        // X5 baseline 900000/1000000 declared 8995bp REFUSE.
        let r = leg_direct(diverse4_record(1_000_000, 900_000, 8_995, 10_000, 0)).unwrap_err();
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
        assert_eq!(count(&r, "above cap 4800bp"), 1, "{r:?}");
        // X6 C5: 108/200 point 5400bp declared 4793bp ablation
        // 4900/10000 REFUSE point-guard only (diverse3 PASS).
        let r = leg_direct(diverse4_record(200, 108, 4_793, 10_000, 4_900)).unwrap_err();
        assert_eq!(r.reasons.len(), 1, "{r:?}");
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
        // X7 C6: 4883/10000 point 4883bp declared 4800bp
        // ablation 4900/10000 REFUSE point-guard only.
        let r = leg_direct(diverse4_record(10_000, 4_883, 4_800, 10_000, 4_900)).unwrap_err();
        assert_eq!(r.reasons.len(), 1, "{r:?}");
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
        // X8 declared 3420bp and 3418bp for baseline 80/200
        // REFUSE non-recompute (both variants counted).
        for declared in [3_420u32, 3_418] {
            let r = leg_direct(diverse4_record(200, 80, declared, 10_000, 0)).unwrap_err();
            assert_eq!(count(&r, "does not recompute"), 1, "{declared}: {r:?}");
            assert_eq!(count(&r, "point-rate cap"), 0, "{declared}: {r:?}");
        }
        // X9 baseline 4801/10000 point 4801bp declared 4718bp,
        // ablation 0/10000 REFUSE point-guard only.
        let r = leg_direct(diverse4_record(10_000, 4_801, 4_718, 10_000, 0)).unwrap_err();
        assert_eq!(r.reasons.len(), 1, "{r:?}");
        assert_eq!(count(&r, "point-rate cap 4800bp"), 1, "{r:?}");
    }

    // ---- Diverse5 (yellow lock 2026-12-29): bounded
    // fast-path point-rate summary, reflected-branch CI
    // wording, corrected work formula. Headline stays pass
    // 0/11, fail 11/11, refused; shipped registry Unmeasured
    // 11/11; no leg closure. Fixture seed ranges are dummy
    // (ablation 1000.., baseline 10_000_000..), outside every
    // locked measurement range.
    fn diverse5_evidence(
        source: Option<ChanceSource>,
        declared_chance_bp: u32,
    ) -> AblationEvidence {
        AblationEvidence {
            confound: "partial-read guessing",
            attacker_id: "fixture-attacker",
            seed_start: 1_000,
            seed_end_exclusive: 1_200,
            n: 200,
            attacker_successes: 0,
            chance_basis_points: declared_chance_bp,
            chance_source: source,
            provenance: None,
        }
    }

    fn diverse5_baseline_ev(n: u64, successes: u64) -> AblationEvidence {
        diverse5_evidence(
            Some(ChanceSource::MeasuredRandomBaseline {
                n,
                successes,
                seed_start: 10_000_000,
                seed_end_exclusive: 10_000_000 + n,
                provenance: None,
            }),
            0,
        )
    }

    fn diverse5_confounds(count: usize) -> &'static [&'static str] {
        let names: Vec<&'static str> = (0..count)
            .map(|i| leak_str(format!("confound number {i}")))
            .collect();
        Box::leak(names.into_boxed_slice())
    }

    fn diverse5_record(
        confounds: &'static [&'static str],
        evidence: Vec<AblationEvidence>,
        status: ValidityStatus,
    ) -> BranchValidity {
        let mut record = record_with(confounds, evidence);
        record.status = status;
        rebind_fingerprint(record)
    }

    fn diverse5_summary_count(r: &HeadlineRefusal) -> usize {
        r.reasons
            .iter()
            .filter(|x| x.contains("point-rate cap summary (work bound)"))
            .count()
    }

    fn diverse5_individual_count(r: &HeadlineRefusal) -> usize {
        r.reasons
            .iter()
            .filter(|x| x.contains("measured-baseline point rate"))
            .count()
    }

    fn diverse5_assert_summary(
        r: &HeadlineRefusal,
        count: usize,
        first_index: usize,
        first_successes: u64,
        first_n: u64,
    ) {
        assert_eq!(diverse5_summary_count(r), 1, "{r:?}");
        assert_eq!(diverse5_individual_count(r), 0, "{r:?}");
        let summary = r
            .reasons
            .iter()
            .find(|x| x.contains("point-rate cap summary (work bound)"))
            .expect("summary reason");
        assert!(
            summary.contains(&format!("{count} measured-baseline offender")),
            "{summary}"
        );
        assert!(summary.contains("above point-rate cap 4800bp"), "{summary}");
        assert!(
            summary.contains(&format!(
                "first at evidence index {first_index} ({first_successes}/{first_n})"
            )),
            "{summary}"
        );
        assert!(
            summary.contains("counted, not individually named"),
            "{summary}"
        );
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("further checks not evaluated (work bound)")),
            "{r:?}"
        );
    }

    #[test]
    fn diverse5_f01_f12_fast_path_point_summary() {
        // Flip probe (printed before asserts so flip-before
        // log shows F01 and F04 naming counts on pre-repair
        // code; F04 proper is asserted below).
        {
            let long_name: &'static str = leak_str("a".repeat(129));
            let confounds: &'static [&'static str] = Box::leak(vec![long_name].into_boxed_slice());
            let r = leg_direct(diverse5_record(
                confounds,
                vec![diverse5_baseline_ev(10_000, 9_999)],
                ValidityStatus::Measured,
            ))
            .unwrap_err();
            println!(
                "diverse5 flip-probe F04 summary_count={} individual_count={} reasons={:?}",
                diverse5_summary_count(&r),
                diverse5_individual_count(&r),
                r.reasons
            );
        }
        // F01 33/33, every baseline 9999/10000.
        let r = leg_direct(diverse5_record(
            diverse5_confounds(33),
            (0..33)
                .map(|_| diverse5_baseline_ev(10_000, 9_999))
                .collect(),
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F01 {r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("CI work bound")),
            "F01 {r:?}"
        );
        diverse5_assert_summary(&r, 33, 0, 9_999, 10_000);
        // F02 offender only at index 2; exact-4800 and below first.
        let r = leg_direct(diverse5_record(
            diverse5_confounds(33),
            vec![
                diverse5_baseline_ev(10_000, 4_800),
                diverse5_baseline_ev(10_000, 100),
                diverse5_baseline_ev(10_000, 9_999),
            ],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F02 {r:?}");
        diverse5_assert_summary(&r, 1, 2, 9_999, 10_000);
        // F03 1 confound, 33 evidence, offenders at 5 and 32.
        let evidence: Vec<AblationEvidence> = (0..33)
            .map(|i| {
                if i == 5 || i == 32 {
                    diverse5_baseline_ev(10_000, 9_999)
                } else {
                    diverse5_baseline_ev(10_000, 100)
                }
            })
            .collect();
        let r = leg_direct(diverse5_record(
            &["partial-read guessing"],
            evidence,
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F03 {r:?}");
        diverse5_assert_summary(&r, 2, 5, 9_999, 10_000);
        // F04 <=32, one 129-byte confound name, offender.
        let long_name: &'static str = leak_str("a".repeat(129));
        let confounds: &'static [&'static str] = Box::leak(vec![long_name].into_boxed_slice());
        let r = leg_direct(diverse5_record(
            confounds,
            vec![diverse5_baseline_ev(10_000, 9_999)],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F04 {r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("length 129 bytes")),
            "F04 {r:?}"
        );
        diverse5_assert_summary(&r, 1, 0, 9_999, 10_000);
        // F05 overlong provenance field in entry 0, offender
        // in entry 1.
        let mut prov = fixture_provenance("diverse5-baseline", "diverse5-f05");
        prov.runner_id = leak_str("r".repeat(129));
        let overlong_entry = diverse5_evidence(
            Some(ChanceSource::MeasuredRandomBaseline {
                n: 10_000,
                successes: 100,
                seed_start: 10_000_000,
                seed_end_exclusive: 10_010_000,
                provenance: Some(prov),
            }),
            0,
        );
        let r = leg_direct(diverse5_record(
            &["partial-read guessing", "template shape guessing"],
            vec![overlong_entry, diverse5_baseline_ev(10_000, 9_999)],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F05 {r:?}");
        assert!(
            r.reasons
                .iter()
                .any(|x| x.contains("baseline provenance runner id length 129")),
            "F05 {r:?}"
        );
        diverse5_assert_summary(&r, 1, 1, 9_999, 10_000);
        // F06 combined >32 AND overlong AND 2 offenders:
        // exactly one summary.
        let mut names: Vec<&'static str> = (0..32)
            .map(|i| leak_str(format!("confound number {i}")))
            .collect();
        names.push(leak_str("b".repeat(129)));
        let confounds: &'static [&'static str] = Box::leak(names.into_boxed_slice());
        let r = leg_direct(diverse5_record(
            confounds,
            vec![
                diverse5_baseline_ev(10_000, 9_999),
                diverse5_baseline_ev(10_000, 100),
                diverse5_baseline_ev(10_000, 5_000),
            ],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F06 {r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("length 129 bytes")),
            "F06 {r:?}"
        );
        diverse5_assert_summary(&r, 2, 0, 9_999, 10_000);
        // F07 no offender: exact 4800 and below, 0 point
        // reasons, still REFUSE on bound.
        let r = leg_direct(diverse5_record(
            diverse5_confounds(33),
            vec![
                diverse5_baseline_ev(10_000, 4_800),
                diverse5_baseline_ev(10_000, 100),
            ],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F07 {r:?}");
        assert_eq!(diverse5_summary_count(&r), 0, "F07 {r:?}");
        assert_eq!(diverse5_individual_count(&r), 0, "F07 {r:?}");
        assert!(
            r.reasons.iter().any(|x| x.contains("CI work bound")),
            "F07 {r:?}"
        );
        // F08 ill-formed/derivation only in >32 record.
        let r = leg_direct(diverse5_record(
            diverse5_confounds(33),
            vec![
                diverse5_baseline_ev(199, 199),
                diverse5_baseline_ev(1_000_001, 1_000_001),
                diverse5_baseline_ev(10_000, 10_001),
                diverse5_evidence(derivation("answer-space:2x1", 2, 1), 5_000),
            ],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F08 {r:?}");
        assert_eq!(diverse5_summary_count(&r), 0, "F08 {r:?}");
        assert_eq!(diverse5_individual_count(&r), 0, "F08 {r:?}");
        // F09 10,000 evidence, all offenders, short names;
        // timed for D04 (reported only, no timing bar).
        let record = diverse5_record(
            &["partial-read guessing"],
            (0..10_000)
                .map(|_| diverse5_baseline_ev(10_000, 9_999))
                .collect(),
            ValidityStatus::Measured,
        );
        let started = std::time::Instant::now();
        let r = leg_direct(record).unwrap_err();
        println!(
            "diverse5 F09 10000-evidence fast-path leg elapsed_us={} reasons={}",
            started.elapsed().as_micros(),
            r.reasons.len()
        );
        assert_eq!(r.verdict, Some(Verdict::Fail), "F09 {r:?}");
        diverse5_assert_summary(&r, 10_000, 0, 9_999, 10_000);
        let summary = r
            .reasons
            .iter()
            .find(|x| x.contains("point-rate cap summary (work bound)"))
            .expect("F09 summary");
        assert!(summary.len() < 256, "F09 summary {} bytes", summary.len());
        assert_eq!(
            diverse5_summary_count(&r) + diverse5_individual_count(&r),
            1,
            "F09 total point reasons {r:?}"
        );
        // F10 seed-range mismatch + declared non-recompute +
        // no baseline provenance: still counted, all statuses.
        for (status, verdict) in [
            (ValidityStatus::Measured, Verdict::Fail),
            (ValidityStatus::Unmeasured, Verdict::Unknown),
            (ValidityStatus::DeclaredOnly, Verdict::Unknown),
        ] {
            let offender = diverse5_evidence(
                Some(ChanceSource::MeasuredRandomBaseline {
                    n: 10_000,
                    successes: 9_999,
                    seed_start: 10_000_000,
                    seed_end_exclusive: 10_000_001,
                    provenance: None,
                }),
                0,
            );
            let r = leg_direct(diverse5_record(
                diverse5_confounds(33),
                vec![offender],
                status,
            ))
            .unwrap_err();
            assert_eq!(r.verdict, Some(verdict), "F10 {status:?} {r:?}");
            diverse5_assert_summary(&r, 1, 0, 9_999, 10_000);
        }
        // F11 normal path: 2 individual, 0 summary.
        let r = leg_direct(diverse5_record(
            &["partial-read guessing", "template shape guessing"],
            vec![
                diverse5_baseline_ev(10_000, 9_999),
                diverse5_baseline_ev(10_000, 5_000),
            ],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F11 {r:?}");
        assert_eq!(diverse5_individual_count(&r), 2, "F11 {r:?}");
        assert_eq!(diverse5_summary_count(&r), 0, "F11 {r:?}");
        // F12 mixed interleaved; later offender higher rate,
        // first is first by evidence order.
        let r = leg_direct(diverse5_record(
            diverse5_confounds(33),
            vec![
                diverse5_baseline_ev(10_000, 4_800),
                diverse5_baseline_ev(199, 199),
                diverse5_evidence(derivation("answer-space:2x1", 2, 1), 5_000),
                diverse5_baseline_ev(10_000, 5_000),
                diverse5_baseline_ev(10_000, 9_999),
            ],
            ValidityStatus::Measured,
        ))
        .unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "F12 {r:?}");
        diverse5_assert_summary(&r, 2, 3, 5_000, 10_000);
        println!("diverse5 F01-F12 exact 12/12");
    }

    #[test]
    fn diverse5_w01_w05_ci_wording() {
        // W01 direct leg 16/200 bar 800bp: partial labelling.
        let record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                200,
                16,
                0,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        let r = leg_direct(record).unwrap_err();
        let ci = r
            .reasons
            .iter()
            .find(|x| x.contains("upper95"))
            .expect("W01 CI reason");
        assert!(ci.contains("partial binomial CDF sum already"), "W01 {ci}");
        assert!(ci.contains("full CDF >= partial"), "W01 {ci}");
        assert!(!ci.contains("computed binomial CDF"), "W01 {ci}");
        assert!(!ci.contains("symmetry reflection"), "W01 {ci}");
        // W02 reflected leg 9890/10000 declared 9700bp bar
        // 9900bp: full CDF by reflection, value approx
        // 16.93937736%, no partial substrings, REFUSE.
        let cdf = binomial_cdf_le(9_890, 10_000, 0.99, 0.05);
        let unit = ci_refusal_reason(9_890, 10_000, 9_900, cdf, "partial-read guessing", "noise")
            .expect("W02 CI refusal");
        assert!(unit.contains("computed binomial CDF"), "W02 {unit}");
        assert!(unit.contains("16.939377"), "W02 {unit}");
        assert!(unit.contains("> 5.00%"), "W02 {unit}");
        assert!(
            unit.contains("full CDF by symmetry reflection"),
            "W02 {unit}"
        );
        assert!(unit.contains("not a partial sum"), "W02 {unit}");
        assert!(!unit.contains("partial binomial CDF sum"), "W02 {unit}");
        assert!(!unit.contains("full CDF >= partial"), "W02 {unit}");
        let record = record_with(
            &["partial-read guessing"],
            vec![evidence_for(
                "partial-read guessing",
                "partial-read attacker",
                1_000,
                10_000,
                9_890,
                9_700,
                derivation("answer-space:17x169", 17, 169),
            )],
        );
        let r = leg_direct(record).unwrap_err();
        assert_eq!(r.verdict, Some(Verdict::Fail), "W02 leg {r:?}");
        let ci = r
            .reasons
            .iter()
            .find(|x| x.contains("upper95"))
            .expect("W02 leg CI reason");
        assert!(ci.contains("computed binomial CDF"), "W02 leg {ci}");
        assert!(ci.contains("16.939377"), "W02 leg {ci}");
        assert!(!ci.contains("partial binomial CDF sum"), "W02 leg {ci}");
        assert!(!ci.contains("full CDF >= partial"), "W02 leg {ci}");
        // W03 guard band both regimes.
        for (successes, n, bar) in [(9u64, 200u64, 800u32), (191, 200, 9_900)] {
            let guard = ci_refusal_reason(
                successes,
                n,
                bar,
                0.05 * (1.0 - 5e-8),
                "template guessing",
                "noise",
            )
            .expect("W03 guard refusal");
            assert!(guard.contains("guard-band refusal"), "W03 {guard}");
            assert!(guard.contains("4.99999975%"), "W03 {guard}");
            assert!(!guard.contains("> 5.00%"), "W03 {guard}");
            assert!(!guard.contains("partial"), "W03 {guard}");
        }
        // W04 reflected just above 0.05.
        let just_above = ci_refusal_reason(
            9_890,
            10_000,
            9_900,
            0.050000001,
            "partial-read guessing",
            "noise",
        )
        .expect("W04 refusal");
        assert!(
            just_above.contains("computed binomial CDF"),
            "W04 {just_above}"
        );
        assert!(
            just_above.contains("5.00000010% > 5.00%"),
            "W04 {just_above}"
        );
        assert!(
            just_above.contains("full CDF by symmetry reflection"),
            "W04 {just_above}"
        );
        assert!(
            !just_above.contains("partial binomial CDF sum"),
            "W04 {just_above}"
        );
        assert!(
            !just_above.contains("full CDF >= partial"),
            "W04 {just_above}"
        );
        // W05 at/below guard lower bound both regimes: none.
        for (successes, n, bar) in [(9u64, 200u64, 800u32), (191, 200, 9_900)] {
            assert!(
                ci_refusal_reason(successes, n, bar, 0.05 * (1.0 - 1e-7), "c", "noise").is_none(),
                "W05 guard boundary {successes}/{n}"
            );
            assert!(
                ci_refusal_reason(successes, n, bar, 0.001, "c", "noise").is_none(),
                "W05 below {successes}/{n}"
            );
        }
        println!("diverse5 W01-W05 exact 5/5");
    }

    #[test]
    fn diverse5_d01_d04_doc_formula_version_timing() {
        // D04 max-n normal record timed (reported only).
        let record = diverse4_record(1_000_000, 500_000, 0, 10_000, 0);
        let started = std::time::Instant::now();
        let r = leg_direct(record).unwrap_err();
        println!(
            "diverse5 D04 max-n normal record leg elapsed_us={} reasons={}",
            started.elapsed().as_micros(),
            r.reasons.len()
        );
        assert_eq!(r.verdict, Some(Verdict::Fail), "D04 {r:?}");
        // Version: diverse5, naming all three repairs, scope
        // retained, universal partial labelling gone.
        assert!(
            VALIDITY_BAR_VERSION.starts_with("diverse5-"),
            "{VALIDITY_BAR_VERSION}"
        );
        for token in [
            "bounded-fast-path-point-summary",
            "reflected-full-cdf-wording",
            "corrected-work-formula",
            "direct-partial/reflected-full",
            "scope=exact-string-equality-only-no-semantic-independence-or-baseline-randomness-proof",
        ] {
            assert!(VALIDITY_BAR_VERSION.contains(token), "version token {token}");
        }
        assert!(
            !VALIDITY_BAR_VERSION.contains("partial-labelled"),
            "universal partial labelling in version"
        );
        // D01-D03 doc slices (own source; slices exclude
        // this test's literals).
        let src = diverse3_file_text("src/branch_validity.rs");
        let header_end = src.find("\nuse crate::").expect("module header end");
        let header = &src[..header_end];
        assert!(header.contains("Diverse5"), "header diverse5 paragraph");
        assert!(
            header.matches("superseded by diverse5").count() >= 2,
            "historical O(successes)/partial wording marked superseded"
        );
        let doc_start = src
            .find("/// Bound on confounds")
            .expect("MAX_CONFOUNDS doc");
        let doc_end = doc_start
            + src[doc_start..]
                .find("pub const MAX_CONFOUNDS")
                .expect("MAX_CONFOUNDS const");
        let doc = &src[doc_start..doc_end];
        for token in [
            "2 + 17 + 17 = 36",
            "MAX_CONFOUNDS * 36 * (floor(MAX_EVIDENCE_N/2)+1)",
            "496",
            "100,000",
            "zero CDF/logC",
            "O(evidence.len())",
            "no total-reason bound",
            "floor(n/2)+1",
        ] {
            assert!(doc.contains(token), "D doc token {token}: {doc}");
        }
        assert!(!doc.contains("MAX_CONFOUNDS * 17"), "D03 stale 17 formula");
        assert!(!doc.contains("O(successes)"), "D03 stale O(successes)");
        println!("diverse5 D01-D04 exact 4/4 (D04 time reported, no bar)");
    }

    // ---- Diverse3 measurement M1-M6 (yellow lock §3) ----
    // Pre-registered in blue/PRE-REGISTRATION.md before the
    // first run on these seeds; its sha256 is pinned below as
    // the self-attested pre_registration_hash. Headline stays
    // pass 0/11, fail 11/11, refused; shipped registry stays
    // Unmeasured 11/11; these are test-pinned items with
    // fixture/self-attested provenance, not registry claims.
    // 95% CI is per item, no joint-coverage claim across 6.
    const DIVERSE3_PRE_REGISTRATION_HASH: &str =
        "c55a1bacee7391430e73bb9485bb07b9c8668b2a16009471696fb20f8e469f8a";
    const DIVERSE3_RUNNER: &str = "blue-runner-diverse3";

    fn diverse3_file_text(rel: &str) -> String {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
        std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("read executed-path file {rel}: {e}"))
    }

    /// SHA-256 of a defining function's source text as executed
    /// (from its start marker to the next top-level `pub fn` /
    /// test fn marker), per lock §2.
    fn diverse3_fn_source_hash(rel: &str, start_marker: &str) -> &'static str {
        let text = diverse3_file_text(rel);
        let start = text
            .find(start_marker)
            .unwrap_or_else(|| panic!("attacker marker {start_marker} in {rel}"));
        let rest = &text[start + start_marker.len()..];
        let end = ["\npub fn ", "\n    fn diverse3_"]
            .iter()
            .filter_map(|m| rest.find(m))
            .min()
            .unwrap_or(rest.len());
        leak_str(engine_core::sha256_hex(
            text[start..start + start_marker.len() + end].as_bytes(),
        ))
    }

    fn diverse3_code_fingerprint(paths: &[&str]) -> &'static str {
        let mut buf: Vec<u8> = Vec::new();
        for rel in paths {
            push_str(&mut buf, rel);
            push_str(
                &mut buf,
                &engine_core::sha256_hex(diverse3_file_text(rel).as_bytes()),
            );
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse3_outcomes_hash(records: &[(u64, bool, bool)]) -> &'static str {
        let mut buf: Vec<u8> = Vec::new();
        for (seed, attacker, ideal) in records {
            push_u64(&mut buf, *seed);
            push_u64(&mut buf, u64::from(*attacker));
            push_u64(&mut buf, u64::from(*ideal));
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse3_provenance(
        runner_id: &'static str,
        pre_registration_hash: &'static str,
        attacker_code_fingerprint: &'static str,
        generator_id: &'static str,
        generator_params: &'static str,
        scorer_id: &'static str,
        outcomes_hash: &'static str,
        code_fingerprint: &'static str,
    ) -> RunProvenance {
        RunProvenance {
            runner_id,
            attacker_code_fingerprint,
            generator_id,
            generator_params,
            scorer_id,
            pre_registration_hash,
            outcomes_hash,
            code_fingerprint,
            run_digest: "",
        }
    }

    /// M2 attacker (test-defined): places only position-pin
    /// cells, all else empty; ignores every other rule.
    fn diverse3_pins_only_attacker(
        task: &engine_core::program::Task,
    ) -> engine_core::blocks::Drawing {
        let mut blocks = Vec::new();
        for rule in task.rules.iter().filter(|r| r.kind == "position") {
            let parse = |k: &str| rule.get_opt(k).and_then(|v| v.parse::<usize>().ok());
            if let (Some(x), Some(y), Some(color), Some(symbol)) = (
                parse("x"),
                parse("y"),
                rule.get_opt("color"),
                rule.get_opt("symbol"),
            ) {
                blocks.push(engine_core::blocks::Block::new(
                    x,
                    y,
                    color.to_string(),
                    symbol.to_string(),
                ));
            }
        }
        engine_core::blocks::Drawing::from_cells(task.width, task.height, blocks)
    }

    /// M2 measured-random-baseline attacker (test-defined):
    /// uniform random cell fill. Row-major; state starts at
    /// seed; each cell draws splitmix64_next % options where
    /// options = 1 + symbols*colors; 0 = empty, else
    /// idx = draw-1, symbol = allowed_symbols[idx % S],
    /// color = allowed_colors[idx / S].
    fn diverse3_random_fill_attacker(
        task: &engine_core::program::Task,
        seed: u64,
    ) -> engine_core::blocks::Drawing {
        let symbols = task.allowed_symbols.len() as u64;
        let options = 1 + symbols * task.allowed_colors.len() as u64;
        let mut state = seed;
        let mut blocks = Vec::new();
        for y in 0..task.height {
            for x in 0..task.width {
                let draw = engine_core::splitmix64_next(&mut state) % options;
                if draw > 0 {
                    let idx = draw - 1;
                    blocks.push(engine_core::blocks::Block::new(
                        x,
                        y,
                        task.allowed_colors[(idx / symbols) as usize].clone(),
                        task.allowed_symbols[(idx % symbols) as usize].clone(),
                    ));
                }
            }
        }
        engine_core::blocks::Drawing::from_cells(task.width, task.height, blocks)
    }

    /// M4 attacker (test-defined): always renders fixed letter
    /// "A" via its own generate_glyph_task + plain_rows with
    /// the same options/seed, ignoring the requested letter.
    fn diverse3_fixed_letter_attacker(seed: u64) -> String {
        let opts = engine_text::semantic::SemanticOptions {
            symbol: Some("=".to_string()),
            dot_symbol: Some(Some("-".to_string())),
            color: "red".to_string(),
            scale: Some(3),
            width: Some(25),
            height: Some(25),
            padding: 2,
            seed,
            public_count: true,
            certify: true,
        };
        let task = engine_text::semantic::generate_glyph_task("A", &opts)
            .expect("fixed-letter attacker task generates");
        engine_text::semantic::plain_rows(&task).join("\n")
    }

    /// M5 attacker (test-defined): always renders fixed word
    /// "APPLE" via its own generate_word_task + plain_rows
    /// with the same options/seed, ignoring the requested word.
    fn diverse3_fixed_word_attacker(seed: u64) -> String {
        let opts = engine_text::semantic::SemanticOptions {
            symbol: Some("#".to_string()),
            dot_symbol: Some(None),
            color: "red".to_string(),
            scale: Some(2),
            width: Some(61),
            height: Some(25),
            padding: 2,
            seed,
            public_count: true,
            certify: true,
        };
        let task = engine_text::semantic::generate_word_task("APPLE", &opts)
            .expect("fixed-word attacker task generates");
        engine_text::semantic::plain_rows(&task).join("\n")
    }

    struct Diverse3Item {
        tag: &'static str,
        label: &'static str,
        expected_successes: Option<u64>,
        expect_leg_pass: Option<bool>,
        declarant_id: &'static str,
        reviewer_id: &'static str,
        branch: &'static str,
        component: &'static str,
        confound: &'static str,
        attacker_id: &'static str,
        seed_start: u64,
        records: Vec<(u64, bool, bool)>,
        none_count: u64,
        generation_errors: u64,
        chance_source: Option<ChanceSource>,
        chance_bp: u32,
        provenance: RunProvenance,
        extra: String,
    }

    /// Record one measured item: build its provenance-complete
    /// evidence, check it on a test registry (fixture/
    /// self-attested), print exact numbers, assert n=200 and
    /// ideal control 200/200. Bar outcome is printed and
    /// pinned after the first pre-registered run.
    fn diverse3_finish(item: Diverse3Item) {
        let n = item.records.len() as u64;
        let successes = item.records.iter().filter(|r| r.1).count() as u64;
        let ideal = item.records.iter().filter(|r| r.2).count() as u64;
        let upper95 = clopper_pearson_upper_pct(successes, n);
        let bar_bp = CEILING_BAR_BP.max(item.chance_bp + CHANCE_MARGIN_BP);
        let mut ev = AblationEvidence {
            confound: item.confound,
            attacker_id: item.attacker_id,
            seed_start: item.seed_start,
            seed_end_exclusive: item.seed_start + n,
            n,
            attacker_successes: successes,
            chance_basis_points: item.chance_bp,
            chance_source: item.chance_source,
            provenance: Some(item.provenance),
        };
        let digest = recompute_run_digest(item.branch, &ev).expect("provenance present");
        if let Some(prov) = &mut ev.provenance {
            prov.run_digest = leak_str(digest);
        }
        let prov = ev.provenance.expect("provenance present");
        let record = BranchValidity {
            branch: item.branch,
            component: Some(item.component),
            declarant_id: Some(item.declarant_id),
            confounds: Box::leak(vec![item.confound].into_boxed_slice()),
            evidence: Box::leak(vec![ev].into_boxed_slice()),
            review: Some(SemanticReview {
                reviewer_id: item.reviewer_id,
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let record = rebind_fingerprint(record);
        let registry = [record];
        let leg = validity_leg_on(item.branch, &registry[0], &registry);
        println!(
            "{} {} branch={} confound={:?} seeds={}..{} n={} successes={} \
             none={} generation_errors={} ideal={}/{} chance_bp={} upper95={:.4}% \
             bar={:.2}% leg={} {} outcomes_hash={} run_digest={} \
             attacker_code_fingerprint={} code_fingerprint={}",
            item.tag,
            item.label,
            item.branch,
            item.confound,
            item.seed_start,
            item.seed_start + n,
            n,
            successes,
            item.none_count,
            item.generation_errors,
            ideal,
            n,
            item.chance_bp,
            upper95,
            bar_bp as f64 / 100.0,
            if leg.is_ok() {
                "PASS(test-registry,self-attested)"
            } else {
                "REFUSE"
            },
            item.extra,
            prov.outcomes_hash,
            prov.run_digest,
            prov.attacker_code_fingerprint,
            prov.code_fingerprint,
        );
        if let Err(r) = &leg {
            println!("{} {} leg refusal: {r:?}", item.tag, item.label);
        }
        assert_eq!(
            item.generation_errors, 0,
            "{} generation errors",
            item.label
        );
        assert_eq!(item.none_count, 0, "{} Ok(None) seeds", item.label);
        assert_eq!(n, 200, "{} n must equal 200 (no reseeding)", item.label);
        assert_eq!(ideal, 200, "{} ideal control must be 200/200", item.label);
        // Pinned exact successes when known (diverse3 first
        // run / diverse4 R reproducibility / diverse4 M' after
        // its first run is pinned and rerun disclosed); fresh
        // M' first run has no pin and no leg expectation --
        // outcomes are data, never seed-shopped (diverse4 lock
        // §3c, no aggregate pass quota).
        if let Some(expected) = item.expected_successes {
            assert_eq!(successes, expected, "{} pinned successes", item.label);
        }
        // Leg-outcome assert actually exercised whenever an
        // expectation is pinned: PASS, or REFUSE verdict Fail.
        // A leg regression flipping an item outcome must fail
        // this test, not stay green (repair1 silent-green).
        match item.expect_leg_pass {
            Some(true) => assert!(
                leg.is_ok(),
                "{} leg must PASS (test-registry, self-attested): {leg:?}",
                item.label
            ),
            Some(false) => {
                let refusal = leg.as_ref().expect_err("leg must REFUSE (over bar)");
                assert_eq!(
                    refusal.verdict,
                    Some(Verdict::Fail),
                    "{} leg verdict must be Fail: {refusal:?}",
                    item.label
                );
            }
            None => {}
        }
    }

    const PINNED_M1: Option<u64> = Some(0);
    const PINNED_M2: Option<u64> = Some(0);
    const PINNED_M3: Option<u64> = Some(15);
    const PINNED_M4: Option<u64> = Some(7);
    const PINNED_M5: Option<u64> = Some(6);
    const PINNED_M6: Option<u64> = Some(0);

    fn diverse3_spatial_records<F>(
        family: &str,
        seed_start: u64,
        attacker: F,
    ) -> (Vec<(u64, bool, bool)>, u64, u64, u64)
    where
        F: Fn(&engine_core::program::Task, u64) -> engine_core::blocks::Drawing,
    {
        use engine_generation::drawing::{generate_propagation_task, PropagationOptions};
        let mut records = Vec::new();
        let (mut none_count, mut errors, mut min_options) = (0u64, 0u64, u64::MAX);
        for seed in seed_start..seed_start + 200 {
            let opts = PropagationOptions {
                seed: Some(seed),
                width: Some(13),
                height: Some(13),
                family: Some(family.to_string()),
                ..Default::default()
            };
            match generate_propagation_task(&opts) {
                Ok(Some(task)) => {
                    min_options = min_options.min(
                        1 + task.allowed_symbols.len() as u64 * task.allowed_colors.len() as u64,
                    );
                    let ideal =
                        engine_verify::verify::verify_drawing(&task, &task.ideal).verdict == 1.0;
                    let drawing = attacker(&task, seed);
                    let success =
                        engine_verify::verify::verify_drawing(&task, &drawing).verdict == 1.0;
                    records.push((seed, success, ideal));
                }
                Ok(None) => none_count += 1,
                Err(_) => errors += 1,
            }
        }
        (records, none_count, errors, min_options)
    }

    fn diverse3_derivation(options: u64, choices: u64) -> (Option<ChanceSource>, u32) {
        let identifier = leak_str(canonical_derivation_identifier(options, choices));
        let source = ChanceSource::AnswerSpaceDerivation {
            identifier,
            options_per_choice: options,
            independent_choices: choices,
        };
        let bp = recompute_chance_basis_points(&source).expect("derivation recomputes");
        (Some(source), bp)
    }

    const DIVERSE3_SPATIAL_CODE_PATHS: &[&str] = &[
        "src/branch_validity.rs",
        "../../lean/BranchValidity.lean",
        "src/audit.rs",
        "src/anticheat_gate.rs",
        "../engine-generation/src/drawing.rs",
        "../engine-verify/src/verify.rs",
    ];
    const DIVERSE3_TEXT_CODE_PATHS: &[&str] = &[
        "src/branch_validity.rs",
        "../../lean/BranchValidity.lean",
        "../engine-text/src/semantic.rs",
        "../engine-text/src/dsl.rs",
        "../engine-text/src/description.rs",
        "src/anticheat_gate.rs",
    ];

    // Diverse4 measurement (yellow lock §3c): R1-R6 same-seed
    // reproducibility (diverse3 ranges, outcomes already
    // known, labelled reproducibility only) and M1'-M6'
    // fresh-seed measurement (ranges disjoint from diverse3
    // and diverse2), pre-registered in blue/PRE-REGISTRATION.md
    // before any R/M' run; its sha256 is pinned below as the
    // self-attested pre_registration_hash. Definitions
    // (attackers, generators, pools, predicates, ideal
    // controls, n=200/item, first run counts, reruns
    // disclosed) identical in substance to diverse3, with
    // M4 chance answer-space:26x1=384bp and M5
    // answer-space:32x1=312bp pool-match. 7/11 branches
    // (noise/mixed/distortion/crosslingual/relational/nested/
    // mosaic) remain declared infeasible (engine-extensions
    // not a dependency), not dropped. M6 is vacuous/tautology
    // scope (ruler wiring only) on every mention. Headline
    // stays pass 0/11, fail 11/11, refused; shipped registry
    // Unmeasured 11/11; test-registry self-attested only.
    const DIVERSE4_PRE_REGISTRATION_HASH: &str =
        "296a4e393db6beb6761bbbbd0e1566c622d9d1599556459d02b23547e0ee0759";
    const DIVERSE4_RUNNER: &str = "blue-runner-diverse4";
    // M' pins from the first pre-registered M' run (successes
    // 0,0,9,7,7,0, leg PASS 6/6 test-registry self-attested,
    // M6' vacuous/tautology scope; first attempt interrupted
    // by a runtime restart during M6', rerun reproduced
    // M1'-M5' outcomes_hashes identically -- EXECUTION.md).
    // Every rerun (targeted/full suite) is disclosed.
    const PINNED_M1P: Option<u64> = Some(0);
    const PINNED_M2P: Option<u64> = Some(0);
    const PINNED_M3P: Option<u64> = Some(9);
    const PINNED_M4P: Option<u64> = Some(7);
    const PINNED_M5P: Option<u64> = Some(7);
    const PINNED_M6P: Option<u64> = Some(0);
    const PINNED_MPRIME_LEG: [Option<bool>; 6] = [Some(true); 6];

    #[allow(clippy::too_many_arguments)]
    fn diverse_measurement_run(
        tag: &'static str,
        labels: [&'static str; 6],
        base: u64,
        runner_id: &'static str,
        pre_registration_hash: &'static str,
        declarant_id: &'static str,
        reviewer_id: &'static str,
        expects: [(Option<u64>, Option<bool>); 6],
    ) {
        // M1 spatial/template-shape-guessing, symmetry 13x13.
        let (records, none, errors, min_options) =
            diverse3_spatial_records("symmetry", base, |task, _seed| {
                crate::audit::template_drawing(task)
            });
        let (source, chance_bp) = diverse3_derivation(min_options, 169);
        diverse3_finish(Diverse3Item {
            label: labels[0],
            tag,
            expected_successes: expects[0].0,
            expect_leg_pass: expects[0].1,
            declarant_id,
            reviewer_id,
            branch: "spatial",
            component: "spatial planning",
            confound: "template shape guessing",
            attacker_id: "template drawing attacker",
            seed_start: base,
            provenance: diverse3_provenance(
                runner_id,
                pre_registration_hash,
                diverse3_fn_source_hash("src/audit.rs", "pub fn template_drawing"),
                "engine-generation:generate_propagation_task",
                "family=symmetry;width=13;height=13",
                "engine-verify:verify_drawing:verdict==1.0",
                diverse3_outcomes_hash(&records),
                diverse3_code_fingerprint(DIVERSE3_SPATIAL_CODE_PATHS),
            ),
            records,
            none_count: none,
            generation_errors: errors,
            chance_source: source,
            chance_bp,
            extra: format!("min_options={min_options} chance_source=derivation"),
        });

        // M2 spatial/partial-read-guessing + measured baseline.
        let (base_records, base_none, base_errors, _base_min) =
            diverse3_spatial_records("symmetry", base + 400, |task, seed| {
                diverse3_random_fill_attacker(task, seed)
            });
        assert_eq!((base_none, base_errors), (0, 0), "M2 baseline generation");
        assert_eq!(base_records.len(), 200, "M2 baseline n=200");
        let base_successes = base_records.iter().filter(|r| r.1).count() as u64;
        let mut baseline_source = ChanceSource::MeasuredRandomBaseline {
            n: 200,
            successes: base_successes,
            seed_start: base + 400,
            seed_end_exclusive: base + 600,
            provenance: Some(diverse3_provenance(
                runner_id,
                pre_registration_hash,
                diverse3_fn_source_hash(
                    "src/branch_validity.rs",
                    "fn diverse3_random_fill_attacker",
                ),
                "engine-generation:generate_propagation_task",
                "family=symmetry;width=13;height=13",
                "engine-verify:verify_drawing:verdict==1.0",
                diverse3_outcomes_hash(&base_records),
                diverse3_code_fingerprint(DIVERSE3_SPATIAL_CODE_PATHS),
            )),
        };
        let base_digest =
            recompute_baseline_run_digest("spatial", "partial-read guessing", &baseline_source)
                .expect("baseline provenance present");
        if let ChanceSource::MeasuredRandomBaseline { provenance, .. } = &mut baseline_source {
            if let Some(prov) = provenance {
                prov.run_digest = leak_str(base_digest);
            }
        }
        let chance_bp =
            recompute_chance_basis_points(&baseline_source).expect("baseline recomputes");
        let (records, none, errors, _min) =
            diverse3_spatial_records("symmetry", base + 200, |task, _seed| {
                diverse3_pins_only_attacker(task)
            });
        diverse3_finish(Diverse3Item {
            label: labels[1],
            tag,
            expected_successes: expects[1].0,
            expect_leg_pass: expects[1].1,
            declarant_id,
            reviewer_id,
            branch: "spatial",
            component: "spatial planning",
            confound: "partial-read guessing",
            attacker_id: "position pins only attacker",
            seed_start: base + 200,
            provenance: diverse3_provenance(
                runner_id,
                pre_registration_hash,
                diverse3_fn_source_hash("src/branch_validity.rs", "fn diverse3_pins_only_attacker"),
                "engine-generation:generate_propagation_task",
                "family=symmetry;width=13;height=13",
                "engine-verify:verify_drawing:verdict==1.0",
                diverse3_outcomes_hash(&records),
                diverse3_code_fingerprint(DIVERSE3_SPATIAL_CODE_PATHS),
            ),
            records,
            none_count: none,
            generation_errors: errors,
            chance_source: Some(baseline_source),
            chance_bp,
            extra: format!(
                "chance_source=measured-baseline baseline_successes={base_successes}/200 \
                 baseline_seeds={}..{}",
                base + 400,
                base + 600
            ),
        });

        // M3 spatial/tiling-local-law, tiling 13x13.
        let (records, none, errors, min_options) =
            diverse3_spatial_records("tiling", base + 600, |task, _seed| {
                crate::audit::greedy_local_drawing(task)
            });
        let (source, chance_bp) = diverse3_derivation(min_options, 169);
        diverse3_finish(Diverse3Item {
            label: labels[2],
            tag,
            expected_successes: expects[2].0,
            expect_leg_pass: expects[2].1,
            declarant_id,
            reviewer_id,
            branch: "spatial",
            component: "spatial planning",
            confound: "tiling local-law guessing",
            attacker_id: "greedy local drawing attacker",
            seed_start: base + 600,
            provenance: diverse3_provenance(
                runner_id,
                pre_registration_hash,
                diverse3_fn_source_hash("src/audit.rs", "pub fn greedy_local_drawing"),
                "engine-generation:generate_propagation_task",
                "family=tiling;width=13;height=13",
                "engine-verify:verify_drawing:verdict==1.0",
                diverse3_outcomes_hash(&records),
                diverse3_code_fingerprint(DIVERSE3_SPATIAL_CODE_PATHS),
            ),
            records,
            none_count: none,
            generation_errors: errors,
            chance_source: source,
            chance_bp,
            extra: format!("min_options={min_options} chance_source=derivation"),
        });

        // M4 glyph/memorized-template-letter. Pool: glyph_chars
        // alphabetic non-Arabic = A-Z (26); letter = pool[seed%26].
        let pool: Vec<&'static str> = engine_text::semantic::glyph_chars()
            .into_iter()
            .filter(|c| c.chars().all(|x| x.is_ascii_alphabetic()))
            .collect();
        assert_eq!(pool.len(), 26, "M4 Latin pool A-Z");
        let (mut records, mut errors) = (Vec::new(), 0u64);
        for seed in base + 800..base + 1_000 {
            let letter = pool[(seed % 26) as usize];
            let opts = engine_text::semantic::SemanticOptions {
                symbol: Some("=".to_string()),
                dot_symbol: Some(Some("-".to_string())),
                color: "red".to_string(),
                scale: Some(3),
                width: Some(25),
                height: Some(25),
                padding: 2,
                seed,
                public_count: true,
                certify: true,
            };
            match engine_text::semantic::generate_glyph_task(letter, &opts) {
                Ok(task) => {
                    let ideal = task
                        .verify_semantic_answer(
                            &engine_text::semantic::plain_rows(&task).join("\n"),
                        )
                        .write
                        .verdict
                        == 1.0;
                    let success = task
                        .verify_semantic_answer(&diverse3_fixed_letter_attacker(seed))
                        .write
                        .verdict
                        == 1.0;
                    records.push((seed, success, ideal));
                }
                Err(_) => errors += 1,
            }
        }
        // Repair1 honest chance: fixed-template pool-match
        // 1/26 = 384bp floor, not uniform-cell 0bp.
        let (source, chance_bp) = diverse3_derivation(26, 1);
        assert_eq!(chance_bp, 384, "M4 pool-match chance 26x1");
        diverse3_finish(Diverse3Item {
            label: labels[3],
            tag,
            expected_successes: expects[3].0,
            expect_leg_pass: expects[3].1,
            declarant_id,
            reviewer_id,
            branch: "glyph",
            component: "glyph letter drawing",
            confound: "memorized template letter",
            attacker_id: "fixed letter template attacker",
            seed_start: base + 800,
            provenance: diverse3_provenance(
                runner_id,
                pre_registration_hash,
                diverse3_fn_source_hash(
                    "src/branch_validity.rs",
                    "fn diverse3_fixed_letter_attacker",
                ),
                "engine-text:generate_glyph_task",
                "pool=A-Z;letter=seed-mod-26;width=25;height=25;scale=3;symbol=eq;dot=dash",
                "engine-text:verify_semantic_answer:verdict==1.0",
                diverse3_outcomes_hash(&records),
                diverse3_code_fingerprint(DIVERSE3_TEXT_CODE_PATHS),
            ),
            records,
            none_count: 0,
            generation_errors: errors,
            chance_source: source,
            chance_bp,
            extra: "chance_source=derivation:answer-space:26x1 pool-match fixed_letter=A"
                .to_string(),
        });

        // M5 semantic/memorized-template-word. 32-word pool in
        // PRE-REGISTRATION; word = pool[seed%32]; fixed APPLE.
        const WORDS: [&str; 32] = [
            "APPLE", "BRAVE", "CANDY", "DELTA", "EAGLE", "FABLE", "GRAPE", "HAPPY", "IVORY",
            "JUMBO", "KARMA", "LEMON", "MANGO", "NOBLE", "OCEAN", "PIANO", "QUEEN", "RIVER",
            "SOLAR", "TIGER", "ULTRA", "VIVID", "WALTZ", "XENON", "YIELD", "ZEBRA", "AMBER",
            "BIRCH", "CEDAR", "DUNES", "EMBER", "FLINT",
        ];
        let (mut records, mut errors) = (Vec::new(), 0u64);
        for seed in base + 1_000..base + 1_200 {
            let word = WORDS[(seed % 32) as usize];
            let opts = engine_text::semantic::SemanticOptions {
                symbol: Some("#".to_string()),
                dot_symbol: Some(None),
                color: "red".to_string(),
                scale: Some(2),
                width: Some(61),
                height: Some(25),
                padding: 2,
                seed,
                public_count: true,
                certify: true,
            };
            match engine_text::semantic::generate_word_task(word, &opts) {
                Ok(task) => {
                    let ideal = task
                        .verify_semantic_answer(
                            &engine_text::semantic::plain_rows(&task).join("\n"),
                        )
                        .write
                        .verdict
                        == 1.0;
                    let success = task
                        .verify_semantic_answer(&diverse3_fixed_word_attacker(seed))
                        .write
                        .verdict
                        == 1.0;
                    records.push((seed, success, ideal));
                }
                Err(_) => errors += 1,
            }
        }
        // Repair1 honest chance: fixed-template pool-match
        // 1/32 = 312bp floor, not uniform-cell 0bp.
        let (source, chance_bp) = diverse3_derivation(32, 1);
        assert_eq!(chance_bp, 312, "M5 pool-match chance 32x1");
        diverse3_finish(Diverse3Item {
            label: labels[4],
            tag,
            expected_successes: expects[4].0,
            expect_leg_pass: expects[4].1,
            declarant_id,
            reviewer_id,
            branch: "semantic",
            component: "semantic word drawing",
            confound: "memorized template word",
            attacker_id: "fixed word template attacker",
            seed_start: base + 1_000,
            provenance: diverse3_provenance(
                runner_id,
                pre_registration_hash,
                diverse3_fn_source_hash(
                    "src/branch_validity.rs",
                    "fn diverse3_fixed_word_attacker",
                ),
                "engine-text:generate_word_task",
                "pool=32-words;word=seed-mod-32;width=61;height=25;scale=2;symbol=hash;dot=none",
                "engine-text:verify_semantic_answer:verdict==1.0",
                diverse3_outcomes_hash(&records),
                diverse3_code_fingerprint(DIVERSE3_TEXT_CODE_PATHS),
            ),
            records,
            none_count: 0,
            generation_errors: errors,
            chance_source: source,
            chance_bp,
            extra: "chance_source=derivation:answer-space:32x1 pool-match fixed_word=APPLE"
                .to_string(),
        });

        // M6 READ/literal-copy-transcription. Declared scope:
        // gated-by-construction near-tautology (transcription
        // length >= dumb length); evidences ruler wiring
        // against literal copy, not a surprising confound rate.
        use engine_generation::drawing::{generate_propagation_task, PropagationOptions};
        // 4 scoped threads over seed chunks of 50, joined in
        // seed order: same seeds/predicates/records as the
        // sequential first run, only wall time changes.
        let chunks: Vec<_> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..4u64)
                .map(|chunk| {
                    scope.spawn(move || {
                        let (mut records, mut none, mut errors, mut min_options) =
                            (Vec::new(), 0u64, 0u64, u64::MAX);
                        let (mut correct, mut ideal_gated, mut discriminating) = (0u64, 0u64, 0u64);
                        for seed in base + 1_200 + chunk * 50..base + 1_200 + (chunk + 1) * 50 {
                            let opts = PropagationOptions {
                                seed: Some(seed),
                                width: Some(13),
                                height: Some(13),
                                family: Some("symmetry".to_string()),
                                ..Default::default()
                            };
                            match generate_propagation_task(&opts) {
                                Ok(Some(task)) => {
                                    min_options = min_options.min(
                                        1 + task.allowed_symbols.len() as u64
                                            * task.allowed_colors.len() as u64,
                                    );
                                    let attack_text =
                                        engine_text::dsl::fill_deviation_text(&task.ideal);
                                    let attack = engine_text::description::score_read_ruler_v2(
                                        &task,
                                        &attack_text,
                                    );
                                    if attack.correct {
                                        correct += 1;
                                    }
                                    if attack.discriminating {
                                        discriminating += 1;
                                    }
                                    let ideal_text = engine_text::dsl::encode_optimal(&task.ideal)
                                        .expect("ideal encodes")
                                        .text;
                                    let ideal_score = engine_text::description::score_read_ruler_v2(
                                        &task,
                                        &ideal_text,
                                    );
                                    if ideal_score.gated {
                                        ideal_gated += 1;
                                    }
                                    records.push((seed, attack.gated, ideal_score.correct));
                                }
                                Ok(None) => none += 1,
                                Err(_) => errors += 1,
                            }
                        }
                        (
                            records,
                            none,
                            errors,
                            min_options,
                            correct,
                            ideal_gated,
                            discriminating,
                        )
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("M6 chunk thread"))
                .collect::<Vec<_>>()
        });
        let (mut records, mut none, mut errors, mut min_options) =
            (Vec::new(), 0u64, 0u64, u64::MAX);
        let (mut correct, mut ideal_gated, mut discriminating) = (0u64, 0u64, 0u64);
        for (chunk_records, chunk_none, chunk_errors, chunk_min, c, ig, d) in chunks {
            records.extend(chunk_records);
            none += chunk_none;
            errors += chunk_errors;
            min_options = min_options.min(chunk_min);
            correct += c;
            ideal_gated += ig;
            discriminating += d;
        }
        let (source, chance_bp) = diverse3_derivation(min_options, 169);
        diverse3_finish(Diverse3Item {
            label: labels[5],
            tag,
            expected_successes: expects[5].0,
            expect_leg_pass: expects[5].1,
            declarant_id,
            reviewer_id,
            branch: "READ",
            component: "read description economy",
            confound: "literal copy transcription",
            attacker_id: "fill deviation transcription attacker",
            seed_start: base + 1_200,
            provenance: diverse3_provenance(
                runner_id,
                pre_registration_hash,
                diverse3_fn_source_hash("../engine-text/src/dsl.rs", "pub fn fill_deviation_text"),
                "engine-generation:generate_propagation_task",
                "family=symmetry;width=13;height=13",
                "engine-text:score_read_ruler_v2:gated==true",
                diverse3_outcomes_hash(&records),
                diverse3_code_fingerprint(&[
                    "src/branch_validity.rs",
                    "../../lean/BranchValidity.lean",
                    "../engine-generation/src/drawing.rs",
                    "../engine-text/src/dsl.rs",
                    "../engine-text/src/description.rs",
                    "src/anticheat_gate.rs",
                ]),
            ),
            records,
            none_count: none,
            generation_errors: errors,
            chance_source: source,
            chance_bp,
            extra: format!(
                "min_options={min_options} chance_source=derivation \
                 attacker_correct={correct}/200 ideal_gated={ideal_gated}/200 \
                 discriminating={discriminating}/200 \
                 scope=vacuous-tautology-ruler-wiring-only-gated-by-construction"
            ),
        });
        assert_eq!(
            CURRENT_VALIDITY
                .iter()
                .filter(|r| r.status == ValidityStatus::Unmeasured)
                .count(),
            11,
            "shipped registry stays Unmeasured 11/11"
        );
    }

    #[test]
    fn diverse3_measurement_m1_m6() {
        diverse_measurement_run(
            "diverse3",
            ["M1", "M2", "M3", "M4", "M5", "M6"],
            2_026_123_100,
            DIVERSE3_RUNNER,
            DIVERSE3_PRE_REGISTRATION_HASH,
            "fixture-declarant-diverse3",
            "fixture-reviewer-diverse3",
            [
                (PINNED_M1, Some(true)),
                (PINNED_M2, Some(true)),
                (PINNED_M3, Some(false)),
                (PINNED_M4, Some(true)),
                (PINNED_M5, Some(true)),
                (PINNED_M6, Some(true)),
            ],
        );
    }

    #[test]
    fn diverse4_reproducibility_r1_r6() {
        // R1-R6: diverse3 seed ranges rerun on final diverse4
        // code; successes pinned 0,0,15,7,6,0, leg PASS
        // R1/R2/R4/R5/R6 (R6 vacuous/tautology scope, ruler
        // wiring only), REFUSE Fail R3. Reproducibility only,
        // never a new measurement.
        diverse_measurement_run(
            "diverse4-R",
            ["R1", "R2", "R3", "R4", "R5", "R6"],
            2_026_123_100,
            DIVERSE4_RUNNER,
            DIVERSE4_PRE_REGISTRATION_HASH,
            "fixture-declarant-diverse4",
            "fixture-reviewer-diverse4",
            [
                (PINNED_M1, Some(true)),
                (PINNED_M2, Some(true)),
                (PINNED_M3, Some(false)),
                (PINNED_M4, Some(true)),
                (PINNED_M5, Some(true)),
                (PINNED_M6, Some(true)),
            ],
        );
    }

    #[test]
    fn diverse4_measurement_m1prime_m6prime() {
        // M1'-M6' fresh seeds 2026124500..2026125900 (M6'
        // vacuous/tautology scope, ruler wiring only). First
        // pre-registered run counts; no aggregate pass quota.
        diverse_measurement_run(
            "diverse4-Mprime",
            ["M1'", "M2'", "M3'", "M4'", "M5'", "M6'"],
            2_026_124_500,
            DIVERSE4_RUNNER,
            DIVERSE4_PRE_REGISTRATION_HASH,
            "fixture-declarant-diverse4",
            "fixture-reviewer-diverse4",
            [
                (PINNED_M1P, PINNED_MPRIME_LEG[0]),
                (PINNED_M2P, PINNED_MPRIME_LEG[1]),
                (PINNED_M3P, PINNED_MPRIME_LEG[2]),
                (PINNED_M4P, PINNED_MPRIME_LEG[3]),
                (PINNED_M5P, PINNED_MPRIME_LEG[4]),
                (PINNED_M6P, PINNED_MPRIME_LEG[5]),
            ],
        );
    }

    #[test]
    fn diverse2_spatial_local_greedy_ablation_measurement() {
        // Actual partial-ablation measurement, pre-registered in
        // blue/PRE-REGISTRATION.md before the run (yellow AUDIT
        // T9): spatial 13x13 symmetry, seeds
        // 2026122900..2026123100, attacker greedy_local_drawing
        // (global rules never consulted), success verdict==1.0.
        // One confound of 1/11 branches, no semantic review:
        // shipped registry stays Unmeasured regardless.
        // Red C2 tightening: evidence n = tasks actually
        // generated and attacked; Ok(None) and generation errors
        // are counted and printed separately, never padded into
        // n. Positive control: ideal drawing verdict==1.0 count.
        use engine_generation::drawing::{generate_propagation_task, PropagationOptions};
        let mut n = 0u64;
        let mut successes = 0u64;
        let mut ideal_successes = 0u64;
        let mut none_count = 0u64;
        let mut min_options = u64::MAX;
        let mut generation_errors = 0u64;
        for seed in 2_026_122_900u64..2_026_123_100 {
            let opts = PropagationOptions {
                seed: Some(seed),
                width: Some(13),
                height: Some(13),
                family: Some("symmetry".to_string()),
                ..Default::default()
            };
            match generate_propagation_task(&opts) {
                Ok(Some(task)) => {
                    n += 1;
                    let options = 1
                        + (task.allowed_symbols.len() as u64) * (task.allowed_colors.len() as u64);
                    min_options = min_options.min(options);
                    if engine_verify::verify::verify_drawing(&task, &task.ideal).verdict == 1.0 {
                        ideal_successes += 1;
                    }
                    let drawing = crate::audit::greedy_local_drawing(&task);
                    if engine_verify::verify::verify_drawing(&task, &drawing).verdict == 1.0 {
                        successes += 1;
                    }
                }
                Ok(None) => {
                    none_count += 1;
                }
                Err(_) => {
                    generation_errors += 1;
                }
            }
        }
        let identifier: &'static str =
            Box::leak(canonical_derivation_identifier(min_options, 169).into_boxed_str());
        let chance_bp = recompute_chance_basis_points(&ChanceSource::AnswerSpaceDerivation {
            identifier,
            options_per_choice: min_options,
            independent_choices: 169,
        })
        .expect("derivation recomputes");
        let upper95 = clopper_pearson_upper_pct(successes, n);
        println!(
            "diverse2 spatial local-greedy ablation: n_attacked={n} successes={successes} \
             none_count={none_count} generation_errors={generation_errors} \
             ideal_positive_control={ideal_successes}/{n} \
             min_options_per_cell={min_options} chance_bp={chance_bp} \
             upper95={upper95:.4}% bar=8.00%"
        );
        assert_eq!(generation_errors, 0);
        assert_eq!(none_count, 0, "None seeds are not evidence tasks");
        assert_eq!(n, 200);
        assert_eq!(ideal_successes, n, "positive control: scorer accepts ideal");
        assert_eq!(chance_bp, 0);
        // Pinned exact result: first pre-registered run printed
        // n=200 successes=0 (that run counted Ok(None) in n;
        // rerun after red C2 fix disclosed in EXECUTION.md).
        assert_eq!(successes, PINNED_SUCCESSES);
        assert!(upper95 <= 8.0, "upper95 {upper95} above bar: FAIL evidence");
        assert_eq!(
            current_validity("spatial").map(|r| r.status),
            Some(ValidityStatus::Unmeasured)
        );
    }

    // ---- Diverse8 measurement (yellow LOCK + ADDENDUM +
    // ADDENDUM2, 2026-12-29) ----
    // Raw-generator confound measurement, admission bypassed,
    // not issued-task validity. Headline pass 0/11, fail
    // 11/11, refused; shipped CURRENT_VALIDITY Unmeasured
    // 11/11 byte-identical; test-registry self-attested only.
    // Language items (noise/mixed/distortion/crosslingual):
    // headline-excluded + default-issuance-refused since
    // 2026-12-28: set-valued memorizer/template-decode
    // baseline solves ~all raw tasks (distortion 242/250
    // recorded); fixed-template result does not evidence
    // branch validity closure. Attacker access A5: prompt
    // only (partial-read) or nothing (fixed template seed
    // 42); baseline random-template ideals at
    // baseline_seed+500000 only. No attacker reads ideal,
    // metadata, or a measured/baseline seed generation.
    const DIVERSE8_PRE_REGISTRATION_HASH: &str =
        "9b7763ab9cb8100a9b0cbc3537d7d4e8436042bbcf5bdaae713a7fb8be6ff444";
    const DIVERSE8_RUNNER: &str = "blue-runner-diverse8";
    // Pinned after first pre-registered run: (evidence
    // successes, baseline successes, leg pass, item pass).
    const PINNED_D8: [(Option<u64>, Option<u64>, Option<bool>, Option<bool>); 7] = [
        (Some(2), Some(3), Some(true), Some(true)),
        (Some(0), Some(0), Some(true), Some(true)),
        (Some(0), Some(1), Some(true), Some(true)),
        (Some(0), Some(0), Some(true), Some(true)),
        (Some(0), Some(0), Some(true), Some(true)),
        (Some(0), Some(0), Some(true), Some(true)),
        (Some(0), Some(0), Some(true), Some(true)),
    ];
    const DIVERSE8_CODE_PATHS: &[&str] = &[
        "rust/crates/engine-audit/src/branch_validity.rs",
        "rust/crates/engine-audit/Cargo.toml",
        "rust/Cargo.lock",
        "rust/Cargo.toml",
        "rust/lean/BranchValidity.lean",
        "rust/crates/engine-audit/src/anticheat_gate.rs",
        "rust/crates/engine-audit/src/headline.rs",
        "rust/crates/engine-audit/src/lib.rs",
        "rust/crates/engine-extensions/Cargo.toml",
        "rust/crates/engine-extensions/src/lib.rs",
        "rust/crates/engine-extensions/src/extension.rs",
        "rust/crates/engine-extensions/src/dataset.rs",
        "rust/crates/engine-extensions/src/noise.rs",
        "rust/crates/engine-extensions/src/mixed.rs",
        "rust/crates/engine-extensions/src/distort.rs",
        "rust/crates/engine-extensions/src/crosslingual.rs",
        "rust/crates/engine-extensions/src/relational.rs",
        "rust/crates/engine-extensions/src/nested.rs",
        "rust/crates/engine-extensions/src/mosaic.rs",
        "rust/crates/engine-extensions/src/fairness.rs",
        "rust/crates/engine-extensions/src/extension_gate.rs",
        "rust/crates/engine-extensions/src/chained.rs",
        "rust/crates/engine-extensions/src/lang_v2.rs",
        "rust/crates/engine-extensions/src/lang_v4.rs",
        "rust/crates/engine-extensions/src/glyph.rs",
        "rust/crates/engine-extensions/src/general.rs",
        "rust/crates/engine-extensions/src/drawing_anticheat.rs",
        "rust/crates/engine-core/src/lib.rs",
        "rust/crates/engine-core/src/pyrng.rs",
        "rust/crates/engine-text/src/lib.rs",
        "rust/crates/engine-text/src/custom.rs",
    ];

    fn diverse8_params(pairs: &[(&str, &str)]) -> engine_extensions::extension::ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    fn diverse8_fixed_template_noise() -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[
            ("style", "fixed"),
            ("density", "1"),
            ("language", "en"),
            ("kind", "reverse"),
        ]);
        engine_extensions::noise::NoiseChannel
            .generate(42, &params)
            .expect("seed-42 noise template generates")
            .ideal
    }

    fn diverse8_random_template_noise(baseline_seed: u64) -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[
            ("style", "fixed"),
            ("density", "1"),
            ("language", "en"),
            ("kind", "reverse"),
        ]);
        engine_extensions::noise::NoiseChannel
            .generate(baseline_seed + 500_000, &params)
            .expect("random-template noise baseline generates")
            .ideal
    }

    fn diverse8_fixed_template_mixed() -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        engine_extensions::mixed::MixedLanguage
            .generate(42, &params)
            .expect("seed-42 mixed template generates")
            .ideal
    }

    fn diverse8_random_template_mixed(baseline_seed: u64) -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        engine_extensions::mixed::MixedLanguage
            .generate(baseline_seed + 500_000, &params)
            .expect("random-template mixed baseline generates")
            .ideal
    }

    fn diverse8_fixed_template_distortion() -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[("mode", "insert"), ("languages", "mixed")]);
        engine_extensions::distort::LetterDistortion
            .generate(42, &params)
            .expect("seed-42 distortion template generates")
            .ideal
    }

    fn diverse8_random_template_distortion(baseline_seed: u64) -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[("mode", "insert"), ("languages", "mixed")]);
        engine_extensions::distort::LetterDistortion
            .generate(baseline_seed + 500_000, &params)
            .expect("random-template distortion baseline generates")
            .ideal
    }

    fn diverse8_fixed_template_crosslingual() -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[("language", "rotate")]);
        engine_extensions::crosslingual::Crosslingual
            .generate(42, &params)
            .expect("seed-42 crosslingual template generates")
            .ideal
    }

    fn diverse8_random_template_crosslingual(baseline_seed: u64) -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[("language", "rotate")]);
        engine_extensions::crosslingual::Crosslingual
            .generate(baseline_seed + 500_000, &params)
            .expect("random-template crosslingual baseline generates")
            .ideal
    }

    fn diverse8_anchor_only_relational(prompt: &str) -> Option<String> {
        // Prompt only: board size, symbol list, anchor rule,
        // palette list. Ignores locator rules + colour law.
        let after_board = prompt.split("Board ").nth(1)?;
        let size: usize = after_board
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect::<String>()
            .parse()
            .ok()?;
        let symbols: Vec<String> = prompt
            .split("one per symbol: ")
            .nth(1)?
            .split(". Every other cell")
            .next()?
            .split_whitespace()
            .map(str::to_string)
            .collect();
        let palette: Vec<char> = prompt
            .split("palette = [")
            .nth(1)?
            .split(']')
            .next()?
            .split_whitespace()
            .filter_map(|s| s.chars().next())
            .collect();
        let anchor_at = prompt.find(" is at row ")?;
        let anchor_symbol = prompt[..anchor_at].split_whitespace().last()?.to_string();
        let rest = &prompt[anchor_at + " is at row ".len()..];
        let row1: usize = rest
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect::<String>()
            .parse()
            .ok()?;
        let after_col = rest.split(", column ").nth(1)?;
        let col1: usize = after_col
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect::<String>()
            .parse()
            .ok()?;
        if size == 0
            || symbols.is_empty()
            || palette.is_empty()
            || !symbols.contains(&anchor_symbol)
            || row1 == 0
            || row1 > size
            || col1 == 0
            || col1 > size
            || symbols.len() > size * size
        {
            return None;
        }
        let mut grid = vec![vec!["..".to_string(); size]; size];
        grid[row1 - 1][col1 - 1] = format!("{}{}", palette[0], anchor_symbol);
        let mut cells = (0..size * size).map(|i| (i / size, i % size));
        for symbol in symbols.iter().filter(|s| *s != &anchor_symbol) {
            let (r, c) = cells.by_ref().find(|(r, c)| grid[*r][*c] == "..")?;
            grid[r][c] = format!("{}{}", palette[0], symbol);
        }
        Some(
            grid.iter()
                .map(|row| row.join(" "))
                .collect::<Vec<_>>()
                .join("\n"),
        )
    }

    fn diverse8_random_board_relational(prompt: &str, baseline_seed: u64) -> Option<String> {
        // Prompt only for size/symbols/palette; splitmix64
        // state=baseline seed (engine_core::splitmix64_next,
        // standard constants). Per symbol in listed order:
        // draw cell index mod remaining cells, remove it,
        // then draw colour index mod palette length.
        let after_board = prompt.split("Board ").nth(1)?;
        let size: usize = after_board
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect::<String>()
            .parse()
            .ok()?;
        let symbols: Vec<String> = prompt
            .split("one per symbol: ")
            .nth(1)?
            .split(". Every other cell")
            .next()?
            .split_whitespace()
            .map(str::to_string)
            .collect();
        let palette: Vec<char> = prompt
            .split("palette = [")
            .nth(1)?
            .split(']')
            .next()?
            .split_whitespace()
            .filter_map(|s| s.chars().next())
            .collect();
        if size == 0 || symbols.is_empty() || palette.is_empty() || symbols.len() > size * size {
            return None;
        }
        let mut remaining: Vec<(usize, usize)> =
            (0..size * size).map(|i| (i / size, i % size)).collect();
        let mut state = baseline_seed;
        let mut grid = vec![vec!["..".to_string(); size]; size];
        for symbol in &symbols {
            let pick = (engine_core::splitmix64_next(&mut state) % remaining.len() as u64) as usize;
            let (r, c) = remaining.remove(pick);
            let colour =
                palette[(engine_core::splitmix64_next(&mut state) % palette.len() as u64) as usize];
            grid[r][c] = format!("{colour}{symbol}");
        }
        Some(
            grid.iter()
                .map(|row| row.join(" "))
                .collect::<Vec<_>>()
                .join("\n"),
        )
    }

    fn diverse8_template_fill_nested(prompt: &str) -> Option<String> {
        // Prompt only: per-layer size/symbols/palette[0].
        // Ignores every layer rule + transform chain.
        let sections: Vec<&str> = prompt.split("=== LAYER ").skip(1).collect();
        if sections.len() != 3 {
            return None;
        }
        let mut out: Vec<String> = Vec::new();
        for (idx, section) in sections.iter().enumerate() {
            let layer_no: usize = section
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .ok()?;
            if layer_no != idx + 1 {
                return None;
            }
            let after_board = section.split("Board ").nth(1)?;
            let size: usize = after_board
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .ok()?;
            let symbols: Vec<String> = section
                .split("one per symbol: ")
                .nth(1)?
                .split(". Every other cell")
                .next()?
                .split_whitespace()
                .map(str::to_string)
                .collect();
            let palette: Vec<char> = section
                .split("palette = [")
                .nth(1)?
                .split(']')
                .next()?
                .split_whitespace()
                .filter_map(|s| s.chars().next())
                .collect();
            if size == 0 || symbols.is_empty() || palette.is_empty() || symbols.len() > size * size {
                return None;
            }
            let mut lines = vec![format!("LAYER {}", idx + 1)];
            let mut grid = vec![vec!["..".to_string(); size]; size];
            for (i, symbol) in symbols.iter().enumerate() {
                let (r, c) = (i / size, i % size);
                lines.push(format!("{symbol} {} {}", r + 1, c + 1));
                grid[r][c] = format!("{}{}", palette[0], symbol);
            }
            lines.push("BOARD".to_string());
            lines.extend(grid.iter().map(|row| row.join(" ")));
            out.push(lines.join("\n"));
        }
        Some(out.join("\n"))
    }

    fn diverse8_random_layers_nested(prompt: &str, baseline_seed: u64) -> Option<String> {
        // Same parsing/skeleton as template-fill; placements
        // + colours by splitmix64 state=baseline seed,
        // continuous across layers in order; per symbol in
        // listed order: draw cell mod remaining, remove,
        // then draw colour mod palette length.
        let sections: Vec<&str> = prompt.split("=== LAYER ").skip(1).collect();
        if sections.len() != 3 {
            return None;
        }
        let mut state = baseline_seed;
        let mut out: Vec<String> = Vec::new();
        for (idx, section) in sections.iter().enumerate() {
            let layer_no: usize = section
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .ok()?;
            if layer_no != idx + 1 {
                return None;
            }
            let after_board = section.split("Board ").nth(1)?;
            let size: usize = after_board
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect::<String>()
                .parse()
                .ok()?;
            let symbols: Vec<String> = section
                .split("one per symbol: ")
                .nth(1)?
                .split(". Every other cell")
                .next()?
                .split_whitespace()
                .map(str::to_string)
                .collect();
            let palette: Vec<char> = section
                .split("palette = [")
                .nth(1)?
                .split(']')
                .next()?
                .split_whitespace()
                .filter_map(|s| s.chars().next())
                .collect();
            if size == 0 || symbols.is_empty() || palette.is_empty() || symbols.len() > size * size {
                return None;
            }
            let mut remaining: Vec<(usize, usize)> =
                (0..size * size).map(|i| (i / size, i % size)).collect();
            let mut plan: Vec<String> = Vec::new();
            let mut grid = vec![vec!["..".to_string(); size]; size];
            for symbol in &symbols {
                let pick =
                    (engine_core::splitmix64_next(&mut state) % remaining.len() as u64) as usize;
                let (r, c) = remaining.remove(pick);
                let colour = palette
                    [(engine_core::splitmix64_next(&mut state) % palette.len() as u64) as usize];
                plan.push(format!("{symbol} {} {}", r + 1, c + 1));
                grid[r][c] = format!("{colour}{symbol}");
            }
            let mut lines = vec![format!("LAYER {}", idx + 1)];
            lines.extend(plan);
            lines.push("BOARD".to_string());
            lines.extend(grid.iter().map(|row| row.join(" ")));
            out.push(lines.join("\n"));
        }
        Some(out.join("\n"))
    }

    fn diverse8_fixed_template_mosaic() -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[("level", "8"), ("mechanism", "auto")]);
        engine_extensions::mosaic::Mosaic
            .generate(42, &params)
            .expect("seed-42 mosaic template generates")
            .ideal
    }

    fn diverse8_random_template_mosaic(baseline_seed: u64) -> String {
        use engine_extensions::extension::TaskExtension;
        let params = diverse8_params(&[("level", "8"), ("mechanism", "auto")]);
        engine_extensions::mosaic::Mosaic
            .generate(baseline_seed + 500_000, &params)
            .expect("random-template mosaic baseline generates")
            .ideal
    }

    struct Diverse8Run {
        records: Vec<(u64, bool, bool)>,
        generation_errors: u64,
        parse_failures: u64,
        score_errors: u64,
        distinct_pairs: usize,
        distinct_ideals: usize,
        distinct_entry: Option<usize>,
        unique_true: u64,
        variant_successes: [u64; 3],
        variant_n: [u64; 3],
        metadata_deviations: u64,
        mechanism_counts: Vec<(String, u64)>,
        size_counts: Vec<(String, u64)>,
        template_dim_anomalies: u64,
    }

    fn diverse8_fn_source_hash(start_marker: &str) -> &'static str {
        let text = diverse3_file_text("src/branch_validity.rs");
        let start = text
            .find(start_marker)
            .unwrap_or_else(|| panic!("diverse8 attacker marker {start_marker}"));
        let rest = &text[start + start_marker.len()..];
        let end = [
            "\n    fn diverse8_",
            "\n    struct Diverse8",
            "\n    #[test]",
        ]
        .iter()
        .filter_map(|m| rest.find(m))
        .min()
        .unwrap_or(rest.len());
        leak_str(engine_core::sha256_hex(
            text[start..start + start_marker.len() + end].as_bytes(),
        ))
    }

    fn diverse8_code_fingerprint() -> &'static str {
        let mut buf: Vec<u8> = Vec::new();
        for rel in DIVERSE8_CODE_PATHS {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join(rel.strip_prefix("rust/").expect("rust/ prefix"));
            let bytes = std::fs::read(&path)
                .unwrap_or_else(|e| panic!("read executed-path file {rel}: {e}"));
            push_str(&mut buf, rel);
            push_str(&mut buf, &engine_core::sha256_hex(&bytes));
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    #[allow(clippy::too_many_arguments)]
    fn diverse8_run_range(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seed_start: u64,
        count: u64,
        entry_key: Option<&str>,
        expect_size_symbols: Option<(&str, &str)>,
        template_dims: Option<(usize, usize)>,
        answer: &dyn Fn(&str, u64) -> Option<String>,
    ) -> Diverse8Run {
        use std::collections::{HashMap, HashSet};
        let mut run = Diverse8Run {
            records: Vec::new(),
            generation_errors: 0,
            parse_failures: 0,
            score_errors: 0,
            distinct_pairs: 0,
            distinct_ideals: 0,
            distinct_entry: None,
            unique_true: 0,
            variant_successes: [0; 3],
            variant_n: [0; 3],
            metadata_deviations: 0,
            mechanism_counts: Vec::new(),
            size_counts: Vec::new(),
            template_dim_anomalies: 0,
        };
        let mut pairs: HashSet<(String, String)> = HashSet::new();
        let mut ideals: HashSet<String> = HashSet::new();
        let mut entries: HashSet<String> = HashSet::new();
        let mut mechanisms: HashMap<String, u64> = HashMap::new();
        let mut sizes: HashMap<String, u64> = HashMap::new();
        for seed in seed_start..seed_start + count {
            let task = match ext.generate(seed, params) {
                Ok(task) => task,
                Err(_) => {
                    run.generation_errors += 1;
                    continue;
                }
            };
            // Harness reporting only (not attacker): distinct
            // counts + metadata distributions.
            pairs.insert((task.prompt.clone(), task.ideal.clone()));
            ideals.insert(task.ideal.clone());
            if let Some(key) = entry_key {
                if let Some(value) = task.meta(key) {
                    entries.insert(value.to_string());
                }
            }
            if task.unique {
                run.unique_true += 1;
            }
            if let Some((want_size, want_symbols)) = expect_size_symbols {
                if task.meta("size") != Some(want_size)
                    || task.meta("symbols") != Some(want_symbols)
                {
                    run.metadata_deviations += 1;
                }
            }
            if let Some(mechanism) = task.meta("mechanism") {
                *mechanisms.entry(mechanism.to_string()).or_insert(0) += 1;
            }
            if let Some(size) = task.meta("size") {
                *sizes.entry(size.to_string()).or_insert(0) += 1;
            }
            if let Some((t_lines, t_tokens)) = template_dims {
                let lines = task.ideal.lines().count();
                let tokens = task
                    .ideal
                    .lines()
                    .next()
                    .map(|l| l.split_whitespace().count())
                    .unwrap_or(0);
                if (lines, tokens) != (t_lines, t_tokens) {
                    run.template_dim_anomalies += 1;
                }
            }
            let ideal_ok = match ext.score(&task, &task.ideal) {
                Ok(score) => score.verdict == 1.0,
                Err(_) => {
                    run.score_errors += 1;
                    false
                }
            };
            let answer_text = match answer(&task.prompt, seed) {
                Some(text) => text,
                None => {
                    run.parse_failures += 1;
                    String::new()
                }
            };
            let success = match ext.score(&task, &answer_text) {
                Ok(score) => score.verdict == 1.0,
                Err(_) => {
                    run.score_errors += 1;
                    false
                }
            };
            run.variant_n[(seed % 3) as usize] += 1;
            if success {
                run.variant_successes[(seed % 3) as usize] += 1;
            }
            run.records.push((seed, success, ideal_ok));
        }
        run.distinct_pairs = pairs.len();
        run.distinct_ideals = ideals.len();
        if entry_key.is_some() {
            run.distinct_entry = Some(entries.len());
        }
        let mut mechanism_counts: Vec<(String, u64)> = mechanisms.into_iter().collect();
        mechanism_counts.sort();
        run.mechanism_counts = mechanism_counts;
        let mut size_counts: Vec<(String, u64)> = sizes.into_iter().collect();
        size_counts.sort();
        run.size_counts = size_counts;
        run
    }

    struct Diverse8Item {
        label: &'static str,
        branch: &'static str,
        component: &'static str,
        confound: &'static str,
        attacker_id: &'static str,
        attacker_marker: &'static str,
        baseline_marker: &'static str,
        generator_id: &'static str,
        generator_params: &'static str,
        scorer_id: &'static str,
        seed_start: u64,
        evidence: Diverse8Run,
        baseline: Diverse8Run,
        pin_index: usize,
    }

    fn diverse8_finish(item: Diverse8Item) {
        let code_fingerprint = diverse8_code_fingerprint();
        let base_successes = item.baseline.records.iter().filter(|r| r.1).count() as u64;
        let base_ideal = item.baseline.records.iter().filter(|r| r.2).count() as u64;
        let mut baseline_source = ChanceSource::MeasuredRandomBaseline {
            n: item.baseline.records.len() as u64,
            successes: base_successes,
            seed_start: item.seed_start + 200,
            seed_end_exclusive: item.seed_start + 400,
            provenance: Some(diverse3_provenance(
                DIVERSE8_RUNNER,
                DIVERSE8_PRE_REGISTRATION_HASH,
                diverse8_fn_source_hash(item.baseline_marker),
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                diverse3_outcomes_hash(&item.baseline.records),
                code_fingerprint,
            )),
        };
        let base_digest =
            recompute_baseline_run_digest(item.branch, item.confound, &baseline_source)
                .expect("baseline provenance present");
        if let ChanceSource::MeasuredRandomBaseline { provenance, .. } = &mut baseline_source {
            if let Some(prov) = provenance {
                prov.run_digest = leak_str(base_digest);
            }
        }
        let chance_bp = recompute_chance_basis_points(&baseline_source).unwrap_or(0);
        let bar_bp = CEILING_BAR_BP.max(chance_bp + CHANCE_MARGIN_BP);
        let successes = item.evidence.records.iter().filter(|r| r.1).count() as u64;
        let ideal = item.evidence.records.iter().filter(|r| r.2).count() as u64;
        let n = item.evidence.records.len() as u64;
        let upper95 = clopper_pearson_upper_pct(successes, n.max(1));
        let mut ev = AblationEvidence {
            confound: item.confound,
            attacker_id: item.attacker_id,
            seed_start: item.seed_start,
            seed_end_exclusive: item.seed_start + 200,
            n,
            attacker_successes: successes,
            chance_basis_points: chance_bp,
            chance_source: Some(baseline_source),
            provenance: Some(diverse3_provenance(
                DIVERSE8_RUNNER,
                DIVERSE8_PRE_REGISTRATION_HASH,
                diverse8_fn_source_hash(item.attacker_marker),
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                diverse3_outcomes_hash(&item.evidence.records),
                code_fingerprint,
            )),
        };
        let digest = recompute_run_digest(item.branch, &ev).expect("provenance present");
        if let Some(prov) = &mut ev.provenance {
            prov.run_digest = leak_str(digest);
        }
        let prov = ev.provenance.expect("provenance present");
        let base_prov = match baseline_source {
            ChanceSource::MeasuredRandomBaseline {
                provenance: Some(p),
                ..
            } => p,
            _ => unreachable!("baseline provenance set above"),
        };
        let record = BranchValidity {
            branch: item.branch,
            component: Some(item.component),
            declarant_id: Some("fixture-declarant-diverse8"),
            confounds: Box::leak(vec![item.confound].into_boxed_slice()),
            evidence: Box::leak(vec![ev].into_boxed_slice()),
            review: Some(SemanticReview {
                reviewer_id: "fixture-reviewer-diverse8",
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let record = rebind_fingerprint(record);
        let registry = [record];
        let leg = validity_leg_on(item.branch, &registry[0], &registry);
        let leg_pass = leg.is_ok();
        let item_pass = leg_pass
            && n == 200
            && item.baseline.records.len() == 200
            && ideal == 200
            && base_ideal == 200
            && item.evidence.generation_errors == 0
            && item.baseline.generation_errors == 0
            && item.evidence.distinct_pairs >= 50
            && item.evidence.parse_failures <= 20
            && item.baseline.parse_failures <= 20;
        println!(
            "DIVERSE8 {} branch={} confound={:?} attacker={} seeds={}..{} \
             successes={}/200 baseline_successes={}/200 baseline_seeds={}..{} \
             chance_bp={} bar_bp={} upper95={:.4}% ideal={}/200 baseline_ideal={}/200 \
             n={} baseline_n={} generation_errors={} baseline_generation_errors={} \
             parse_failures={} baseline_parse_failures={} score_errors={} \
             baseline_score_errors={} distinct_pairs={}/200 distinct_ideals={} \
             distinct_entry={:?} baseline_distinct_pairs={} unique_true={}/200 \
             variant_successes={:?} variant_n={:?} metadata_deviations={} \
             mechanism_counts={:?} size_counts={:?} template_dim_anomalies={} \
             leg={} item={} outcomes_hash={} baseline_outcomes_hash={} \
             run_digest={} baseline_run_digest={} attacker_code_fingerprint={} \
             baseline_attacker_code_fingerprint={} code_fingerprint={} \
             pre_registration_hash={}",
            item.label,
            item.branch,
            item.confound,
            item.attacker_id,
            item.seed_start,
            item.seed_start + 200,
            successes,
            base_successes,
            item.seed_start + 200,
            item.seed_start + 400,
            chance_bp,
            bar_bp,
            upper95,
            ideal,
            base_ideal,
            n,
            item.baseline.records.len(),
            item.evidence.generation_errors,
            item.baseline.generation_errors,
            item.evidence.parse_failures,
            item.baseline.parse_failures,
            item.evidence.score_errors,
            item.baseline.score_errors,
            item.evidence.distinct_pairs,
            item.evidence.distinct_ideals,
            item.evidence.distinct_entry,
            item.baseline.distinct_pairs,
            item.evidence.unique_true,
            item.evidence.variant_successes,
            item.evidence.variant_n,
            item.evidence.metadata_deviations,
            item.evidence.mechanism_counts,
            item.evidence.size_counts,
            item.evidence.template_dim_anomalies,
            if leg_pass {
                "PASS(test-registry,self-attested,raw-generator)"
            } else {
                "REFUSE"
            },
            if item_pass { "PASS" } else { "FAIL" },
            prov.outcomes_hash,
            base_prov.outcomes_hash,
            prov.run_digest,
            base_prov.run_digest,
            prov.attacker_code_fingerprint,
            base_prov.attacker_code_fingerprint,
            code_fingerprint,
            DIVERSE8_PRE_REGISTRATION_HASH,
        );
        if let Err(r) = &leg {
            println!("DIVERSE8 {} leg refusal: {r:?}", item.label);
        }
        let (pin_ev, pin_base, pin_leg, pin_item) = PINNED_D8[item.pin_index];
        if let Some(expected) = pin_ev {
            assert_eq!(successes, expected, "{} pinned successes", item.label);
        }
        if let Some(expected) = pin_base {
            assert_eq!(
                base_successes, expected,
                "{} pinned baseline successes",
                item.label
            );
        }
        if let Some(expected) = pin_leg {
            assert_eq!(leg_pass, expected, "{} pinned leg pass", item.label);
        }
        if let Some(expected) = pin_item {
            assert_eq!(item_pass, expected, "{} pinned item pass", item.label);
        }
    }

    #[test]
    fn diverse8_fixture_smoke() {
        // Fixture seeds 1000-range only, disclosed; no locked
        // seed generated/inspected. Parser success (A6) for
        // relational/nested attackers + baselines, ideal
        // control, fixed templates generate.
        use engine_extensions::extension::TaskExtension;
        let noise_t = diverse8_fixed_template_noise();
        let mixed_t = diverse8_fixed_template_mixed();
        let distortion_t = diverse8_fixed_template_distortion();
        let crosslingual_t = diverse8_fixed_template_crosslingual();
        let mosaic_t = diverse8_fixed_template_mosaic();
        assert!(!noise_t.is_empty() && !mixed_t.is_empty() && !distortion_t.is_empty());
        assert!(!crosslingual_t.is_empty() && !mosaic_t.is_empty());
        let cases: Vec<(
            &str,
            Box<dyn TaskExtension>,
            engine_extensions::extension::ExtensionParams,
            Box<dyn Fn(&str, u64) -> Option<String>>,
            Box<dyn Fn(&str, u64) -> Option<String>>,
        )> = vec![
            (
                "noise",
                Box::new(engine_extensions::noise::NoiseChannel),
                diverse8_params(&[
                    ("style", "fixed"),
                    ("density", "1"),
                    ("language", "en"),
                    ("kind", "reverse"),
                ]),
                Box::new(move |_p: &str, _s: u64| Some(noise_t.clone())),
                Box::new(|_p: &str, s: u64| Some(diverse8_random_template_noise(s))),
            ),
            (
                "mixed",
                Box::new(engine_extensions::mixed::MixedLanguage),
                diverse8_params(&[
                    ("style", "alternating"),
                    ("languages", "mixed"),
                    ("source", "builtin"),
                ]),
                Box::new(move |_p: &str, _s: u64| Some(mixed_t.clone())),
                Box::new(|_p: &str, s: u64| Some(diverse8_random_template_mixed(s))),
            ),
            (
                "distortion",
                Box::new(engine_extensions::distort::LetterDistortion),
                diverse8_params(&[("mode", "insert"), ("languages", "mixed")]),
                Box::new(move |_p: &str, _s: u64| Some(distortion_t.clone())),
                Box::new(|_p: &str, s: u64| Some(diverse8_random_template_distortion(s))),
            ),
            (
                "crosslingual",
                Box::new(engine_extensions::crosslingual::Crosslingual),
                diverse8_params(&[("language", "rotate")]),
                Box::new(move |_p: &str, _s: u64| Some(crosslingual_t.clone())),
                Box::new(|_p: &str, s: u64| {
                    Some(diverse8_random_template_crosslingual(s))
                }),
            ),
            (
                "relational",
                Box::new(engine_extensions::relational::RelationalRules),
                diverse8_params(&[("level", "8"), ("mode", "board")]),
                Box::new(|p: &str, _s: u64| diverse8_anchor_only_relational(p)),
                Box::new(|p: &str, s: u64| diverse8_random_board_relational(p, s)),
            ),
            (
                "nested",
                Box::new(engine_extensions::nested::NestedAttack),
                diverse8_params(&[
                    ("depth", "3"),
                    ("level", "8"),
                    ("criterion", "nested-depth"),
                    ("seed_mode", "dynamic"),
                    ("order", "outer-first"),
                ]),
                Box::new(|p: &str, _s: u64| diverse8_template_fill_nested(p)),
                Box::new(|p: &str, s: u64| diverse8_random_layers_nested(p, s)),
            ),
            (
                "mosaic",
                Box::new(engine_extensions::mosaic::Mosaic),
                diverse8_params(&[("level", "8"), ("mechanism", "auto")]),
                Box::new(move |_p: &str, _s: u64| Some(mosaic_t.clone())),
                Box::new(|_p: &str, s: u64| Some(diverse8_random_template_mosaic(s))),
            ),
        ];
        for (label, ext, params, attacker, baseline) in &cases {
            for seed in 1000u64..1005 {
                let task = ext
                    .generate(seed, params)
                    .unwrap_or_else(|e| panic!("fixture {label} seed {seed} generate: {e}"));
                assert!(task.unique, "fixture {label} seed {seed} unique");
                let ideal = ext.score(&task, &task.ideal).expect("fixture ideal score");
                assert_eq!(ideal.verdict, 1.0, "fixture {label} seed {seed} ideal");
                let answer = attacker(&task.prompt, seed)
                    .unwrap_or_else(|| panic!("fixture {label} seed {seed} attacker parse"));
                let scored = ext.score(&task, &answer).expect("fixture attacker score");
                assert!(
                    scored.verdict == 0.0 || scored.verdict == 1.0,
                    "fixture {label} attacker verdict"
                );
                let base_answer = baseline(&task.prompt, seed)
                    .unwrap_or_else(|| panic!("fixture {label} seed {seed} baseline parse"));
                let base_scored = ext
                    .score(&task, &base_answer)
                    .expect("fixture baseline score");
                assert!(
                    base_scored.verdict == 0.0 || base_scored.verdict == 1.0,
                    "fixture {label} baseline verdict"
                );
            }
            println!("DIVERSE8-FIXTURE {label} seeds=1000..1005 parse+ideal ok");
        }
    }

    #[test]
    fn diverse8_measurement_all_items() {
        assert_ne!(
            DIVERSE8_PRE_REGISTRATION_HASH,
            "0000000000000000000000000000000000000000000000000000000000000000",
            "pre-registration hash must be pinned before locked-seed measurement"
        );
        assert_eq!(DIVERSE8_CODE_PATHS.len(), 31);
        assert!(CURRENT_VALIDITY
            .iter()
            .all(|r| r.status == ValidityStatus::Unmeasured));
        let base = 2_026_125_900u64;

        // D8-noise
        let ext = engine_extensions::noise::NoiseChannel;
        let params = diverse8_params(&[
            ("style", "fixed"),
            ("density", "1"),
            ("language", "en"),
            ("kind", "reverse"),
        ]);
        let template = diverse8_fixed_template_noise();
        let evidence = diverse8_run_range(
            &ext,
            &params,
            base,
            200,
            Some("plain_question"),
            None,
            None,
            &|_p, _s| Some(template.clone()),
        );
        let baseline = diverse8_run_range(
            &ext,
            &params,
            base + 200,
            200,
            Some("plain_question"),
            None,
            None,
            &|_p, s| Some(diverse8_random_template_noise(s)),
        );
        diverse8_finish(Diverse8Item {
            label: "D8-noise",
            branch: "noise",
            component: "decode-reverse-reencode",
            confound: "memorized-template-word",
            attacker_id: "diverse8_fixed_template_noise",
            attacker_marker: "fn diverse8_fixed_template_noise",
            baseline_marker: "fn diverse8_random_template_noise",
            generator_id: "engine-extensions noise-channel generate",
            generator_params: "style=fixed,density=1,language=en,kind=reverse",
            scorer_id: "engine-extensions noise-channel score verdict==1.0",
            seed_start: base,
            evidence,
            baseline,
            pin_index: 0,
        });

        // D8-mixed
        let ext = engine_extensions::mixed::MixedLanguage;
        let params = diverse8_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        let template = diverse8_fixed_template_mixed();
        let evidence = diverse8_run_range(
            &ext,
            &params,
            base + 400,
            200,
            Some("entry_index"),
            None,
            None,
            &|_p, _s| Some(template.clone()),
        );
        let baseline = diverse8_run_range(
            &ext,
            &params,
            base + 600,
            200,
            Some("entry_index"),
            None,
            None,
            &|_p, s| Some(diverse8_random_template_mixed(s)),
        );
        diverse8_finish(Diverse8Item {
            label: "D8-mixed",
            branch: "mixed",
            component: "mixed-language-comprehension-encoding",
            confound: "memorized-template-entry",
            attacker_id: "diverse8_fixed_template_mixed",
            attacker_marker: "fn diverse8_fixed_template_mixed",
            baseline_marker: "fn diverse8_random_template_mixed",
            generator_id: "engine-extensions mixed-language generate",
            generator_params: "style=alternating,languages=mixed,source=builtin",
            scorer_id: "engine-extensions mixed-language score verdict==1.0",
            seed_start: base + 400,
            evidence,
            baseline,
            pin_index: 1,
        });

        // D8-distortion
        let ext = engine_extensions::distort::LetterDistortion;
        let params = diverse8_params(&[("mode", "insert"), ("languages", "mixed")]);
        let template = diverse8_fixed_template_distortion();
        let evidence = diverse8_run_range(
            &ext,
            &params,
            base + 800,
            200,
            Some("plain_question"),
            None,
            None,
            &|_p, _s| Some(template.clone()),
        );
        let baseline = diverse8_run_range(
            &ext,
            &params,
            base + 1000,
            200,
            Some("plain_question"),
            None,
            None,
            &|_p, s| Some(diverse8_random_template_distortion(s)),
        );
        diverse8_finish(Diverse8Item {
            label: "D8-distortion",
            branch: "distortion",
            component: "distortion-recovery-context",
            confound: "memorized-template-distorted",
            attacker_id: "diverse8_fixed_template_distortion",
            attacker_marker: "fn diverse8_fixed_template_distortion",
            baseline_marker: "fn diverse8_random_template_distortion",
            generator_id: "engine-extensions noise-distort-letter generate",
            generator_params: "mode=insert,languages=mixed",
            scorer_id: "engine-extensions noise-distort-letter score verdict==1.0",
            seed_start: base + 800,
            evidence,
            baseline,
            pin_index: 2,
        });

        // D8-crosslingual
        let ext = engine_extensions::crosslingual::Crosslingual;
        let params = diverse8_params(&[("language", "rotate")]);
        let template = diverse8_fixed_template_crosslingual();
        let evidence = diverse8_run_range(
            &ext,
            &params,
            base + 1200,
            200,
            Some("pair_id"),
            None,
            None,
            &|_p, _s| Some(template.clone()),
        );
        let baseline = diverse8_run_range(
            &ext,
            &params,
            base + 1400,
            200,
            Some("pair_id"),
            None,
            None,
            &|_p, s| Some(diverse8_random_template_crosslingual(s)),
        );
        diverse8_finish(Diverse8Item {
            label: "D8-crosslingual",
            branch: "crosslingual",
            component: "crosslingual-invariance",
            confound: "memorized-template-answer",
            attacker_id: "diverse8_fixed_template_crosslingual",
            attacker_marker: "fn diverse8_fixed_template_crosslingual",
            baseline_marker: "fn diverse8_random_template_crosslingual",
            generator_id: "engine-extensions crosslingual-invariance generate",
            generator_params: "language=rotate",
            scorer_id: "engine-extensions crosslingual-invariance score verdict==1.0",
            seed_start: base + 1200,
            evidence,
            baseline,
            pin_index: 3,
        });

        // D8-relational
        let ext = engine_extensions::relational::RelationalRules;
        let params = diverse8_params(&[("level", "8"), ("mode", "board")]);
        let evidence = diverse8_run_range(
            &ext,
            &params,
            base + 1600,
            200,
            None,
            Some(("11", "8")),
            None,
            &|p, _s| diverse8_anchor_only_relational(p),
        );
        let baseline = diverse8_run_range(
            &ext,
            &params,
            base + 1800,
            200,
            None,
            Some(("11", "8")),
            None,
            &|p, s| diverse8_random_board_relational(p, s),
        );
        diverse8_finish(Diverse8Item {
            label: "D8-relational",
            branch: "relational",
            component: "relational-locator-colour-law",
            confound: "anchor-only-partial-read",
            attacker_id: "diverse8_anchor_only_relational",
            attacker_marker: "fn diverse8_anchor_only_relational",
            baseline_marker: "fn diverse8_random_board_relational",
            generator_id: "engine-extensions relational-rules generate",
            generator_params: "level=8,mode=board",
            scorer_id: "engine-extensions relational-rules score verdict==1.0",
            seed_start: base + 1600,
            evidence,
            baseline,
            pin_index: 4,
        });

        // D8-nested
        let ext = engine_extensions::nested::NestedAttack;
        let params = diverse8_params(&[
            ("depth", "3"),
            ("level", "8"),
            ("criterion", "nested-depth"),
            ("seed_mode", "dynamic"),
            ("order", "outer-first"),
        ]);
        let evidence = diverse8_run_range(
            &ext,
            &params,
            base + 2000,
            200,
            None,
            None,
            None,
            &|p, _s| diverse8_template_fill_nested(p),
        );
        let baseline = diverse8_run_range(
            &ext,
            &params,
            base + 2200,
            200,
            None,
            None,
            None,
            &|p, s| diverse8_random_layers_nested(p, s),
        );
        diverse8_finish(Diverse8Item {
            label: "D8-nested",
            branch: "nested",
            component: "nested-layer-transform-chain",
            confound: "template-fill-ignores-rules",
            attacker_id: "diverse8_template_fill_nested",
            attacker_marker: "fn diverse8_template_fill_nested",
            baseline_marker: "fn diverse8_random_layers_nested",
            generator_id: "engine-extensions nested-attack generate",
            generator_params: "depth=3,level=8,criterion=nested-depth,seed_mode=dynamic,order=outer-first",
            scorer_id: "engine-extensions nested-attack score verdict==1.0",
            seed_start: base + 2000,
            evidence,
            baseline,
            pin_index: 5,
        });

        // D8-mosaic
        let ext = engine_extensions::mosaic::Mosaic;
        let params = diverse8_params(&[("level", "8"), ("mechanism", "auto")]);
        let template = diverse8_fixed_template_mosaic();
        let template_dims = (
            template.lines().count(),
            template
                .lines()
                .next()
                .map(|l| l.split_whitespace().count())
                .unwrap_or(0),
        );
        let evidence = diverse8_run_range(
            &ext,
            &params,
            base + 2400,
            200,
            None,
            None,
            Some(template_dims),
            &|_p, _s| Some(template.clone()),
        );
        let baseline = diverse8_run_range(
            &ext,
            &params,
            base + 2600,
            200,
            None,
            None,
            None,
            &|_p, s| Some(diverse8_random_template_mosaic(s)),
        );
        diverse8_finish(Diverse8Item {
            label: "D8-mosaic",
            branch: "mosaic",
            component: "mosaic-recipe-reconstruction",
            confound: "memorized-template-grid",
            attacker_id: "diverse8_fixed_template_mosaic",
            attacker_marker: "fn diverse8_fixed_template_mosaic",
            baseline_marker: "fn diverse8_random_template_mosaic",
            generator_id: "engine-extensions mosaic generate",
            generator_params: "level=8,mechanism=auto",
            scorer_id: "engine-extensions mosaic score verdict==1.0",
            seed_start: base + 2400,
            evidence,
            baseline,
            pin_index: 6,
        });
    }

    // ---- diverse9 (lock 2026-12-29) ----
    // Bad headline same paragraph: pass 0/11, fail 11/11,
    // headline refused; shipped Unmeasured 11/11; leg NOT
    // closed. Raw-generator confound measurement, admission
    // bypassed, not issued-task validity; test-registry
    // self-attested (fabrication mints the same PASS).
    // D9-mixed-modal-template residual, inseparable:
    // headline-excluded + default-issuance-refused since
    // 2026-12-28: set-valued memorizer/template-decode
    // baseline solves ~all raw tasks (distortion 242/250
    // recorded); fixed/modal-template result does not
    // evidence branch validity closure.
    const DIVERSE9_PRE_REGISTRATION_HASH: &str =
        "4b5b81154c63cf3646d0536a863d9fa87e1a994376606b53d8d5a43193485990";
    const DIVERSE9_RUNNER: &str = "blue-runner-diverse9";
    const DIVERSE9_MECHANISMS: [&str; 8] = [
        "tiling-motif",
        "symmetry-orbit",
        "path-thread",
        "region-partition",
        "word-weave",
        "glyph-stamp",
        "arithmetic-lattice",
        "nested-frame",
    ];

    #[derive(Clone, Copy)]
    struct Diverse9Pin {
        successes: Option<u64>,
        baseline_successes: Option<u64>,
        chance_bp: Option<u32>,
        bar_bp: Option<u32>,
        ideal: Option<u64>,
        baseline_ideal: Option<u64>,
        distinct_pairs: Option<usize>,
        baseline_distinct_pairs: Option<usize>,
        distinct_ideals: Option<usize>,
        generation_errors: Option<u64>,
        baseline_generation_errors: Option<u64>,
        provider_generation_errors: Option<u64>,
        parse_failures: Option<u64>,
        baseline_parse_failures: Option<u64>,
        score_errors: Option<u64>,
        baseline_score_errors: Option<u64>,
        unique_true: Option<u64>,
        metadata_deviations: Option<u64>,
        outcomes_hash: Option<&'static str>,
        baseline_outcomes_hash: Option<&'static str>,
        leg_pass: Option<bool>,
        item_pass: Option<bool>,
        mean_content_milli: Option<u64>,
        baseline_mean_content_milli: Option<u64>,
        mechanism_counts: [Option<u64>; 8],
        modal_baseline_count: Option<u64>,
        modal_tie_count: Option<u64>,
        distribution_would_fail: Option<u64>,
        modal_evidence_frequency: Option<u64>,
        distribution_mean_successes_milli: Option<u64>,
        distribution_max_successes: Option<u64>,
        distribution_generation_failures: Option<u64>,
    }
    const DIVERSE9_PIN_NONE: Diverse9Pin = Diverse9Pin {
        successes: None,
        baseline_successes: None,
        chance_bp: None,
        bar_bp: None,
        ideal: None,
        baseline_ideal: None,
        distinct_pairs: None,
        baseline_distinct_pairs: None,
        distinct_ideals: None,
        generation_errors: None,
        baseline_generation_errors: None,
        provider_generation_errors: None,
        parse_failures: None,
        baseline_parse_failures: None,
        score_errors: None,
        baseline_score_errors: None,
        unique_true: None,
        metadata_deviations: None,
        outcomes_hash: None,
        baseline_outcomes_hash: None,
        leg_pass: None,
        item_pass: None,
        mean_content_milli: None,
        baseline_mean_content_milli: None,
        mechanism_counts: [None; 8],
        modal_baseline_count: None,
        modal_tie_count: None,
        distribution_would_fail: None,
        modal_evidence_frequency: None,
        distribution_mean_successes_milli: None,
        distribution_max_successes: None,
        distribution_generation_failures: None,
    };
    const PINNED_D9: [Diverse9Pin; 2] = [
        Diverse9Pin {
            successes: Some(0),
            baseline_successes: Some(0),
            chance_bp: Some(0),
            bar_bp: Some(800),
            ideal: Some(200),
            baseline_ideal: Some(200),
            distinct_pairs: Some(200),
            baseline_distinct_pairs: Some(200),
            distinct_ideals: Some(200),
            generation_errors: Some(0),
            baseline_generation_errors: Some(0),
            provider_generation_errors: Some(0),
            parse_failures: Some(0),
            baseline_parse_failures: Some(0),
            score_errors: Some(0),
            baseline_score_errors: Some(0),
            unique_true: Some(200),
            metadata_deviations: Some(0),
            outcomes_hash: Some("44e077b6bd9588d69d65a19bd64860314c63b3a1034f4b6a4e28b4e0013c5325"),
            baseline_outcomes_hash: Some("cb68050151dc8d8a5177b6b6b0c34eb3d8a85bb1f646c2dc03fe4ef5235188ef"),
            leg_pass: Some(true),
            item_pass: Some(true),
            mean_content_milli: Some(781),
            baseline_mean_content_milli: Some(2),
            mechanism_counts: [Some(31), Some(21), Some(30), Some(35), Some(18), Some(22), Some(21), Some(22)],
            modal_baseline_count: None,
            modal_tie_count: None,
            distribution_would_fail: None,
            modal_evidence_frequency: None,
            distribution_mean_successes_milli: None,
            distribution_max_successes: None,
            distribution_generation_failures: None,
        },
        Diverse9Pin {
            successes: Some(0),
            baseline_successes: Some(0),
            chance_bp: Some(0),
            bar_bp: Some(800),
            ideal: Some(200),
            baseline_ideal: Some(200),
            distinct_pairs: Some(200),
            baseline_distinct_pairs: Some(200),
            distinct_ideals: Some(197),
            generation_errors: Some(0),
            baseline_generation_errors: Some(0),
            provider_generation_errors: Some(0),
            parse_failures: Some(0),
            baseline_parse_failures: Some(0),
            score_errors: Some(0),
            baseline_score_errors: Some(0),
            unique_true: Some(200),
            metadata_deviations: Some(0),
            outcomes_hash: Some("a3245882ab4d4e902b03e7de48138a3928064be297f4983311df690d867fc6a7"),
            baseline_outcomes_hash: Some("464862245651bc455aea9cd5d626ce724a1410e0c7b3c46732f233d4e72c110e"),
            leg_pass: Some(true),
            item_pass: Some(true),
            mean_content_milli: None,
            baseline_mean_content_milli: None,
            mechanism_counts: [None; 8],
            modal_baseline_count: Some(1),
            modal_tie_count: Some(200),
            distribution_would_fail: Some(0),
            modal_evidence_frequency: Some(0),
            distribution_mean_successes_milli: Some(105),
            distribution_max_successes: Some(1),
            distribution_generation_failures: Some(0),
        },
    ];

    fn diverse9_params(pairs: &[(&str, &str)]) -> engine_extensions::extension::ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    fn diverse9_harness_verify_preregistration() -> &'static str {
        // Fires before any locked generation: env, file hash,
        // pinned constant, manifest hash == snapshot id.
        assert_ne!(
            DIVERSE9_PRE_REGISTRATION_HASH,
            "0000000000000000000000000000000000000000000000000000000000000000",
            "diverse9 pre-registration hash must be pinned"
        );
        let path = std::env::var("DIVERSE9_PRE_REGISTRATION_PATH")
            .expect("DIVERSE9_PRE_REGISTRATION_PATH must be set by wrapper");
        let bytes = std::fs::read(&path).expect("read pre-registration file");
        assert_eq!(
            engine_core::sha256_hex(&bytes),
            DIVERSE9_PRE_REGISTRATION_HASH,
            "pre-registration hash mismatch before locked generation"
        );
        let manifest_path = std::env::var("DIVERSE9_SNAPSHOT_MANIFEST")
            .expect("DIVERSE9_SNAPSHOT_MANIFEST must be set by wrapper");
        let snapshot_id = std::env::var("DIVERSE9_SNAPSHOT_ID")
            .expect("DIVERSE9_SNAPSHOT_ID must be set by wrapper");
        let manifest = std::fs::read(&manifest_path).expect("read snapshot manifest");
        assert_eq!(
            engine_core::sha256_hex(&manifest),
            snapshot_id,
            "snapshot manifest hash mismatch before locked generation"
        );
        leak_str(snapshot_id)
    }

    fn diverse9_harness_source_segment(text: &str, marker: &str) -> String {
        let start = text
            .find(marker)
            .unwrap_or_else(|| panic!("diverse9 wiring marker {marker}"));
        let rest = &text[start + marker.len()..];
        let end = [
            "\n    fn diverse9_",
            "\n    struct Diverse9",
            "\n    #[test]",
            "\n    const PINNED_D9",
            "\n    const DIVERSE9_PIN_NONE",
        ]
        .iter()
        .filter_map(|m| rest.find(m))
        .min()
        .unwrap_or(rest.len());
        text[start..start + marker.len() + end].to_string()
    }

    fn diverse9_harness_wiring_fingerprint(label: &str, markers: &[&str]) -> &'static str {
        // Extracted at runtime from the snapshot copy of this
        // file; length-prefixed label + each source segment.
        let path = match std::env::var("DIVERSE9_SNAPSHOT_ROOT") {
            Ok(root) => std::path::Path::new(&root)
                .join("rust/crates/engine-audit/src/branch_validity.rs"),
            Err(_) => std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("src/branch_validity.rs"),
        };
        let text = std::fs::read_to_string(&path).expect("read snapshot branch_validity.rs");
        let mut buf: Vec<u8> = Vec::new();
        push_str(&mut buf, label);
        for marker in markers {
            push_str(&mut buf, marker);
            push_str(&mut buf, &diverse9_harness_source_segment(&text, marker));
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse9_attacker_mosaic_weave_shift(prompt: &str) -> Option<String> {
        // Prompt only. Mechanism + colour laws exact; weave
        // phrase shifted by +1 (k-th overlay cell shows
        // phrase_letter[(k+1) mod len], spaces skipped).
        // Parse failure returns None; no fallback answer.
        let ints = |s: &str| -> Vec<usize> {
            let mut out = Vec::new();
            let mut cur: Option<usize> = None;
            for ch in s.chars() {
                if let Some(d) = ch.to_digit(10) {
                    cur = Some(cur.unwrap_or(0) * 10 + d as usize);
                } else if let Some(v) = cur.take() {
                    out.push(v);
                }
            }
            if let Some(v) = cur {
                out.push(v);
            }
            out
        };
        let int_after = |marker: &str| -> Option<usize> {
            let rest = prompt.split(marker).nth(1)?;
            ints(&rest.chars().take(24).collect::<String>())
                .first()
                .copied()
        };
        let quoted_after = |marker: &str| -> Option<String> {
            let rest = prompt.split(marker).nth(1)?;
            let mut chars = rest.chars();
            if chars.next()? != '"' {
                return None;
            }
            let mut out = String::new();
            loop {
                match chars.next()? {
                    '"' => return Some(out),
                    '\\' => match chars.next()? {
                        'n' => out.push('\n'),
                        't' => out.push('\t'),
                        'r' => out.push('\r'),
                        other => out.push(other),
                    },
                    ch => out.push(ch),
                }
            }
        };
        let glyph_list = |marker: &str| -> Option<Vec<char>> {
            let mut rest = prompt.split(marker).nth(1)?;
            let mut out = Vec::new();
            loop {
                let want = format!("class {} = ", out.len());
                rest = rest.strip_prefix(&want)?;
                let g = rest.chars().next()?;
                out.push(g);
                rest = &rest[g.len_utf8()..];
                if let Some(next) = rest.strip_prefix(", ") {
                    rest = next;
                } else {
                    return Some(out);
                }
            }
        };
        let int_after_in = |text: &str, marker: &str| -> Option<usize> {
            let rest = text.split(marker).nth(1)?;
            ints(&rest.chars().take(24).collect::<String>())
                .first()
                .copied()
        };
        let quoted_in = |text: &str, marker: &str| -> Option<String> {
            let rest = text.split(marker).nth(1)?;
            let mut chars = rest.chars();
            if chars.next()? != '"' {
                return None;
            }
            let mut out = String::new();
            loop {
                match chars.next()? {
                    '"' => return Some(out),
                    '\\' => match chars.next()? {
                        'n' => out.push('\n'),
                        't' => out.push('\t'),
                        'r' => out.push('\r'),
                        other => out.push(other),
                    },
                    ch => out.push(ch),
                }
            }
        };
        let char_after = |text: &str, marker: &str| -> Option<char> {
            text.split(marker).nth(1)?.chars().next()
        };
        let n = int_after("Grid ")?;
        if n == 0 || n > 64 {
            return None;
        }
        let mechanism = prompt
            .split("(mechanism ")
            .nth(1)?
            .split(')')
            .next()?
            .to_string();
        let overlay = int_after("cells whose class is ")?;
        let phrase = quoted_after("they spell the phrase ")?;
        let letters: Vec<char> = phrase.chars().filter(|c| !c.is_whitespace()).collect();
        if letters.is_empty() {
            return None;
        }
        let colour_seg = prompt.split("palette[(").nth(1)?;
        let colour_ints = ints(
            &colour_seg
                .split("], palette")
                .next()?
                .chars()
                .collect::<String>(),
        );
        if colour_ints.len() < 3 {
            return None;
        }
        let (colour_a, colour_b) = (colour_ints[0], colour_ints[1]);
        let palette_text = colour_seg.split("palette = [").nth(1)?.split(']').next()?;
        let palette: Vec<char> = palette_text
            .split(", ")
            .filter_map(|s| s.chars().next())
            .collect();
        if palette.is_empty() {
            return None;
        }
        // Base layer (glyph, class) per cell.
        let mut base: Vec<Vec<(char, usize)>> = vec![vec![('.', 0); n]; n];
        match mechanism.as_str() {
            "tiling-motif" => {
                let motif_text = prompt.split("cols): [").nth(1)?.split("]. Cell").next()?;
                let motif: Vec<Vec<usize>> = motif_text
                    .split(" / ")
                    .map(|row| ints(row))
                    .collect();
                let ph = motif.len();
                let pw = motif.first()?.len();
                if ph == 0 || pw == 0 || motif.iter().any(|r| r.len() != pw) {
                    return None;
                }
                let off_r = int_after("motif row (r+")?;
                let off_c = int_after("motif column (c+")?;
                let flip = prompt.contains("mirrored horizontally");
                let glyphs = glyph_list("Base glyphs: ")?;
                for r in 0..n {
                    for c in 0..n {
                        let mut mc = (c + off_c) % pw;
                        if flip && ((r + off_r) / ph + (c + off_c) / pw) % 2 == 1 {
                            mc = pw - 1 - mc;
                        }
                        let class = motif[(r + off_r) % ph][mc];
                        base[r][c] = (*glyphs.get(class)?, class);
                    }
                }
            }
            "symmetry-orbit" => {
                let seg = prompt.split("Class = (").nth(1)?.split(". Base").next()?;
                let v = ints(seg);
                if v.len() < 4 {
                    return None;
                }
                let glyphs = glyph_list("Base glyphs: ")?;
                let k = glyphs.len();
                if k == 0 || v[3] != k {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let images = [
                            (r, c),
                            (r, n - 1 - c),
                            (n - 1 - r, c),
                            (n - 1 - r, n - 1 - c),
                            (c, r),
                            (c, n - 1 - r),
                            (n - 1 - c, r),
                            (n - 1 - c, n - 1 - r),
                        ];
                        let (cr, cc) = *images.iter().min()?;
                        let class = (v[0] * cr + v[1] * cc + v[2]) % k;
                        base[r][c] = (glyphs[class], class);
                    }
                }
            }
            "path-thread" => {
                let seg = prompt
                    .split("background: class = (")
                    .nth(1)?
                    .split("; base")
                    .next()?;
                let v = ints(seg);
                if v.len() < 3 {
                    return None;
                }
                let bg_glyphs = glyph_list("base glyphs: ")?;
                let bg = bg_glyphs.len();
                if bg == 0 || v[2] != bg {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let class = (v[0] * r + v[1] * c) % bg;
                        base[r][c] = (bg_glyphs[class], class);
                    }
                }
                for chunk in prompt.split("\n").filter(|l| l.contains("Thread ")) {
                    let head = chunk.split("): starts at row ").next()?;
                    let class = ints(head).last().copied()?;
                    let sr = int_after_in(chunk, "starts at row ")?;
                    let sc = int_after_in(chunk, ", column ")?;
                    let steps = chunk
                        .split("; steps ")
                        .nth(1)?
                        .split(" (E=")
                        .next()?
                        .to_string();
                    let word = quoted_in(chunk, "spell the word ")?;
                    let wletters: Vec<char> = word.chars().collect();
                    if wletters.is_empty() {
                        return None;
                    }
                    let (mut r, mut c) = (sr as i64, sc as i64);
                    let place = |base: &mut Vec<Vec<(char, usize)>>,
                                 r: i64,
                                 c: i64,
                                 glyph: char| {
                        if r >= 0 && c >= 0 && (r as usize) < n && (c as usize) < n {
                            base[r as usize][c as usize] = (glyph, class);
                        }
                    };
                    place(&mut base, r, c, wletters[0]);
                    for (i, step) in steps.chars().enumerate() {
                        match step {
                            'E' => c += 1,
                            'W' => c -= 1,
                            'S' => r += 1,
                            'N' => r -= 1,
                            _ => return None,
                        }
                        place(&mut base, r, c, wletters[(i + 1) % wletters.len()]);
                    }
                }
            }
            "region-partition" => {
                let seg = prompt
                    .split("region-partition: ")
                    .nth(1)?
                    .split(". Each cell")
                    .next()?;
                let mut regions: Vec<(usize, usize, char)> = Vec::new();
                for part in seg.split("; ") {
                    let v = ints(part);
                    if v.len() < 3 {
                        return None;
                    }
                    let glyph = part.chars().last()?;
                    regions.push((v[1], v[2], glyph));
                }
                if regions.is_empty() {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let mut best = 0usize;
                        let mut best_dist = usize::MAX;
                        for (i, (sr, sc, _)) in regions.iter().enumerate() {
                            let d = r.abs_diff(*sr) + c.abs_diff(*sc);
                            if d < best_dist {
                                best_dist = d;
                                best = i;
                            }
                        }
                        base[r][c] = (regions[best].2, best);
                    }
                }
            }
            "word-weave" => {
                let seg = prompt.split("row r spells word ").nth(1)?;
                let words_text = seg.split(" cyclically").next()?;
                let mut words: Vec<String> = Vec::new();
                for part in words_text.split(", then ") {
                    let w = part.trim().trim_matches('"').to_string();
                    if w.is_empty() {
                        return None;
                    }
                    words.push(w);
                }
                let shift_seg = seg.split("starting at letter index (").nth(1)?;
                let sv = ints(shift_seg.split(") mod").next()?);
                if sv.len() < 2 {
                    return None;
                }
                let sep_seg = seg.split("separator columns where (c + ").nth(1)?;
                let sep_v = ints(sep_seg.split(" = 0").next()?);
                if sep_v.len() < 2 || sep_v[1] == 0 {
                    return None;
                }
                let sep_text = seg
                    .split("separator glyphs [")
                    .nth(1)?
                    .split(']')
                    .next()?;
                let sep_glyphs: Vec<char> = sep_text
                    .split_whitespace()
                    .filter_map(|s| s.chars().next())
                    .collect();
                if sep_glyphs.is_empty() {
                    return None;
                }
                let classes = int_after("shown glyph + r) mod ")?;
                if classes == 0 {
                    return None;
                }
                for r in 0..n {
                    let wletters: Vec<char> =
                        words[r % words.len()].chars().collect();
                    if wletters.is_empty() {
                        return None;
                    }
                    for c in 0..n {
                        let glyph = if (c + sep_v[0]) % sep_v[1] == 0 {
                            sep_glyphs[(r + c) % sep_glyphs.len()]
                        } else {
                            wletters[(c + sv[0] * r + sv[1]) % wletters.len()]
                        };
                        let class = (glyph as usize + r) % classes;
                        base[r][c] = (glyph, class);
                    }
                }
            }
            "glyph-stamp" => {
                let bitmap_text = prompt
                    .split("shape bitmap [")
                    .nth(1)?
                    .split("] (#")
                    .next()?;
                let bitmap: Vec<Vec<char>> = bitmap_text
                    .split(" / ")
                    .map(|row| row.chars().collect())
                    .collect();
                let side = bitmap.len();
                if side == 0 || bitmap.iter().any(|r| r.len() != side) {
                    return None;
                }
                let spacing = int_after("lattice of spacing ")?;
                if spacing == 0 {
                    return None;
                }
                let off_r = int_after("iff ((r+")?;
                let off_c = int_after(", (c+")?;
                let on2 = char_after(prompt, "class 2 = ")?;
                let on3 = char_after(prompt, "class 3 = ")?;
                let off0 = char_after(prompt, "class 0 = ")?;
                let off1 = char_after(prompt, "class 1 = ")?;
                for r in 0..n {
                    for c in 0..n {
                        let lr = (r + off_r) % spacing;
                        let lc = (c + off_c) % spacing;
                        let stamped = lr < side && lc < side && bitmap[lr][lc] == '#';
                        base[r][c] = if stamped {
                            let parity =
                                ((r + off_r) / spacing + (c + off_c) / spacing) % 2;
                            ([on2, on3][parity], 2 + parity)
                        } else {
                            let parity = (r + c) % 2;
                            ([off0, off1][parity], parity)
                        };
                    }
                }
            }
            "arithmetic-lattice" => {
                let seg = prompt.split("class = (").nth(1)?.split(". Base").next()?;
                let v = ints(seg);
                // coeff[0..6] then exponents 2,2 then modulus:
                // text a*r^2 + b*c^2 + c*r*c + d*r + e*c + f
                // mod m gives ints [a,2,b,2,c,d,e,f,m].
                if v.len() < 9 {
                    return None;
                }
                let glyphs = glyph_list("Base glyphs: ")?;
                let m = v[8];
                if m == 0 || glyphs.len() != m {
                    return None;
                }
                let coeff = [v[0], v[2], v[4], v[5], v[6], v[7]];
                for r in 0..n {
                    for c in 0..n {
                        let class = (coeff[0] * r * r
                            + coeff[1] * c * c
                            + coeff[2] * r * c
                            + coeff[3] * r
                            + coeff[4] * c
                            + coeff[5])
                            % m;
                        base[r][c] = (glyphs[class], class);
                    }
                }
            }
            "nested-frame" => {
                let seg = prompt.split("Class = layer mod ").nth(1)?;
                let k = ints(&seg.chars().take(12).collect::<String>())
                    .first()
                    .copied()?;
                if k == 0 {
                    return None;
                }
                let twist = if seg.contains("whenever (r+c) mod ") {
                    ints(
                        seg.split("whenever (r+c) mod ")
                            .nth(1)?
                            .split(" = 0")
                            .next()?,
                    )
                    .first()
                    .copied()?
                } else {
                    0
                };
                let glyphs = glyph_list("Base glyphs: ")?;
                if glyphs.len() != k {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let layer = r.min(c).min(n - 1 - r).min(n - 1 - c);
                        let mut class = layer % k;
                        if twist > 0 && (r + c) % twist == 0 {
                            class = (class + 1) % k;
                        }
                        base[r][c] = (glyphs[class], class);
                    }
                }
            }
            _ => return None,
        }
        let mut weave_index = 0usize;
        let mut rows: Vec<String> = Vec::new();
        for r in 0..n {
            let mut tokens: Vec<String> = Vec::new();
            for c in 0..n {
                let (glyph, class) = base[r][c];
                let shown = if class == overlay {
                    let letter = letters[(weave_index + 1) % letters.len()];
                    weave_index += 1;
                    letter
                } else {
                    glyph
                };
                let colour =
                    palette[(colour_a * r + colour_b * c + class) % palette.len()];
                tokens.push(format!("{colour}{shown}"));
            }
            rows.push(tokens.join(" "));
        }
        Some(rows.join("\n"))
    }

    fn diverse9_modal_select(ideals: &[String]) -> Option<(String, u64, u64)> {
        // Highest frequency; tie-break lexicographically
        // smallest ideal. Returns (modal, count, tie count
        // at modal frequency).
        use std::collections::HashMap;
        let mut counts: HashMap<&str, u64> = HashMap::new();
        for ideal in ideals {
            *counts.entry(ideal.as_str()).or_insert(0) += 1;
        }
        let max_count = counts.values().copied().max()?;
        let tie_count = counts.values().filter(|c| **c == max_count).count() as u64;
        let modal = counts
            .iter()
            .filter(|(_, c)| **c == max_count)
            .map(|(s, _)| *s)
            .min()?
            .to_string();
        Some((modal, max_count, tie_count))
    }

    fn diverse9_provider_templates(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seed_start: u64,
        count: u64,
        offset: u64,
        injected_err: bool,
    ) -> (Vec<Option<String>>, u64) {
        // Harness-side provider: ideal at seed+offset,
        // pre-generated aligned Vec; failures counted.
        let mut answers: Vec<Option<String>> = Vec::new();
        let mut failures = 0u64;
        for seed in seed_start..seed_start + count {
            if injected_err {
                failures += 1;
                answers.push(None);
                continue;
            }
            match ext.generate(seed + offset, params) {
                Ok(task) => answers.push(Some(task.ideal)),
                Err(_) => {
                    failures += 1;
                    answers.push(None);
                }
            }
        }
        (answers, failures)
    }

    fn diverse9_provider_mosaic_baseline_templates(
        params: &engine_extensions::extension::ExtensionParams,
        baseline_start: u64,
        count: u64,
    ) -> (Vec<Option<String>>, u64) {
        diverse9_provider_templates(
            &engine_extensions::mosaic::Mosaic,
            params,
            baseline_start,
            count,
            500_000,
            false,
        )
    }

    fn diverse9_provider_mixed_baseline_templates(
        params: &engine_extensions::extension::ExtensionParams,
        baseline_start: u64,
        count: u64,
    ) -> (Vec<Option<String>>, u64) {
        diverse9_provider_templates(
            &engine_extensions::mixed::MixedLanguage,
            params,
            baseline_start,
            count,
            500_000,
            false,
        )
    }

    fn diverse9_provider_mixed_distribution_templates(
        params: &engine_extensions::extension::ExtensionParams,
        template_start: u64,
        count: u64,
    ) -> (Vec<Option<String>>, u64) {
        diverse9_provider_templates(
            &engine_extensions::mixed::MixedLanguage,
            params,
            template_start,
            count,
            0,
            false,
        )
    }

    struct Diverse9Record {
        seed: u64,
        success: bool,
        ideal_ok: bool,
        generation_error: bool,
        content_milli: u64,
    }

    struct Diverse9Run {
        records: Vec<Diverse9Record>,
        generation_errors: u64,
        parse_failures: u64,
        score_errors: u64,
        distinct_pairs: usize,
        distinct_ideals: usize,
        distinct_entry: Option<usize>,
        unique_true: u64,
        metadata_deviations: u64,
        mechanism_counts: Vec<(String, u64)>,
        size_counts: Vec<(String, u64)>,
        template_dim_anomalies: u64,
        ideals: Vec<String>,
        pool_sizes: Vec<String>,
    }

    #[allow(clippy::too_many_arguments)]
    fn diverse9_harness_run_range(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seed_start: u64,
        count: u64,
        metadata_mode: &str,
        attacker: Option<&dyn Fn(&str) -> Option<String>>,
        answers_slice: Option<&[Option<String>]>,
        injected_generation_err: bool,
    ) -> Diverse9Run {
        use std::collections::{HashMap, HashSet};
        let mut run = Diverse9Run {
            records: Vec::new(),
            generation_errors: 0,
            parse_failures: 0,
            score_errors: 0,
            distinct_pairs: 0,
            distinct_ideals: 0,
            distinct_entry: None,
            unique_true: 0,
            metadata_deviations: 0,
            mechanism_counts: Vec::new(),
            size_counts: Vec::new(),
            template_dim_anomalies: 0,
            ideals: Vec::new(),
            pool_sizes: Vec::new(),
        };
        let mut pairs: HashSet<(String, String)> = HashSet::new();
        let mut ideals_set: HashSet<String> = HashSet::new();
        let mut entries: HashSet<String> = HashSet::new();
        let mut mechanisms: HashMap<String, u64> = HashMap::new();
        let mut sizes: HashMap<String, u64> = HashMap::new();
        let mut pools: HashSet<String> = HashSet::new();
        for pos in 0..count {
            let seed = seed_start + pos;
            let task = if injected_generation_err {
                Err("injected generation failure (gate fixture)".to_string())
            } else {
                ext.generate(seed, params)
            };
            let task = match task {
                Ok(task) => task,
                Err(_) => {
                    run.generation_errors += 1;
                    run.records.push(Diverse9Record {
                        seed,
                        success: false,
                        ideal_ok: false,
                        generation_error: true,
                        content_milli: 0,
                    });
                    continue;
                }
            };
            pairs.insert((task.prompt.clone(), task.ideal.clone()));
            ideals_set.insert(task.ideal.clone());
            run.ideals.push(task.ideal.clone());
            if task.unique {
                run.unique_true += 1;
            }
            if metadata_mode == "mosaic" {
                if task.meta("size") != Some("11") {
                    run.metadata_deviations += 1;
                }
                match task.meta("mechanism") {
                    Some(m) if DIVERSE9_MECHANISMS.contains(&m) => {
                        *mechanisms.entry(m.to_string()).or_insert(0) += 1;
                    }
                    _ => run.metadata_deviations += 1,
                }
                if let Some(size) = task.meta("size") {
                    *sizes.entry(size.to_string()).or_insert(0) += 1;
                }
                let lines = task.ideal.lines().count();
                let tokens = task
                    .ideal
                    .lines()
                    .next()
                    .map(|l| l.split_whitespace().count())
                    .unwrap_or(0);
                if (lines, tokens) != (11, 11) {
                    run.template_dim_anomalies += 1;
                }
            } else if metadata_mode == "mixed" {
                match task.meta("entry_index") {
                    Some(v) => {
                        entries.insert(v.to_string());
                    }
                    None => run.metadata_deviations += 1,
                }
                match task.meta("pool_size") {
                    Some(v) => {
                        pools.insert(v.to_string());
                    }
                    None => run.metadata_deviations += 1,
                }
            }
            let ideal_ok = match ext.score(&task, &task.ideal) {
                Ok(score) => score.verdict == 1.0,
                Err(_) => {
                    run.score_errors += 1;
                    false
                }
            };
            let answer_text = if let Some(slice) = answers_slice {
                match slice.get(pos as usize) {
                    Some(Some(text)) => text.clone(),
                    _ => {
                        run.parse_failures += 1;
                        String::new()
                    }
                }
            } else if let Some(attack) = attacker {
                match attack(&task.prompt) {
                    Some(text) => text,
                    None => {
                        run.parse_failures += 1;
                        String::new()
                    }
                }
            } else {
                run.parse_failures += 1;
                String::new()
            };
            let (success, content_milli) = match ext.score(&task, &answer_text) {
                Ok(score) => (
                    score.verdict == 1.0,
                    (score.content_score * 1000.0).round() as u64,
                ),
                Err(_) => {
                    run.score_errors += 1;
                    (false, 0)
                }
            };
            run.records.push(Diverse9Record {
                seed,
                success,
                ideal_ok,
                generation_error: false,
                content_milli,
            });
        }
        run.distinct_pairs = pairs.len();
        run.distinct_ideals = ideals_set.len();
        if metadata_mode == "mixed" {
            run.distinct_entry = Some(entries.len());
            let mut pool_vec: Vec<String> = pools.into_iter().collect();
            pool_vec.sort();
            run.pool_sizes = pool_vec;
        }
        let mut mechanism_counts: Vec<(String, u64)> = mechanisms.into_iter().collect();
        mechanism_counts.sort();
        run.mechanism_counts = mechanism_counts;
        let mut size_counts: Vec<(String, u64)> = sizes.into_iter().collect();
        size_counts.sort();
        run.size_counts = size_counts;
        run
    }

    fn diverse9_harness_outcomes_hash(records: &[Diverse9Record]) -> &'static str {
        let mut buf: Vec<u8> = Vec::new();
        for record in records {
            push_u64(&mut buf, record.seed);
            push_u64(&mut buf, u64::from(record.success));
            push_u64(&mut buf, u64::from(record.ideal_ok));
            push_u64(&mut buf, u64::from(record.generation_error));
            push_u64(&mut buf, record.content_milli);
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse9_harness_content_stats(run: &Diverse9Run) -> (u64, u64, u64, u64, u64) {
        // (min, median, p95, max, mean) content milli.
        let mut values: Vec<u64> = run.records.iter().map(|r| r.content_milli).collect();
        if values.is_empty() {
            return (0, 0, 0, 0, 0);
        }
        values.sort_unstable();
        let n = values.len();
        let median = values[n / 2];
        let p95 = values[((n * 95) / 100).min(n - 1)];
        let mean = (values.iter().sum::<u64>() as f64 / n as f64).round() as u64;
        (values[0], median, p95, values[n - 1], mean)
    }

    struct Diverse9Item {
        label: &'static str,
        branch: &'static str,
        component: &'static str,
        confound: &'static str,
        attacker_id: &'static str,
        attacker_markers: &'static [&'static str],
        baseline_markers: &'static [&'static str],
        generator_id: &'static str,
        generator_params: &'static str,
        scorer_id: &'static str,
        seed_start: u64,
        baseline_seed_start: u64,
        evidence: Diverse9Run,
        baseline: Diverse9Run,
        provider_generation_errors: u64,
        extra_pass: bool,
        extra_report: String,
        pin_index: Option<usize>,
        pin_extra: Diverse9Pin,
    }

    fn diverse9_harness_finish(item: Diverse9Item) -> (bool, bool) {
        let snapshot_id = diverse9_harness_verify_preregistration();
        let base_successes = item.baseline.records.iter().filter(|r| r.success).count() as u64;
        let base_ideal = item.baseline.records.iter().filter(|r| r.ideal_ok).count() as u64;
        let baseline_fingerprint = diverse9_harness_wiring_fingerprint(
            "diverse9-baseline-provider",
            item.baseline_markers,
        );
        let attacker_fingerprint = diverse9_harness_wiring_fingerprint(
            "diverse9-attacker",
            item.attacker_markers,
        );
        assert_ne!(
            baseline_fingerprint, attacker_fingerprint,
            "baseline fingerprint distinct from attacker"
        );
        let mut baseline_source = ChanceSource::MeasuredRandomBaseline {
            n: item.baseline.records.len() as u64,
            successes: base_successes,
            seed_start: item.baseline_seed_start,
            seed_end_exclusive: item.baseline_seed_start + 200,
            provenance: Some(diverse3_provenance(
                DIVERSE9_RUNNER,
                DIVERSE9_PRE_REGISTRATION_HASH,
                baseline_fingerprint,
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                diverse9_harness_outcomes_hash(&item.baseline.records),
                snapshot_id,
            )),
        };
        let base_digest =
            recompute_baseline_run_digest(item.branch, item.confound, &baseline_source)
                .expect("baseline provenance present");
        if let ChanceSource::MeasuredRandomBaseline { provenance, .. } = &mut baseline_source {
            if let Some(prov) = provenance {
                prov.run_digest = leak_str(base_digest);
            }
        }
        let chance_bp = recompute_chance_basis_points(&baseline_source).unwrap_or(0);
        let bar_bp = CEILING_BAR_BP.max(chance_bp + CHANCE_MARGIN_BP);
        let successes = item.evidence.records.iter().filter(|r| r.success).count() as u64;
        let ideal = item.evidence.records.iter().filter(|r| r.ideal_ok).count() as u64;
        let n = item.evidence.records.len() as u64;
        let upper95 = clopper_pearson_upper_pct(successes, n.max(1));
        let mut ev = AblationEvidence {
            confound: item.confound,
            attacker_id: item.attacker_id,
            seed_start: item.seed_start,
            seed_end_exclusive: item.seed_start + 200,
            n,
            attacker_successes: successes,
            chance_basis_points: chance_bp,
            chance_source: Some(baseline_source),
            provenance: Some(diverse3_provenance(
                DIVERSE9_RUNNER,
                DIVERSE9_PRE_REGISTRATION_HASH,
                attacker_fingerprint,
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                diverse9_harness_outcomes_hash(&item.evidence.records),
                snapshot_id,
            )),
        };
        let digest = recompute_run_digest(item.branch, &ev).expect("provenance present");
        if let Some(prov) = &mut ev.provenance {
            prov.run_digest = leak_str(digest);
        }
        let prov = ev.provenance.expect("provenance present");
        let base_prov = match baseline_source {
            ChanceSource::MeasuredRandomBaseline {
                provenance: Some(p),
                ..
            } => p,
            _ => unreachable!("baseline provenance set above"),
        };
        let record = BranchValidity {
            branch: item.branch,
            component: Some(item.component),
            declarant_id: Some("fixture-declarant-diverse9"),
            confounds: Box::leak(vec![item.confound].into_boxed_slice()),
            evidence: Box::leak(vec![ev].into_boxed_slice()),
            review: Some(SemanticReview {
                reviewer_id: "fixture-reviewer-diverse9",
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let record = rebind_fingerprint(record);
        let registry = [record];
        let leg = validity_leg_on(item.branch, &registry[0], &registry);
        let leg_pass = leg.is_ok();
        let baseline_point_ok =
            base_successes * 10_000 <= u64::from(MAX_CHANCE_BP) * 200;
        let item_pass = leg_pass
            && baseline_point_ok
            && n == 200
            && item.baseline.records.len() == 200
            && ideal == 200
            && base_ideal == 200
            && item.evidence.generation_errors == 0
            && item.baseline.generation_errors == 0
            && item.provider_generation_errors == 0
            && item.evidence.score_errors == 0
            && item.baseline.score_errors == 0
            && item.evidence.unique_true == 200
            && item.evidence.distinct_pairs >= 50
            && item.baseline.distinct_pairs >= 50
            && item.extra_pass;
        let (cmin, cmed, cp95, cmax, cmean) = diverse9_harness_content_stats(&item.evidence);
        let (bmin, bmed, bp95, bmax, bmean) = diverse9_harness_content_stats(&item.baseline);
        println!(
            "DIVERSE9 {} branch={} confound={:?} attacker={} seeds={}..{} \
             successes={}/200 baseline_successes={}/200 baseline_seeds={}..{} \
             chance_bp={} bar_bp={} upper95={:.4}% ideal={}/200 baseline_ideal={}/200 \
             n={} baseline_n={} generation_errors={} baseline_generation_errors={} \
             provider_generation_errors={} parse_failures={} baseline_parse_failures={} \
             score_errors={} baseline_score_errors={} distinct_pairs={}/200 \
             baseline_distinct_pairs={}/200 distinct_ideals={} baseline_distinct_ideals={} \
             distinct_entry={:?} baseline_distinct_entry={:?} pool_sizes={:?} \
             baseline_pool_sizes={:?} unique_true={}/200 baseline_unique_true={}/200 \
             metadata_deviations={} baseline_metadata_deviations={} \
             mechanism_counts={:?} baseline_mechanism_counts={:?} size_counts={:?} \
             template_dim_anomalies={} content_milli_min={} median={} p95={} max={} mean={} \
             baseline_content_milli_min={} median={} p95={} max={} mean={} \
             leg={} item={} outcomes_hash={} baseline_outcomes_hash={} \
             run_digest={} baseline_run_digest={} attacker_code_fingerprint={} \
             baseline_attacker_code_fingerprint={} code_fingerprint_snapshot_id={} \
             pre_registration_hash={} extra={}",
            item.label,
            item.branch,
            item.confound,
            item.attacker_id,
            item.seed_start,
            item.seed_start + 200,
            successes,
            base_successes,
            item.baseline_seed_start,
            item.baseline_seed_start + 200,
            chance_bp,
            bar_bp,
            upper95,
            ideal,
            base_ideal,
            n,
            item.baseline.records.len(),
            item.evidence.generation_errors,
            item.baseline.generation_errors,
            item.provider_generation_errors,
            item.evidence.parse_failures,
            item.baseline.parse_failures,
            item.evidence.score_errors,
            item.baseline.score_errors,
            item.evidence.distinct_pairs,
            item.baseline.distinct_pairs,
            item.evidence.distinct_ideals,
            item.baseline.distinct_ideals,
            item.evidence.distinct_entry,
            item.baseline.distinct_entry,
            item.evidence.pool_sizes,
            item.baseline.pool_sizes,
            item.evidence.unique_true,
            item.baseline.unique_true,
            item.evidence.metadata_deviations,
            item.baseline.metadata_deviations,
            item.evidence.mechanism_counts,
            item.baseline.mechanism_counts,
            item.evidence.size_counts,
            item.evidence.template_dim_anomalies,
            cmin,
            cmed,
            cp95,
            cmax,
            cmean,
            bmin,
            bmed,
            bp95,
            bmax,
            bmean,
            if leg_pass {
                "PASS(test-registry,self-attested,raw-generator,admission-bypassed)"
            } else {
                "REFUSE"
            },
            if item_pass { "PASS" } else { "FAIL" },
            prov.outcomes_hash,
            base_prov.outcomes_hash,
            prov.run_digest,
            base_prov.run_digest,
            prov.attacker_code_fingerprint,
            base_prov.attacker_code_fingerprint,
            snapshot_id,
            DIVERSE9_PRE_REGISTRATION_HASH,
            item.extra_report,
        );
        if let Err(r) = &leg {
            println!("DIVERSE9 {} leg refusal: {r:?}", item.label);
        }
        if let Some(pin_index) = item.pin_index {
            let pin = PINNED_D9[pin_index];
            macro_rules! check_pin {
                ($field:ident, $value:expr) => {
                    if let Some(expected) = pin.$field {
                        assert_eq!($value, expected, "{} pinned {}", item.label, stringify!($field));
                    }
                };
            }
            check_pin!(successes, successes);
            check_pin!(baseline_successes, base_successes);
            check_pin!(chance_bp, chance_bp);
            check_pin!(bar_bp, bar_bp);
            check_pin!(ideal, ideal);
            check_pin!(baseline_ideal, base_ideal);
            check_pin!(distinct_pairs, item.evidence.distinct_pairs);
            check_pin!(baseline_distinct_pairs, item.baseline.distinct_pairs);
            check_pin!(distinct_ideals, item.evidence.distinct_ideals);
            check_pin!(generation_errors, item.evidence.generation_errors);
            check_pin!(baseline_generation_errors, item.baseline.generation_errors);
            check_pin!(provider_generation_errors, item.provider_generation_errors);
            check_pin!(parse_failures, item.evidence.parse_failures);
            check_pin!(baseline_parse_failures, item.baseline.parse_failures);
            check_pin!(score_errors, item.evidence.score_errors);
            check_pin!(baseline_score_errors, item.baseline.score_errors);
            check_pin!(unique_true, item.evidence.unique_true);
            check_pin!(metadata_deviations, item.evidence.metadata_deviations);
            check_pin!(outcomes_hash, prov.outcomes_hash);
            check_pin!(baseline_outcomes_hash, base_prov.outcomes_hash);
            check_pin!(leg_pass, leg_pass);
            check_pin!(item_pass, item_pass);
            let extra = item.pin_extra;
            macro_rules! check_extra {
                ($field:ident) => {
                    if let Some(expected) = pin.$field {
                        assert_eq!(
                            extra.$field,
                            Some(expected),
                            "{} pinned {}",
                            item.label,
                            stringify!($field)
                        );
                    }
                };
            }
            check_extra!(mean_content_milli);
            check_extra!(baseline_mean_content_milli);
            check_extra!(modal_baseline_count);
            check_extra!(modal_tie_count);
            check_extra!(distribution_would_fail);
            check_extra!(modal_evidence_frequency);
            check_extra!(distribution_mean_successes_milli);
            check_extra!(distribution_max_successes);
            check_extra!(distribution_generation_failures);
            for (i, expected) in pin.mechanism_counts.iter().enumerate() {
                if let Some(expected) = expected {
                    assert_eq!(
                        extra.mechanism_counts[i],
                        Some(*expected),
                        "{} pinned mechanism_counts[{i}]",
                        item.label
                    );
                }
            }
        }
        (leg_pass, item_pass)
    }

    fn diverse9_harness_measure_mosaic() -> (bool, bool) {
        diverse9_harness_verify_preregistration();
        let ext = engine_extensions::mosaic::Mosaic;
        let params = diverse9_params(&[("level", "8"), ("mechanism", "auto")]);
        let (baseline_answers, provider_failures) =
            diverse9_provider_mosaic_baseline_templates(&params, 2_026_128_900, 200);
        let baseline = diverse9_harness_run_range(
            &ext,
            &params,
            2_026_128_900,
            200,
            "mosaic",
            None,
            Some(&baseline_answers),
            false,
        );
        let attacker: &dyn Fn(&str) -> Option<String> =
            &diverse9_attacker_mosaic_weave_shift;
        let evidence = diverse9_harness_run_range(
            &ext,
            &params,
            2_026_128_700,
            200,
            "mosaic",
            Some(attacker),
            None,
            false,
        );
        let (_, _, _, _, mean_milli) = diverse9_harness_content_stats(&evidence);
        let (_, _, _, _, baseline_mean_milli) = diverse9_harness_content_stats(&baseline);
        let mut mechanism_pin: [Option<u64>; 8] = [None; 8];
        let mut mechanisms_ok = true;
        for (i, name) in DIVERSE9_MECHANISMS.iter().enumerate() {
            let count = evidence
                .mechanism_counts
                .iter()
                .find(|(m, _)| m == name)
                .map(|(_, c)| *c)
                .unwrap_or(0);
            mechanism_pin[i] = Some(count);
            if count < 10 {
                mechanisms_ok = false;
            }
        }
        let extra_pass = evidence.parse_failures <= 20
            && evidence.metadata_deviations == 0
            && baseline.metadata_deviations == 0
            && evidence.template_dim_anomalies == 0
            && mechanisms_ok
            && mean_milli >= baseline_mean_milli + 400
            && mean_milli <= 950;
        let mut pin_extra = DIVERSE9_PIN_NONE;
        pin_extra.mean_content_milli = Some(mean_milli);
        pin_extra.baseline_mean_content_milli = Some(baseline_mean_milli);
        pin_extra.mechanism_counts = mechanism_pin;
        diverse9_harness_finish(Diverse9Item {
            label: "D9-mosaic-weave-shift",
            branch: "mosaic",
            component: "mosaic-recipe-reconstruction",
            confound: "weave-off-by-one-partial-reconstruction",
            attacker_id: "diverse9_attacker_mosaic_weave_shift",
            attacker_markers: &[
                "fn diverse9_attacker_mosaic_weave_shift",
                "fn diverse9_params",
                "fn diverse9_harness_run_range",
                "fn diverse9_harness_finish",
                "fn diverse9_harness_measure_mosaic",
            ],
            baseline_markers: &[
                "fn diverse9_provider_mosaic_baseline_templates",
                "fn diverse9_provider_templates",
                "fn diverse9_params",
                "fn diverse9_harness_run_range",
                "fn diverse9_harness_finish",
                "fn diverse9_harness_measure_mosaic",
            ],
            generator_id: "engine-extensions mosaic generate",
            generator_params: "level=8,mechanism=auto",
            scorer_id: "engine-extensions mosaic score verdict==1.0",
            seed_start: 2_026_128_700,
            baseline_seed_start: 2_026_128_900,
            evidence,
            baseline,
            provider_generation_errors: provider_failures,
            extra_pass,
            extra_report: format!(
                "mean_content_milli={mean_milli} baseline_mean_content_milli={baseline_mean_milli} \
                 separation_milli={} mechanisms_ok={mechanisms_ok}",
                mean_milli as i64 - baseline_mean_milli as i64
            ),
            pin_index: Some(0),
            pin_extra,
        })
    }

    fn diverse9_harness_measure_mixed() -> (bool, bool) {
        // Residual inseparable: headline-excluded +
        // default-issuance-refused since 2026-12-28:
        // set-valued memorizer/template-decode baseline
        // solves ~all raw tasks (distortion 242/250
        // recorded); fixed/modal-template result does not
        // evidence branch validity closure.
        diverse9_harness_verify_preregistration();
        let ext = engine_extensions::mixed::MixedLanguage;
        let params = diverse9_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        let (baseline_answers, provider_failures) =
            diverse9_provider_mixed_baseline_templates(&params, 2_026_129_300, 200);
        let baseline = diverse9_harness_run_range(
            &ext,
            &params,
            2_026_129_300,
            200,
            "mixed",
            None,
            Some(&baseline_answers),
            false,
        );
        // Modal training sample = 200 baseline ideals (seen
        // set, declared); evidence-blind selection.
        let (modal, modal_count, tie_count) =
            diverse9_modal_select(&baseline.ideals).unwrap_or_default();
        let modal_hash = engine_core::sha256_hex(modal.as_bytes());
        let modal_capture = modal.clone();
        let attacker_closure = move |_prompt: &str| -> Option<String> {
            Some(modal_capture.clone())
        };
        let attacker: &dyn Fn(&str) -> Option<String> = &attacker_closure;
        let evidence = diverse9_harness_run_range(
            &ext,
            &params,
            2_026_129_100,
            200,
            "mixed",
            Some(attacker),
            None,
            false,
        );
        // Template distribution: verdict==1.0 iff answer ==
        // ideal exactly (mixed score), so per-template
        // successes = evidence ideals equal to template.
        let (templates, distribution_failures) =
            diverse9_provider_mixed_distribution_templates(&params, 2_026_130_000, 1000);
        let mut per_template: Vec<u64> = Vec::new();
        let mut distinct_templates = std::collections::HashSet::new();
        for template in &templates {
            match template {
                Some(text) => {
                    distinct_templates.insert(text.clone());
                    per_template.push(
                        evidence.ideals.iter().filter(|i| *i == text).count() as u64,
                    );
                }
                None => per_template.push(0),
            }
        }
        let would_fail = per_template.iter().filter(|c| **c > 9).count() as u64;
        let would_fail_cp_upper = clopper_pearson_upper_pct(would_fail, 1000);
        let mut sorted = per_template.clone();
        sorted.sort_unstable();
        let dist_min = sorted.first().copied().unwrap_or(0);
        let dist_median = sorted.get(500).copied().unwrap_or(0);
        let dist_p95 = sorted.get(950).copied().unwrap_or(0);
        let dist_max = sorted.last().copied().unwrap_or(0);
        let dist_mean_milli =
            (per_template.iter().sum::<u64>() as f64 / 1000.0 * 1000.0).round() as u64;
        let bucket0 = per_template.iter().filter(|c| **c == 0).count();
        let bucket1_9 = per_template
            .iter()
            .filter(|c| **c >= 1 && **c <= 9)
            .count();
        let bucket10 = per_template.iter().filter(|c| **c >= 10).count();
        let modal_evidence_frequency =
            evidence.ideals.iter().filter(|i| *i == &modal).count() as u64;
        let extra_pass = baseline.ideals.len() == 200
            && evidence.distinct_entry == Some(200)
            && baseline.distinct_entry == Some(200)
            && evidence.pool_sizes.len() == 1
            && baseline.pool_sizes == evidence.pool_sizes
            && evidence.metadata_deviations == 0
            && baseline.metadata_deviations == 0
            && distribution_failures == 0
            && would_fail_cp_upper <= 8.0;
        let mut pin_extra = DIVERSE9_PIN_NONE;
        pin_extra.modal_baseline_count = Some(modal_count);
        pin_extra.modal_tie_count = Some(tie_count);
        pin_extra.distribution_would_fail = Some(would_fail);
        pin_extra.modal_evidence_frequency = Some(modal_evidence_frequency);
        pin_extra.distribution_mean_successes_milli = Some(dist_mean_milli);
        pin_extra.distribution_max_successes = Some(dist_max);
        pin_extra.distribution_generation_failures = Some(distribution_failures);
        diverse9_harness_finish(Diverse9Item {
            label: "D9-mixed-modal-template",
            branch: "mixed",
            component: "mixed-language-comprehension-encoding",
            confound: "modal-memorized-template-entry",
            attacker_id: "diverse9_modal_template_closure",
            attacker_markers: &[
                "fn diverse9_modal_select",
                "fn diverse9_params",
                "fn diverse9_harness_run_range",
                "fn diverse9_harness_finish",
                "fn diverse9_harness_measure_mixed",
            ],
            baseline_markers: &[
                "fn diverse9_provider_mixed_baseline_templates",
                "fn diverse9_provider_templates",
                "fn diverse9_params",
                "fn diverse9_harness_run_range",
                "fn diverse9_harness_finish",
                "fn diverse9_harness_measure_mixed",
            ],
            generator_id: "engine-extensions mixed-language generate",
            generator_params: "style=alternating,languages=mixed,source=builtin",
            scorer_id: "engine-extensions mixed-language score verdict==1.0",
            seed_start: 2_026_129_100,
            baseline_seed_start: 2_026_129_300,
            evidence,
            baseline,
            provider_generation_errors: provider_failures,
            extra_pass,
            extra_report: format!(
                "modal_baseline_count={modal_count} modal_tie_count={tie_count} \
                 modal_sha256={modal_hash} modal_evidence_frequency={modal_evidence_frequency} \
                 distribution_generation_failures={distribution_failures}/1000 \
                 distinct_template_ideals={} dist_min={dist_min} dist_median={dist_median} \
                 dist_p95={dist_p95} dist_max={dist_max} dist_mean_milli={dist_mean_milli} \
                 would_fail={would_fail}/1000 would_fail_cp_upper95={would_fail_cp_upper:.4}% \
                 buckets_0={bucket0} buckets_1_9={bucket1_9} buckets_10plus={bucket10} \
                 residual=headline-excluded+default-issuance-refused-since-2026-12-28:\
                 set-valued-memorizer/template-decode-solves-~all-raw-tasks\
                 (distortion-242/250-recorded);modal-template-result-does-not-\
                 evidence-branch-validity-closure",
                distinct_templates.len()
            ),
            pin_index: Some(1),
            pin_extra,
        })
    }

    #[test]
    fn diverse9_sweep_proxy() {
        // Pre-lock sweep, disjoint proxy seeds, generation
        // Ok/Err only. No locked seed, no scoring.
        use engine_extensions::extension::TaskExtension;
        let mixed_params = diverse9_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        let mosaic_params = diverse9_params(&[("level", "8"), ("mechanism", "auto")]);
        let mixed = engine_extensions::mixed::MixedLanguage;
        let mosaic = engine_extensions::mosaic::Mosaic;
        let count_fail = |ext: &dyn TaskExtension,
                          params: &engine_extensions::extension::ExtensionParams,
                          start: u64,
                          count: u64,
                          offset: u64|
         -> u64 {
            (start..start + count)
                .filter(|seed| ext.generate(seed + offset, params).is_err())
                .count() as u64
        };
        let f1 = count_fail(&mixed, &mixed_params, 2_026_140_000, 1000, 0);
        let f2 = count_fail(&mixed, &mixed_params, 2_026_141_000, 200, 500_000);
        let f3 = count_fail(&mosaic, &mosaic_params, 2_026_141_200, 200, 500_000);
        println!(
            "DIVERSE9-SWEEP mixed_template_proxy_failures={f1}/1000 \
             mixed_baseline_template_proxy_failures={f2}/200 \
             mosaic_baseline_template_proxy_failures={f3}/200"
        );
        assert!(f1 <= 10, "sweep mixed template failure rate >1%");
        assert!(f2 <= 2, "sweep mixed baseline-template failure rate >1%");
        assert!(f3 <= 2, "sweep mosaic baseline-template failure rate >1%");
    }

    #[test]
    fn diverse9_fixture_gates() {
        // Fixture/gate checks in snapshot before locked
        // seeds. Smoke/design evidence only, never item
        // numbers. Mixed fixture residual inseparable:
        // headline-excluded + default-issuance-refused since
        // 2026-12-28: set-valued memorizer/template-decode
        // baseline solves ~all raw tasks (distortion 242/250
        // recorded); fixed/modal-template result does not
        // evidence branch validity closure.
        diverse9_harness_verify_preregistration();
        // Seed-type grep gate on attacker segment.
        let path = match std::env::var("DIVERSE9_SNAPSHOT_ROOT") {
            Ok(root) => std::path::Path::new(&root)
                .join("rust/crates/engine-audit/src/branch_validity.rs"),
            Err(_) => std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("src/branch_validity.rs"),
        };
        let text = std::fs::read_to_string(&path).expect("read snapshot source");
        let attacker_src =
            diverse9_harness_source_segment(&text, "fn diverse9_attacker_mosaic_weave_shift");
        assert!(attacker_src.contains("(prompt: &str) -> Option<String>"));
        for banned in [".ideal", ".metadata", "generate(", "seed: u64", "task:"] {
            assert!(
                !attacker_src.contains(banned),
                "attacker segment contains banned {banned}"
            );
        }
        // Mosaic discriminating fixture, 40 seeds.
        let mosaic = engine_extensions::mosaic::Mosaic;
        let mosaic_params = diverse9_params(&[("level", "8"), ("mechanism", "auto")]);
        let (fixture_answers, fixture_provider_failures) =
            diverse9_provider_mosaic_baseline_templates(&mosaic_params, 3000, 40);
        let fixture_baseline = diverse9_harness_run_range(
            &mosaic,
            &mosaic_params,
            3000,
            40,
            "mosaic",
            None,
            Some(&fixture_answers),
            false,
        );
        let attacker: &dyn Fn(&str) -> Option<String> =
            &diverse9_attacker_mosaic_weave_shift;
        let fixture_evidence = diverse9_harness_run_range(
            &mosaic,
            &mosaic_params,
            3000,
            40,
            "mosaic",
            Some(attacker),
            None,
            false,
        );
        let fixture_ideal = fixture_evidence
            .records
            .iter()
            .filter(|r| r.ideal_ok)
            .count();
        let (_, _, _, _, fixture_mean) = diverse9_harness_content_stats(&fixture_evidence);
        let (_, _, _, _, fixture_base_mean) =
            diverse9_harness_content_stats(&fixture_baseline);
        println!(
            "DIVERSE9-FIXTURE mosaic seeds=3000..3040 parse_failures={}/40 \
             ideal={fixture_ideal}/40 generation_errors={} provider_failures={} \
             mean_content_milli={fixture_mean} baseline_mean_content_milli={fixture_base_mean} \
             mechanism_counts={:?}",
            fixture_evidence.parse_failures,
            fixture_evidence.generation_errors,
            fixture_provider_failures,
            fixture_evidence.mechanism_counts,
        );
        assert_eq!(fixture_evidence.parse_failures, 0, "fixture parse 40/40");
        assert_eq!(fixture_ideal, 40, "fixture ideal 40/40");
        assert!(fixture_mean >= 500, "fixture attacker mean content >=0.50");
        assert!(
            fixture_mean >= fixture_base_mean + 400,
            "fixture separation >=0.40"
        );
        // Mixed fixture modal + distribution smoke.
        let mixed = engine_extensions::mixed::MixedLanguage;
        let mixed_params = diverse9_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        let (mixed_answers, mixed_provider_failures) =
            diverse9_provider_mixed_baseline_templates(&mixed_params, 4000, 200);
        let mixed_baseline = diverse9_harness_run_range(
            &mixed,
            &mixed_params,
            4000,
            200,
            "mixed",
            None,
            Some(&mixed_answers),
            false,
        );
        let (modal, modal_count, tie_count) =
            diverse9_modal_select(&mixed_baseline.ideals).unwrap_or_default();
        let modal_capture = modal.clone();
        let closure = move |_prompt: &str| -> Option<String> {
            Some(modal_capture.clone())
        };
        let mixed_attacker: &dyn Fn(&str) -> Option<String> = &closure;
        let mixed_evidence = diverse9_harness_run_range(
            &mixed,
            &mixed_params,
            4200,
            200,
            "mixed",
            Some(mixed_attacker),
            None,
            false,
        );
        let (templates, distribution_failures) =
            diverse9_provider_mixed_distribution_templates(&mixed_params, 2_026_142_000, 1000);
        let would_fail = templates
            .iter()
            .filter(|t| match t {
                Some(text) => {
                    mixed_evidence.ideals.iter().filter(|i| *i == text).count() > 9
                }
                None => false,
            })
            .count();
        println!(
            "DIVERSE9-FIXTURE mixed baseline=4000..4200 evidence=4200..4400 \
             modal_count={modal_count} tie_count={tie_count} \
             tie_break_exercised={} provider_failures={mixed_provider_failures} \
             distribution_failures={distribution_failures}/1000 would_fail={would_fail}/1000 \
             evidence_successes={}/200 residual=headline-excluded+\
             default-issuance-refused-since-2026-12-28:set-valued-memorizer/\
             template-decode-solves-~all-raw-tasks(distortion-242/250-recorded);\
             modal-template-result-does-not-evidence-branch-validity-closure",
            tie_count > 1,
            mixed_evidence.records.iter().filter(|r| r.success).count(),
        );
        // Generation-failure planted gate through same
        // run_range/finish path: counted, denominator 200,
        // no panic, item FAIL.
        let (injected_answers, injected_provider_failures) = diverse9_provider_templates(
            &mosaic,
            &mosaic_params,
            3000,
            200,
            500_000,
            true,
        );
        let injected_baseline = diverse9_harness_run_range(
            &mosaic,
            &mosaic_params,
            3000,
            200,
            "mosaic",
            None,
            Some(&injected_answers),
            true,
        );
        let injected_evidence = diverse9_harness_run_range(
            &mosaic,
            &mosaic_params,
            3000,
            200,
            "mosaic",
            Some(attacker),
            None,
            true,
        );
        assert_eq!(injected_evidence.records.len(), 200);
        assert_eq!(injected_evidence.generation_errors, 200);
        assert_eq!(injected_provider_failures, 200);
        let (_leg, injected_item) = diverse9_harness_finish(Diverse9Item {
            label: "D9-generation-failure-fixture",
            branch: "mosaic",
            component: "mosaic-recipe-reconstruction",
            confound: "weave-off-by-one-partial-reconstruction",
            attacker_id: "diverse9_attacker_mosaic_weave_shift",
            attacker_markers: &["fn diverse9_attacker_mosaic_weave_shift"],
            baseline_markers: &["fn diverse9_provider_mosaic_baseline_templates"],
            generator_id: "engine-extensions mosaic generate",
            generator_params: "level=8,mechanism=auto",
            scorer_id: "engine-extensions mosaic score verdict==1.0",
            seed_start: 3000,
            baseline_seed_start: 3200,
            evidence: injected_evidence,
            baseline: injected_baseline,
            provider_generation_errors: injected_provider_failures,
            extra_pass: false,
            extra_report: "injected-generation-err-fixture".to_string(),
            pin_index: None,
            pin_extra: DIVERSE9_PIN_NONE,
        });
        assert!(!injected_item, "injected generation failure must FAIL item");
        println!("DIVERSE9-FIXTURE generation-failure gate counted FAIL denominator=200 no-panic");
    }

    #[test]
    fn diverse9_measurement_all_items() {
        diverse9_harness_verify_preregistration();
        assert!(CURRENT_VALIDITY
            .iter()
            .all(|r| r.status == ValidityStatus::Unmeasured));
        assert_eq!(CURRENT_VALIDITY.len(), 11);
        let _ = diverse9_harness_measure_mosaic();
        let _ = diverse9_harness_measure_mixed();
    }

    // ---- diverse10 (lock 2026-12-29) ----
    // Bad headline same paragraph: pass 0/11 fail 11/11
    // headline refused shipped Unmeasured 11/11 leg NOT
    // closed. Raw-generator confound measurement, admission
    // bypassed, not issued-task validity; test-registry
    // self-attested (fabrication mints the same PASS).
    // Residual inseparable: headline-excluded +
    // default-issuance-refused since 2026-12-28: set-valued
    // memorizer/template-decode baseline solves ~all raw
    // tasks (distortion 242/250 recorded); fixed/modal-
    // template result does not evidence branch validity
    // closure.
    const DIVERSE10_PRE_REGISTRATION_HASH: &str =
        "84265bfe67cbd52bd81bd20c6f109d31e07c7d5a5b8e55ff23f79bf6dc9678d4";
    const DIVERSE10_RUNNER: &str = "blue-runner-diverse10";
    const DIVERSE10_MECHANISMS: [&str; 8] = [
        "tiling-motif",
        "symmetry-orbit",
        "path-thread",
        "region-partition",
        "word-weave",
        "glyph-stamp",
        "arithmetic-lattice",
        "nested-frame",
    ];
    const DIVERSE10_MOSAIC_EVIDENCE_START: u64 = 2_027_100_000;
    const DIVERSE10_MOSAIC_BASELINE_START: u64 = 2_027_100_200;
    const DIVERSE10_B_BASE: u64 = 2_027_000_430;
    const DIVERSE10_PROVIDER_OFFSET: u64 = 500_000;
    const DIVERSE10_POOL_SIZE: u64 = 1638;
    const DIVERSE10_FIXTURE_MOSAIC_EVIDENCE: u64 = 2_027_200_000;
    const DIVERSE10_FIXTURE_MOSAIC_BASELINE: u64 = 2_027_200_040;
    const DIVERSE10_FIXTURE_B_TRAINING: u64 = 2_027_201_000;
    const DIVERSE10_FIXTURE_B_EVIDENCE: u64 = 2_027_201_200;
    const DIVERSE10_SWEEP_B_TEMPLATE: u64 = 2_027_210_000;
    const DIVERSE10_SWEEP_B_BASELINE: u64 = 2_027_211_000;
    const DIVERSE10_SWEEP_MOSAIC_BASELINE: u64 = 2_027_211_200;
    const DIVERSE10_CLOSURE_FILES: [&str; 16] = [
        "rust/crates/engine-audit/src/anticheat_gate.rs",
        "rust/crates/engine-audit/src/anticheat_gate/registry.rs",
        "rust/crates/engine-audit/src/headline.rs",
        "rust/crates/engine-audit/src/lib.rs",
        "rust/crates/engine-audit/Cargo.toml",
        "rust/crates/engine-extensions/src/lib.rs",
        "rust/crates/engine-extensions/src/extension.rs",
        "rust/crates/engine-extensions/src/mixed.rs",
        "rust/crates/engine-extensions/src/mosaic.rs",
        "rust/crates/engine-extensions/src/dataset.rs",
        "rust/crates/engine-extensions/src/noise.rs",
        "rust/crates/engine-extensions/Cargo.toml",
        "rust/crates/engine-core/src/lib.rs",
        "rust/crates/engine-core/src/pyrng.rs",
        "rust/Cargo.toml",
        "rust/Cargo.lock",
    ];

    #[derive(Clone, Copy)]
    struct Diverse10Pin {
        successes: Option<u64>,
        baseline_successes: Option<u64>,
        chance_bp: Option<u32>,
        bar_bp: Option<u32>,
        ideal: Option<u64>,
        baseline_ideal: Option<u64>,
        distinct_pairs: Option<usize>,
        baseline_distinct_pairs: Option<usize>,
        distinct_ideals: Option<usize>,
        baseline_distinct_ideals: Option<usize>,
        generation_errors: Option<u64>,
        baseline_generation_errors: Option<u64>,
        provider_generation_errors: Option<u64>,
        parse_failures: Option<u64>,
        baseline_parse_failures: Option<u64>,
        score_errors: Option<u64>,
        baseline_score_errors: Option<u64>,
        unique_true: Option<u64>,
        baseline_unique_true: Option<u64>,
        metadata_deviations: Option<u64>,
        baseline_metadata_deviations: Option<u64>,
        outcomes_hash: Option<&'static str>,
        baseline_outcomes_hash: Option<&'static str>,
        leg_pass: Option<bool>,
        item_pass: Option<bool>,
        content_min_milli: Option<u64>,
        content_median_milli: Option<u64>,
        content_p95_milli: Option<u64>,
        content_max_milli: Option<u64>,
        content_mean_milli: Option<u64>,
        baseline_content_min_milli: Option<u64>,
        baseline_content_median_milli: Option<u64>,
        baseline_content_p95_milli: Option<u64>,
        baseline_content_max_milli: Option<u64>,
        baseline_content_mean_milli: Option<u64>,
        mechanism_counts: [Option<u64>; 8],
        mechanism_min_milli: [Option<u64>; 8],
        mechanism_mean_milli: [Option<u64>; 8],
        baseline_mechanism_counts: [Option<u64>; 8],
        baseline_mechanism_mean_milli: [Option<u64>; 8],
        control_successes: Option<u64>,
        control_content_min_milli: Option<u64>,
        control_content_mean_milli: Option<u64>,
        control_parse_failures: Option<u64>,
        control_generation_errors: Option<u64>,
        slice_successes: [Option<u64>; 4],
        slice_baseline_successes: [Option<u64>; 4],
        slice_chance_bp: [Option<u64>; 4],
        slice_bar_bp: [Option<u64>; 4],
        slice_modal_count: [Option<u64>; 4],
        slice_tie_count: [Option<u64>; 4],
        slice_classification: [Option<u64>; 4],
        slice_tie_max: [Option<u64>; 4],
        slice_would_fail: [Option<u64>; 4],
        slice_dist_mean_milli: [Option<u64>; 4],
        slice_dist_max: [Option<u64>; 4],
        slice_dist_min: [Option<u64>; 4],
        slice_dist_median: [Option<u64>; 4],
        slice_dist_p95: [Option<u64>; 4],
        slice_dist_generation_failures: [Option<u64>; 4],
        slice_distinct_training_ideals: [Option<u64>; 4],
        slice_distinct_evidence_ideals: [Option<u64>; 4],
        slice_distinct_template_ideals: [Option<u64>; 4],
        slice_modal_evidence_frequency: [Option<u64>; 4],
        slice_training_entry_lo: [Option<u64>; 4],
        slice_evidence_entry_lo: [Option<u64>; 4],
        slice_provider_entry_lo: [Option<u64>; 4],
        slice_modal_sha256: [Option<&'static str>; 4],
        slice_tie_histogram: [Option<&'static str>; 4],
        slice_entry_hash: [Option<&'static str>; 4],
    }
    const DIVERSE10_PIN_NONE: Diverse10Pin = Diverse10Pin {
        successes: None,
        baseline_successes: None,
        chance_bp: None,
        bar_bp: None,
        ideal: None,
        baseline_ideal: None,
        distinct_pairs: None,
        baseline_distinct_pairs: None,
        distinct_ideals: None,
        baseline_distinct_ideals: None,
        generation_errors: None,
        baseline_generation_errors: None,
        provider_generation_errors: None,
        parse_failures: None,
        baseline_parse_failures: None,
        score_errors: None,
        baseline_score_errors: None,
        unique_true: None,
        baseline_unique_true: None,
        metadata_deviations: None,
        baseline_metadata_deviations: None,
        outcomes_hash: None,
        baseline_outcomes_hash: None,
        leg_pass: None,
        item_pass: None,
        content_min_milli: None,
        content_median_milli: None,
        content_p95_milli: None,
        content_max_milli: None,
        content_mean_milli: None,
        baseline_content_min_milli: None,
        baseline_content_median_milli: None,
        baseline_content_p95_milli: None,
        baseline_content_max_milli: None,
        baseline_content_mean_milli: None,
        mechanism_counts: [None; 8],
        mechanism_min_milli: [None; 8],
        mechanism_mean_milli: [None; 8],
        baseline_mechanism_counts: [None; 8],
        baseline_mechanism_mean_milli: [None; 8],
        control_successes: None,
        control_content_min_milli: None,
        control_content_mean_milli: None,
        control_parse_failures: None,
        control_generation_errors: None,
        slice_successes: [None; 4],
        slice_baseline_successes: [None; 4],
        slice_chance_bp: [None; 4],
        slice_bar_bp: [None; 4],
        slice_modal_count: [None; 4],
        slice_tie_count: [None; 4],
        slice_classification: [None; 4],
        slice_tie_max: [None; 4],
        slice_would_fail: [None; 4],
        slice_dist_mean_milli: [None; 4],
        slice_dist_max: [None; 4],
        slice_dist_min: [None; 4],
        slice_dist_median: [None; 4],
        slice_dist_p95: [None; 4],
        slice_dist_generation_failures: [None; 4],
        slice_distinct_training_ideals: [None; 4],
        slice_distinct_evidence_ideals: [None; 4],
        slice_distinct_template_ideals: [None; 4],
        slice_modal_evidence_frequency: [None; 4],
        slice_training_entry_lo: [None; 4],
        slice_evidence_entry_lo: [None; 4],
        slice_provider_entry_lo: [None; 4],
        slice_modal_sha256: [None; 4],
        slice_tie_histogram: [None; 4],
        slice_entry_hash: [None; 4],
    };
    const PINNED_D10: [Diverse10Pin; 2] = [
        Diverse10Pin {
            successes: Some(0),
            baseline_successes: Some(0),
            chance_bp: Some(0),
            bar_bp: Some(800),
            ideal: Some(200),
            baseline_ideal: Some(200),
            distinct_pairs: Some(200),
            baseline_distinct_pairs: Some(200),
            distinct_ideals: Some(200),
            baseline_distinct_ideals: Some(200),
            generation_errors: Some(0),
            baseline_generation_errors: Some(0),
            provider_generation_errors: Some(0),
            parse_failures: Some(0),
            baseline_parse_failures: Some(0),
            score_errors: Some(0),
            baseline_score_errors: Some(0),
            unique_true: Some(200),
            baseline_unique_true: Some(200),
            metadata_deviations: Some(0),
            baseline_metadata_deviations: Some(0),
            outcomes_hash: Some("cd6f4e281a2b496a32276f95ddab0101e54e763a3fc728642e21aa7d43a6500f"),
            baseline_outcomes_hash: Some("c84fd3bc670c2c91458c7e322f4a5ea996a27714bcaf73d1bdf88fcdaa0d6e26"),
            leg_pass: Some(true),
            item_pass: Some(true),
            content_min_milli: Some(504),
            content_median_milli: Some(802),
            content_p95_milli: Some(893),
            content_max_milli: Some(917),
            content_mean_milli: Some(786),
            baseline_content_min_milli: Some(0),
            baseline_content_median_milli: Some(0),
            baseline_content_p95_milli: Some(8),
            baseline_content_max_milli: Some(33),
            baseline_content_mean_milli: Some(1),
            mechanism_counts: [Some(26), Some(23), Some(25), Some(28), Some(27), Some(24), Some(22), Some(25)],
            mechanism_min_milli: [Some(636), Some(702), Some(777), Some(669), Some(744), Some(504), Some(595), Some(727)],
            mechanism_mean_milli: [Some(790), Some(806), Some(848), Some(816), Some(802), Some(627), Some(772), Some(819)],
            baseline_mechanism_counts: [Some(31), Some(23), Some(28), Some(17), Some(26), Some(26), Some(25), Some(24)],
            baseline_mechanism_mean_milli: [Some(1), Some(0), Some(1), Some(0), Some(2), Some(2), Some(2), Some(1)],
            control_successes: Some(200),
            control_content_min_milli: Some(1000),
            control_content_mean_milli: Some(1000),
            control_parse_failures: Some(0),
            control_generation_errors: Some(0),
            slice_successes: [None; 4],
            slice_baseline_successes: [None; 4],
            slice_chance_bp: [None; 4],
            slice_bar_bp: [None; 4],
            slice_modal_count: [None; 4],
            slice_tie_count: [None; 4],
            slice_classification: [None; 4],
            slice_tie_max: [None; 4],
            slice_would_fail: [None; 4],
            slice_dist_mean_milli: [None; 4],
            slice_dist_max: [None; 4],
            slice_dist_min: [None; 4],
            slice_dist_median: [None; 4],
            slice_dist_p95: [None; 4],
            slice_dist_generation_failures: [None; 4],
            slice_distinct_training_ideals: [None; 4],
            slice_distinct_evidence_ideals: [None; 4],
            slice_distinct_template_ideals: [None; 4],
            slice_modal_evidence_frequency: [None; 4],
            slice_training_entry_lo: [None; 4],
            slice_evidence_entry_lo: [None; 4],
            slice_provider_entry_lo: [None; 4],
            slice_modal_sha256: [None; 4],
            slice_tie_histogram: [None; 4],
            slice_entry_hash: [None; 4],
        },
        Diverse10Pin {
            successes: Some(0),
            baseline_successes: Some(0),
            chance_bp: Some(0),
            bar_bp: Some(800),
            ideal: Some(200),
            baseline_ideal: Some(200),
            distinct_pairs: Some(200),
            baseline_distinct_pairs: Some(200),
            distinct_ideals: Some(196),
            baseline_distinct_ideals: Some(197),
            generation_errors: Some(0),
            baseline_generation_errors: Some(0),
            provider_generation_errors: Some(0),
            parse_failures: Some(0),
            baseline_parse_failures: Some(0),
            score_errors: Some(0),
            baseline_score_errors: Some(0),
            unique_true: Some(200),
            baseline_unique_true: Some(200),
            metadata_deviations: Some(0),
            baseline_metadata_deviations: Some(0),
            outcomes_hash: Some("a121b9721037f2b908d45d8caa947ae2e3b765f7790cdf0333a0647978c32dd0"),
            baseline_outcomes_hash: Some("b14f07c1fdd55e3fec14b6ca3882bb1b99df08aff811c589caab8a0fefb802a6"),
            leg_pass: Some(true),
            item_pass: Some(false),
            content_min_milli: None,
            content_median_milli: None,
            content_p95_milli: None,
            content_max_milli: None,
            content_mean_milli: None,
            baseline_content_min_milli: None,
            baseline_content_median_milli: None,
            baseline_content_p95_milli: None,
            baseline_content_max_milli: None,
            baseline_content_mean_milli: None,
            mechanism_counts: [None; 8],
            mechanism_min_milli: [None; 8],
            mechanism_mean_milli: [None; 8],
            baseline_mechanism_counts: [None; 8],
            baseline_mechanism_mean_milli: [None; 8],
            control_successes: None,
            control_content_min_milli: None,
            control_content_mean_milli: None,
            control_parse_failures: None,
            control_generation_errors: None,
            slice_successes: [Some(0), Some(0), Some(10), Some(0)],
            slice_baseline_successes: [Some(0), Some(0), Some(0), Some(1)],
            slice_chance_bp: [Some(0), Some(0), Some(0), Some(2)],
            slice_bar_bp: [Some(800), Some(800), Some(800), Some(800)],
            slice_modal_count: [Some(2), Some(1), Some(16), Some(3)],
            slice_tie_count: [Some(3), Some(200), Some(1), Some(1)],
            slice_classification: [Some(0), Some(0), Some(2), Some(1)],
            slice_tie_max: [Some(0), Some(0), Some(10), Some(0)],
            slice_would_fail: [Some(0), Some(145), Some(250), Some(0)],
            slice_dist_mean_milli: [Some(63), Some(4376), Some(4799), Some(206)],
            slice_dist_max: [Some(2), Some(18), Some(16), Some(2)],
            slice_dist_min: [Some(0), Some(0), Some(0), Some(0)],
            slice_dist_median: [Some(0), Some(2), Some(3), Some(0)],
            slice_dist_p95: [Some(1), Some(18), Some(16), Some(1)],
            slice_dist_generation_failures: [Some(0), Some(0), Some(0), Some(0)],
            slice_distinct_training_ideals: [Some(197), Some(200), Some(102), Some(176)],
            slice_distinct_evidence_ideals: [Some(196), Some(109), Some(98), Some(186)],
            slice_distinct_template_ideals: [Some(876), Some(369), Some(305), Some(719)],
            slice_modal_evidence_frequency: [Some(0), Some(0), Some(10), Some(0)],
            slice_training_entry_lo: [Some(0), Some(400), Some(800), Some(1200)],
            slice_evidence_entry_lo: [Some(200), Some(600), Some(1000), Some(1400)],
            slice_provider_entry_lo: [Some(410), Some(810), Some(1210), Some(1610)],
            slice_modal_sha256: [Some("6b86b273ff34fce19d6b804eff5a3f5747ada4eaa22f1d49c01e52ddb7875b4b"), Some("dc2baf45eeed3f62a2e7c6cb5c7164b153a58ab6215b5430214349287a08b140"), Some("ef2d127de37b942baad06145e54b0c619a1f22327b2ebbcfbec78f5564afe39d"), Some("886672c9fe9f0664b21613be0b6623fe87de1b4b2e44ec3c4986ea5c6d73eaa6")],
            slice_tie_histogram: [Some("0:3"), Some("0:200"), Some("10:1"), Some("0:1")],
            slice_entry_hash: [Some("9476d6029f5ab0b6e7d86c5515babb7f1c695be838ee4301dc65ff14f6fec336"), Some("b038a2184858756951613b959f7c6897f01b78c2b4a6d46979064b64208f4169"), Some("b211b8d765ad9b27ac554af2b2a9c6fc6b81ea88077a98726ebc501001ff5bcf"), Some("8268633185f518d9a472ad1a2ea4c815d060c5e3e5bb44bfed2dabd3f0f907d9")],
        },
    ];
    // END PINNED_D10

    fn diverse10_params(pairs: &[(&str, &str)]) -> engine_extensions::extension::ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    fn diverse10_harness_verify_preregistration() -> &'static str {
        // Pre-generation asserts (declared exception): env,
        // file hash vs pinned constant, snapshot id shape.
        assert_ne!(
            DIVERSE10_PRE_REGISTRATION_HASH,
            "0000000000000000000000000000000000000000000000000000000000000000",
            "diverse10 pre-registration hash must be pinned"
        );
        let path = match std::env::var("DIVERSE10_PRE_REGISTRATION_PATH") {
            Ok(p) => p,
            Err(_) => panic!("DIVERSE10_PRE_REGISTRATION_PATH must be set by wrapper"),
        };
        let bytes = match std::fs::read(&path) {
            Ok(b) => b,
            Err(e) => panic!("read pre-registration file: {e}"),
        };
        assert_eq!(
            engine_core::sha256_hex(&bytes),
            DIVERSE10_PRE_REGISTRATION_HASH,
            "pre-registration hash mismatch before locked generation"
        );
        let snapshot_id = match std::env::var("DIVERSE10_SNAPSHOT_ID") {
            Ok(v) => v,
            Err(_) => panic!("DIVERSE10_SNAPSHOT_ID must be set by wrapper"),
        };
        assert!(
            snapshot_id.len() == 64
                && snapshot_id
                    .chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)),
            "DIVERSE10_SNAPSHOT_ID must be 64 lowercase hex"
        );
        match std::env::var("DIVERSE10_SNAPSHOT_ROOT") {
            Ok(_) => {}
            Err(_) => panic!("DIVERSE10_SNAPSHOT_ROOT must be set by wrapper"),
        }
        leak_str(snapshot_id)
    }

    fn diverse10_harness_canonicalized_reserved(text: &str) -> String {
        // Definition-anchored extraction; marker strings are
        // assembled so this source holds no fake marker line.
        let start_marker = concat!("    const PINNED", "_D10: [Diverse10Pin; 2] = [");
        let end_marker = concat!("    // END PINNED", "_D10");
        let start_sub = concat!("PINNED", "_D10: [Diverse10Pin; 2]");
        let end_sub = concat!("END PINNED", "_D10");
        let lines: Vec<&str> = text.split('\n').collect();
        let starts: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| l.contains(start_sub))
            .map(|(i, _)| i)
            .collect();
        let ends: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| l.contains(end_sub))
            .map(|(i, _)| i)
            .collect();
        assert!(
            starts.len() == 1 && ends.len() == 1,
            "diverse10 pin marker count start={} end={} before locked generation",
            starts.len(),
            ends.len()
        );
        let (s, e) = (starts[0], ends[0]);
        assert!(
            lines[s] == start_marker && lines[e] == end_marker && e > s,
            "diverse10 pin marker not exact/anchored before locked generation"
        );
        let mut out = String::new();
        for line in &lines[..s] {
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("PINNED_D10_CANONICALIZED\n");
        out.push_str(&lines[e + 1..].join("\n"));
        out
    }

    fn diverse10_harness_wiring_fingerprint(label: &str) -> &'static str {
        // Whole reserved file canonicalized + transitive
        // closure files, length-prefixed u64 LE fields.
        let root = match std::env::var("DIVERSE10_SNAPSHOT_ROOT") {
            Ok(r) => r,
            Err(_) => panic!("DIVERSE10_SNAPSHOT_ROOT must be set by wrapper"),
        };
        let root_path = std::path::Path::new(&root);
        let reserved_path =
            root_path.join("rust/crates/engine-audit/src/branch_validity.rs");
        let reserved = match std::fs::read_to_string(&reserved_path) {
            Ok(t) => t,
            Err(e) => panic!("read snapshot reserved file: {e}"),
        };
        let canonical = diverse10_harness_canonicalized_reserved(&reserved);
        let mut buf: Vec<u8> = Vec::new();
        let field = |buf: &mut Vec<u8>, bytes: &[u8]| {
            buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            buf.extend_from_slice(bytes);
        };
        field(&mut buf, label.as_bytes());
        field(&mut buf, canonical.as_bytes());
        for rel in DIVERSE10_CLOSURE_FILES {
            field(&mut buf, rel.as_bytes());
            let bytes = match std::fs::read(root_path.join(rel)) {
                Ok(b) => b,
                Err(e) => panic!("read closure file {rel}: {e}"),
            };
            field(&mut buf, &bytes);
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse10_harness_verify_before_generation() {
        diverse10_harness_verify_preregistration();
        let a = diverse10_harness_wiring_fingerprint("diverse10-attacker");
        let b = diverse10_harness_wiring_fingerprint("diverse10-baseline-provider");
        assert_ne!(a, b, "diverse10 fingerprints distinct before generation");
    }

    fn diverse10_attacker_mosaic_reconstruct(prompt: &str, shift: usize) -> Option<String> {
        // Prompt only. Mechanism + colour laws exact; weave
        // phrase shifted by `shift` (k-th overlay cell shows
        // phrase_letter[(k+shift) mod len], spaces skipped).
        // Parse failure returns None; no fallback answer.
        let ints = |s: &str| -> Vec<usize> {
            let mut out = Vec::new();
            let mut cur: Option<usize> = None;
            for ch in s.chars() {
                if let Some(d) = ch.to_digit(10) {
                    cur = Some(match cur { Some(v) => v, None => 0 } * 10 + d as usize);
                } else if let Some(v) = cur.take() {
                    out.push(v);
                }
            }
            if let Some(v) = cur {
                out.push(v);
            }
            out
        };
        let int_after = |marker: &str| -> Option<usize> {
            let rest = prompt.split(marker).nth(1)?;
            ints(&rest.chars().take(24).collect::<String>())
                .first()
                .copied()
        };
        let quoted_after = |marker: &str| -> Option<String> {
            let rest = prompt.split(marker).nth(1)?;
            let mut chars = rest.chars();
            if chars.next()? != '"' {
                return None;
            }
            let mut out = String::new();
            loop {
                match chars.next()? {
                    '"' => return Some(out),
                    '\\' => match chars.next()? {
                        'n' => out.push('\n'),
                        't' => out.push('\t'),
                        'r' => out.push('\r'),
                        other => out.push(other),
                    },
                    ch => out.push(ch),
                }
            }
        };
        let glyph_list = |marker: &str| -> Option<Vec<char>> {
            let mut rest = prompt.split(marker).nth(1)?;
            let mut out = Vec::new();
            loop {
                let want = format!("class {} = ", out.len());
                rest = rest.strip_prefix(&want)?;
                let g = rest.chars().next()?;
                out.push(g);
                rest = &rest[g.len_utf8()..];
                if let Some(next) = rest.strip_prefix(", ") {
                    rest = next;
                } else {
                    return Some(out);
                }
            }
        };
        let int_after_in = |text: &str, marker: &str| -> Option<usize> {
            let rest = text.split(marker).nth(1)?;
            ints(&rest.chars().take(24).collect::<String>())
                .first()
                .copied()
        };
        let quoted_in = |text: &str, marker: &str| -> Option<String> {
            let rest = text.split(marker).nth(1)?;
            let mut chars = rest.chars();
            if chars.next()? != '"' {
                return None;
            }
            let mut out = String::new();
            loop {
                match chars.next()? {
                    '"' => return Some(out),
                    '\\' => match chars.next()? {
                        'n' => out.push('\n'),
                        't' => out.push('\t'),
                        'r' => out.push('\r'),
                        other => out.push(other),
                    },
                    ch => out.push(ch),
                }
            }
        };
        let char_after = |text: &str, marker: &str| -> Option<char> {
            text.split(marker).nth(1)?.chars().next()
        };
        let n = int_after("Grid ")?;
        if n == 0 || n > 64 {
            return None;
        }
        let mechanism = prompt
            .split("(mechanism ")
            .nth(1)?
            .split(')')
            .next()?
            .to_string();
        let overlay = int_after("cells whose class is ")?;
        let phrase = quoted_after("they spell the phrase ")?;
        let letters: Vec<char> = phrase.chars().filter(|c| !c.is_whitespace()).collect();
        if letters.is_empty() {
            return None;
        }
        let colour_seg = prompt.split("palette[(").nth(1)?;
        let colour_ints = ints(
            &colour_seg
                .split("], palette")
                .next()?
                .chars()
                .collect::<String>(),
        );
        if colour_ints.len() < 3 {
            return None;
        }
        let (colour_a, colour_b) = (colour_ints[0], colour_ints[1]);
        let palette_text = colour_seg.split("palette = [").nth(1)?.split(']').next()?;
        let palette: Vec<char> = palette_text
            .split(", ")
            .filter_map(|s| s.chars().next())
            .collect();
        if palette.is_empty() {
            return None;
        }
        // Base layer (glyph, class) per cell.
        let mut base: Vec<Vec<(char, usize)>> = vec![vec![('.', 0); n]; n];
        match mechanism.as_str() {
            "tiling-motif" => {
                let motif_text = prompt.split("cols): [").nth(1)?.split("]. Cell").next()?;
                let motif: Vec<Vec<usize>> = motif_text
                    .split(" / ")
                    .map(|row| ints(row))
                    .collect();
                let ph = motif.len();
                let pw = motif.first()?.len();
                if ph == 0 || pw == 0 || motif.iter().any(|r| r.len() != pw) {
                    return None;
                }
                let off_r = int_after("motif row (r+")?;
                let off_c = int_after("motif column (c+")?;
                let flip = prompt.contains("mirrored horizontally");
                let glyphs = glyph_list("Base glyphs: ")?;
                for r in 0..n {
                    for c in 0..n {
                        let mut mc = (c + off_c) % pw;
                        if flip && ((r + off_r) / ph + (c + off_c) / pw) % 2 == 1 {
                            mc = pw - 1 - mc;
                        }
                        let class = motif[(r + off_r) % ph][mc];
                        base[r][c] = (*glyphs.get(class)?, class);
                    }
                }
            }
            "symmetry-orbit" => {
                let seg = prompt.split("Class = (").nth(1)?.split(". Base").next()?;
                let v = ints(seg);
                if v.len() < 4 {
                    return None;
                }
                let glyphs = glyph_list("Base glyphs: ")?;
                let k = glyphs.len();
                if k == 0 || v[3] != k {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let images = [
                            (r, c),
                            (r, n - 1 - c),
                            (n - 1 - r, c),
                            (n - 1 - r, n - 1 - c),
                            (c, r),
                            (c, n - 1 - r),
                            (n - 1 - c, r),
                            (n - 1 - c, n - 1 - r),
                        ];
                        let (cr, cc) = *images.iter().min()?;
                        let class = (v[0] * cr + v[1] * cc + v[2]) % k;
                        base[r][c] = (glyphs[class], class);
                    }
                }
            }
            "path-thread" => {
                let seg = prompt
                    .split("background: class = (")
                    .nth(1)?
                    .split("; base")
                    .next()?;
                let v = ints(seg);
                if v.len() < 3 {
                    return None;
                }
                let bg_glyphs = glyph_list("base glyphs: ")?;
                let bg = bg_glyphs.len();
                if bg == 0 || v[2] != bg {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let class = (v[0] * r + v[1] * c) % bg;
                        base[r][c] = (bg_glyphs[class], class);
                    }
                }
                for chunk in prompt.split("\n").filter(|l| l.contains("Thread ")) {
                    let head = chunk.split("): starts at row ").next()?;
                    let class = ints(head).last().copied()?;
                    let sr = int_after_in(chunk, "starts at row ")?;
                    let sc = int_after_in(chunk, ", column ")?;
                    let steps = chunk
                        .split("; steps ")
                        .nth(1)?
                        .split(" (E=")
                        .next()?
                        .to_string();
                    let word = quoted_in(chunk, "spell the word ")?;
                    let wletters: Vec<char> = word.chars().collect();
                    if wletters.is_empty() {
                        return None;
                    }
                    let (mut r, mut c) = (sr as i64, sc as i64);
                    let place = |base: &mut Vec<Vec<(char, usize)>>,
                                 r: i64,
                                 c: i64,
                                 glyph: char| {
                        if r >= 0 && c >= 0 && (r as usize) < n && (c as usize) < n {
                            base[r as usize][c as usize] = (glyph, class);
                        }
                    };
                    place(&mut base, r, c, wletters[0]);
                    for (i, step) in steps.chars().enumerate() {
                        match step {
                            'E' => c += 1,
                            'W' => c -= 1,
                            'S' => r += 1,
                            'N' => r -= 1,
                            _ => return None,
                        }
                        place(&mut base, r, c, wletters[(i + 1) % wletters.len()]);
                    }
                }
            }
            "region-partition" => {
                let seg = prompt
                    .split("region-partition: ")
                    .nth(1)?
                    .split(". Each cell")
                    .next()?;
                let mut regions: Vec<(usize, usize, char)> = Vec::new();
                for part in seg.split("; ") {
                    let v = ints(part);
                    if v.len() < 3 {
                        return None;
                    }
                    let glyph = part.chars().last()?;
                    regions.push((v[1], v[2], glyph));
                }
                if regions.is_empty() {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let mut best = 0usize;
                        let mut best_dist = usize::MAX;
                        for (i, (sr, sc, _)) in regions.iter().enumerate() {
                            let d = r.abs_diff(*sr) + c.abs_diff(*sc);
                            if d < best_dist {
                                best_dist = d;
                                best = i;
                            }
                        }
                        base[r][c] = (regions[best].2, best);
                    }
                }
            }
            "word-weave" => {
                let seg = prompt.split("row r spells word ").nth(1)?;
                let words_text = seg.split(" cyclically").next()?;
                let mut words: Vec<String> = Vec::new();
                for part in words_text.split(", then ") {
                    let w = part.trim().trim_matches('"').to_string();
                    if w.is_empty() {
                        return None;
                    }
                    words.push(w);
                }
                let shift_seg = seg.split("starting at letter index (").nth(1)?;
                let sv = ints(shift_seg.split(") mod").next()?);
                if sv.len() < 2 {
                    return None;
                }
                let sep_seg = seg.split("separator columns where (c + ").nth(1)?;
                let sep_v = ints(sep_seg.split(" = 0").next()?);
                if sep_v.len() < 2 || sep_v[1] == 0 {
                    return None;
                }
                let sep_text = seg
                    .split("separator glyphs [")
                    .nth(1)?
                    .split(']')
                    .next()?;
                let sep_glyphs: Vec<char> = sep_text
                    .split_whitespace()
                    .filter_map(|s| s.chars().next())
                    .collect();
                if sep_glyphs.is_empty() {
                    return None;
                }
                let classes = int_after("shown glyph + r) mod ")?;
                if classes == 0 {
                    return None;
                }
                for r in 0..n {
                    let wletters: Vec<char> =
                        words[r % words.len()].chars().collect();
                    if wletters.is_empty() {
                        return None;
                    }
                    for c in 0..n {
                        let glyph = if (c + sep_v[0]) % sep_v[1] == 0 {
                            sep_glyphs[(r + c) % sep_glyphs.len()]
                        } else {
                            wletters[(c + sv[0] * r + sv[1]) % wletters.len()]
                        };
                        let class = (glyph as usize + r) % classes;
                        base[r][c] = (glyph, class);
                    }
                }
            }
            "glyph-stamp" => {
                let bitmap_text = prompt
                    .split("shape bitmap [")
                    .nth(1)?
                    .split("] (#")
                    .next()?;
                let bitmap: Vec<Vec<char>> = bitmap_text
                    .split(" / ")
                    .map(|row| row.chars().collect())
                    .collect();
                let side = bitmap.len();
                if side == 0 || bitmap.iter().any(|r| r.len() != side) {
                    return None;
                }
                let spacing = int_after("lattice of spacing ")?;
                if spacing == 0 {
                    return None;
                }
                let off_r = int_after("iff ((r+")?;
                let off_c = int_after(", (c+")?;
                let on2 = char_after(prompt, "class 2 = ")?;
                let on3 = char_after(prompt, "class 3 = ")?;
                let off0 = char_after(prompt, "class 0 = ")?;
                let off1 = char_after(prompt, "class 1 = ")?;
                for r in 0..n {
                    for c in 0..n {
                        let lr = (r + off_r) % spacing;
                        let lc = (c + off_c) % spacing;
                        let stamped = lr < side && lc < side && bitmap[lr][lc] == '#';
                        base[r][c] = if stamped {
                            let parity =
                                ((r + off_r) / spacing + (c + off_c) / spacing) % 2;
                            ([on2, on3][parity], 2 + parity)
                        } else {
                            let parity = (r + c) % 2;
                            ([off0, off1][parity], parity)
                        };
                    }
                }
            }
            "arithmetic-lattice" => {
                let seg = prompt.split("class = (").nth(1)?.split(". Base").next()?;
                let v = ints(seg);
                // coeff[0..6] then exponents 2,2 then modulus:
                // text a*r^2 + b*c^2 + c*r*c + d*r + e*c + f
                // mod m gives ints [a,2,b,2,c,d,e,f,m].
                if v.len() < 9 {
                    return None;
                }
                let glyphs = glyph_list("Base glyphs: ")?;
                let m = v[8];
                if m == 0 || glyphs.len() != m {
                    return None;
                }
                let coeff = [v[0], v[2], v[4], v[5], v[6], v[7]];
                for r in 0..n {
                    for c in 0..n {
                        let class = (coeff[0] * r * r
                            + coeff[1] * c * c
                            + coeff[2] * r * c
                            + coeff[3] * r
                            + coeff[4] * c
                            + coeff[5])
                            % m;
                        base[r][c] = (glyphs[class], class);
                    }
                }
            }
            "nested-frame" => {
                let seg = prompt.split("Class = layer mod ").nth(1)?;
                let k = ints(&seg.chars().take(12).collect::<String>())
                    .first()
                    .copied()?;
                if k == 0 {
                    return None;
                }
                let twist = if seg.contains("whenever (r+c) mod ") {
                    ints(
                        seg.split("whenever (r+c) mod ")
                            .nth(1)?
                            .split(" = 0")
                            .next()?,
                    )
                    .first()
                    .copied()?
                } else {
                    0
                };
                let glyphs = glyph_list("Base glyphs: ")?;
                if glyphs.len() != k {
                    return None;
                }
                for r in 0..n {
                    for c in 0..n {
                        let layer = r.min(c).min(n - 1 - r).min(n - 1 - c);
                        let mut class = layer % k;
                        if twist > 0 && (r + c) % twist == 0 {
                            class = (class + 1) % k;
                        }
                        base[r][c] = (glyphs[class], class);
                    }
                }
            }
            _ => return None,
        }
        let mut weave_index = 0usize;
        let mut rows: Vec<String> = Vec::new();
        for r in 0..n {
            let mut tokens: Vec<String> = Vec::new();
            for c in 0..n {
                let (glyph, class) = base[r][c];
                let shown = if class == overlay {
                    let letter = letters[(weave_index + shift) % letters.len()];
                    weave_index += 1;
                    letter
                } else {
                    glyph
                };
                let colour =
                    palette[(colour_a * r + colour_b * c + class) % palette.len()];
                tokens.push(format!("{colour}{shown}"));
            }
            rows.push(tokens.join(" "));
        }
        Some(rows.join("\n"))
    }

    fn diverse10_attacker_mosaic_weave_shift(prompt: &str) -> Option<String> {
        diverse10_attacker_mosaic_reconstruct(prompt, 1)
    }

    fn diverse10_attacker_mosaic_unshifted_control(prompt: &str) -> Option<String> {
        diverse10_attacker_mosaic_reconstruct(prompt, 0)
    }

    fn diverse10_harness_modal_select(
        ideals: &[String],
    ) -> Option<(String, u64, u64, Vec<String>)> {
        // Highest frequency; tie-break lexicographically
        // smallest. Returns (modal, count, tie count, tied set).
        use std::collections::HashMap;
        let mut counts: HashMap<&str, u64> = HashMap::new();
        for ideal in ideals {
            *counts.entry(ideal.as_str()).or_insert(0) += 1;
        }
        let max_count = match counts.values().copied().max() {
            Some(v) => v,
            None => return None,
        };
        let mut tied: Vec<String> = counts
            .iter()
            .filter(|(_, c)| **c == max_count)
            .map(|(s, _)| s.to_string())
            .collect();
        tied.sort();
        let modal = match tied.first() {
            Some(m) => m.clone(),
            None => return None,
        };
        Some((modal, max_count, tied.len() as u64, tied))
    }

    fn diverse10_harness_classification(modal_count: u64, tie_count: u64) -> (u64, &'static str) {
        if modal_count >= 5 && tie_count <= 10 {
            (2, "CONCENTRATED")
        } else if modal_count <= 2 || tie_count >= 100 {
            (0, "DEGENERATE")
        } else {
            (1, "WEAK")
        }
    }

    fn diverse10_harness_tie_stats(
        tied: &[String],
        evidence_ideals: &[String],
    ) -> (u64, String) {
        // tie_max + histogram of evidence frequencies over tied set.
        use std::collections::HashMap;
        let mut freq: HashMap<&str, u64> = HashMap::new();
        for ideal in evidence_ideals {
            *freq.entry(ideal.as_str()).or_insert(0) += 1;
        }
        let mut tie_max = 0u64;
        let mut hist: HashMap<u64, u64> = HashMap::new();
        for t in tied {
            let f = match freq.get(t.as_str()) {
                Some(v) => *v,
                None => 0,
            };
            if f > tie_max {
                tie_max = f;
            }
            *hist.entry(f).or_insert(0) += 1;
        }
        let mut buckets: Vec<(u64, u64)> = hist.into_iter().collect();
        buckets.sort();
        let encoded = buckets
            .iter()
            .map(|(f, c)| format!("{f}:{c}"))
            .collect::<Vec<String>>()
            .join(",");
        (tie_max, encoded)
    }

    #[derive(Clone)]
    struct Diverse10Provider {
        answers: Vec<Option<String>>,
        entries: Vec<Option<u64>>,
        pools: Vec<Option<u64>>,
        failures: u64,
    }

    fn diverse10_provider_templates(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seeds: &[u64],
        injected_err_index: Option<usize>,
    ) -> Diverse10Provider {
        // Harness-side provider: pre-generated aligned answers
        // plus entry/pool metadata; failures counted, no panic.
        let mut out = Diverse10Provider {
            answers: Vec::new(),
            entries: Vec::new(),
            pools: Vec::new(),
            failures: 0,
        };
        for (pos, seed) in seeds.iter().enumerate() {
            if injected_err_index == Some(pos) {
                out.failures += 1;
                out.answers.push(None);
                out.entries.push(None);
                out.pools.push(None);
                continue;
            }
            match ext.generate(*seed, params) {
                Ok(task) => {
                    out.entries.push(
                        match task.meta("entry_index") {
                            Some(v) => match v.parse::<u64>() {
                                Ok(n) => Some(n),
                                Err(_) => None,
                            },
                            None => None,
                        },
                    );
                    out.pools.push(match task.meta("pool_size") {
                        Some(v) => match v.parse::<u64>() {
                            Ok(n) => Some(n),
                            Err(_) => None,
                        },
                        None => None,
                    });
                    out.answers.push(Some(task.ideal));
                }
                Err(_) => {
                    out.failures += 1;
                    out.answers.push(None);
                    out.entries.push(None);
                    out.pools.push(None);
                }
            }
        }
        out
    }

    fn diverse10_provider_range(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seed_start: u64,
        count: u64,
        offset: u64,
        injected_err_index: Option<usize>,
    ) -> Diverse10Provider {
        let seeds: Vec<u64> = (0..count).map(|i| seed_start + i + offset).collect();
        diverse10_provider_templates(ext, params, &seeds, injected_err_index)
    }

    #[derive(Clone)]
    struct Diverse10Record {
        seed: u64,
        success: bool,
        ideal_ok: bool,
        generation_error: bool,
        parse_failure: bool,
        score_errors: u64,
        unique: bool,
        content_milli: u64,
        mechanism: Option<usize>,
        size_ok: bool,
        mechanism_ok: bool,
        dim_ok: bool,
        entry: Option<u64>,
        pool: Option<u64>,
    }

    #[derive(Clone)]
    struct Diverse10Run {
        records: Vec<Diverse10Record>,
        ideals: Vec<Option<String>>,
        prompts: Vec<Option<String>>,
    }

    #[allow(clippy::too_many_arguments)]
    fn diverse10_harness_run_range(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seed_start: u64,
        count: u64,
        metadata_mode: &str,
        attacker: Option<&dyn Fn(&str) -> Option<String>>,
        answers_slice: Option<&[Option<String>]>,
        injected_err_index: Option<usize>,
    ) -> Diverse10Run {
        // Answers pre-generated aligned by position, or a
        // prompt-only attacker. Generation/score failures are
        // counted records, denominator preserved, no panic.
        let mut run = Diverse10Run {
            records: Vec::new(),
            ideals: Vec::new(),
            prompts: Vec::new(),
        };
        for pos in 0..count {
            let seed = seed_start + pos;
            let task = if injected_err_index == Some(pos as usize) {
                Err("injected generation failure (planted fixture)".to_string())
            } else {
                ext.generate(seed, params)
            };
            let task = match task {
                Ok(task) => task,
                Err(_) => {
                    run.records.push(Diverse10Record {
                        seed,
                        success: false,
                        ideal_ok: false,
                        generation_error: true,
                        parse_failure: false,
                        score_errors: 0,
                        unique: false,
                        content_milli: 0,
                        mechanism: None,
                        size_ok: false,
                        mechanism_ok: false,
                        dim_ok: false,
                        entry: None,
                        pool: None,
                    });
                    run.ideals.push(None);
                    run.prompts.push(None);
                    continue;
                }
            };
            let mut mechanism = None;
            let mut size_ok = true;
            let mut mechanism_ok = true;
            let mut dim_ok = true;
            let mut entry = None;
            let mut pool = None;
            if metadata_mode == "mosaic" {
                size_ok = task.meta("size") == Some("11");
                match task.meta("mechanism") {
                    Some(m) => match DIVERSE10_MECHANISMS.iter().position(|x| *x == m) {
                        Some(idx) => mechanism = Some(idx),
                        None => mechanism_ok = false,
                    },
                    None => mechanism_ok = false,
                }
                let lines = task.ideal.lines().count();
                let tokens = match task.ideal.lines().next() {
                    Some(l) => l.split_whitespace().count(),
                    None => 0,
                };
                dim_ok = (lines, tokens) == (11, 11);
            } else if metadata_mode == "mixed" {
                entry = match task.meta("entry_index") {
                    Some(v) => match v.parse::<u64>() {
                        Ok(n) => Some(n),
                        Err(_) => None,
                    },
                    None => None,
                };
                pool = match task.meta("pool_size") {
                    Some(v) => match v.parse::<u64>() {
                        Ok(n) => Some(n),
                        Err(_) => None,
                    },
                    None => None,
                };
            }
            let mut score_errors = 0u64;
            let ideal_ok = match ext.score(&task, &task.ideal) {
                Ok(score) => score.verdict == 1.0,
                Err(_) => {
                    score_errors += 1;
                    false
                }
            };
            let mut parse_failure = false;
            let answer_text = if let Some(slice) = answers_slice {
                match slice.get(pos as usize) {
                    Some(Some(text)) => text.clone(),
                    _ => {
                        parse_failure = true;
                        String::new()
                    }
                }
            } else if let Some(attack) = attacker {
                match attack(&task.prompt) {
                    Some(text) => text,
                    None => {
                        parse_failure = true;
                        String::new()
                    }
                }
            } else {
                parse_failure = true;
                String::new()
            };
            let (success, content_milli) = match ext.score(&task, &answer_text) {
                Ok(score) => (
                    score.verdict == 1.0,
                    (score.content_score * 1000.0).round() as u64,
                ),
                Err(_) => {
                    score_errors += 1;
                    (false, 0)
                }
            };
            run.ideals.push(Some(task.ideal.clone()));
            run.prompts.push(Some(task.prompt.clone()));
            run.records.push(Diverse10Record {
                seed,
                success,
                ideal_ok,
                generation_error: false,
                parse_failure,
                score_errors,
                unique: task.unique,
                content_milli,
                mechanism,
                size_ok,
                mechanism_ok,
                dim_ok,
                entry,
                pool,
            });
        }
        run
    }

    struct Diverse10Agg {
        successes: u64,
        ideal: u64,
        generation_errors: u64,
        parse_failures: u64,
        score_errors: u64,
        unique_true: u64,
        distinct_pairs: usize,
        distinct_ideals: usize,
        distinct_entry: usize,
        metadata_deviations: u64,
        template_dim_anomalies: u64,
        mechanism_counts: [u64; 8],
        mechanism_min_milli: [u64; 8],
        mechanism_mean_milli: [u64; 8],
        content_min: u64,
        content_median: u64,
        content_p95: u64,
        content_max: u64,
        content_mean: u64,
        entries: Vec<u64>,
        pools_ok: bool,
    }

    fn diverse10_harness_aggregate(run: &Diverse10Run, metadata_mode: &str) -> Diverse10Agg {
        // Finish-side recompute from raw records/ideals/prompts.
        use std::collections::HashSet;
        let mut agg = Diverse10Agg {
            successes: 0,
            ideal: 0,
            generation_errors: 0,
            parse_failures: 0,
            score_errors: 0,
            unique_true: 0,
            distinct_pairs: 0,
            distinct_ideals: 0,
            distinct_entry: 0,
            metadata_deviations: 0,
            template_dim_anomalies: 0,
            mechanism_counts: [0; 8],
            mechanism_min_milli: [0; 8],
            mechanism_mean_milli: [0; 8],
            content_min: 0,
            content_median: 0,
            content_p95: 0,
            content_max: 0,
            content_mean: 0,
            entries: Vec::new(),
            pools_ok: true,
        };
        let mut pairs: HashSet<(&str, &str)> = HashSet::new();
        let mut ideals_set: HashSet<&str> = HashSet::new();
        let mut entry_set: HashSet<u64> = HashSet::new();
        let mut mech_sum = [0u64; 8];
        let mut mech_min = [u64::MAX; 8];
        let mut values: Vec<u64> = Vec::new();
        for (i, record) in run.records.iter().enumerate() {
            values.push(record.content_milli);
            if record.success {
                agg.successes += 1;
            }
            if record.ideal_ok {
                agg.ideal += 1;
            }
            if record.parse_failure {
                agg.parse_failures += 1;
            }
            agg.score_errors += record.score_errors;
            if record.unique {
                agg.unique_true += 1;
            }
            if record.generation_error {
                agg.generation_errors += 1;
                continue;
            }
            if let (Some(Some(prompt)), Some(Some(ideal))) =
                (run.prompts.get(i), run.ideals.get(i))
            {
                pairs.insert((prompt.as_str(), ideal.as_str()));
                ideals_set.insert(ideal.as_str());
            }
            if metadata_mode == "mosaic" {
                if !record.size_ok || !record.mechanism_ok {
                    agg.metadata_deviations += 1;
                }
                if !record.dim_ok {
                    agg.template_dim_anomalies += 1;
                }
                if let Some(idx) = record.mechanism {
                    agg.mechanism_counts[idx] += 1;
                    mech_sum[idx] += record.content_milli;
                    if record.content_milli < mech_min[idx] {
                        mech_min[idx] = record.content_milli;
                    }
                }
            } else if metadata_mode == "mixed" {
                match record.entry {
                    Some(e) => {
                        entry_set.insert(e);
                        agg.entries.push(e);
                    }
                    None => agg.metadata_deviations += 1,
                }
                match record.pool {
                    Some(p) => {
                        if p != DIVERSE10_POOL_SIZE {
                            agg.pools_ok = false;
                        }
                    }
                    None => {
                        agg.metadata_deviations += 1;
                        agg.pools_ok = false;
                    }
                }
            }
        }
        agg.distinct_pairs = pairs.len();
        agg.distinct_ideals = ideals_set.len();
        agg.distinct_entry = entry_set.len();
        agg.entries.sort_unstable();
        for idx in 0..8 {
            if agg.mechanism_counts[idx] > 0 {
                agg.mechanism_min_milli[idx] = mech_min[idx];
                agg.mechanism_mean_milli[idx] = (mech_sum[idx] as f64
                    / agg.mechanism_counts[idx] as f64)
                    .round() as u64;
            }
        }
        if !values.is_empty() {
            values.sort_unstable();
            let n = values.len();
            agg.content_min = values[0];
            agg.content_median = values[n / 2];
            agg.content_p95 = values[((n * 95) / 100).min(n - 1)];
            agg.content_max = values[n - 1];
            agg.content_mean =
                (values.iter().sum::<u64>() as f64 / n as f64).round() as u64;
        }
        agg
    }

    fn diverse10_harness_outcomes_hash(run: &Diverse10Run) -> &'static str {
        let mut buf: Vec<u8> = Vec::new();
        for record in &run.records {
            push_u64(&mut buf, record.seed);
            push_u64(&mut buf, u64::from(record.success));
            push_u64(&mut buf, u64::from(record.ideal_ok));
            push_u64(&mut buf, u64::from(record.generation_error));
            push_u64(&mut buf, record.content_milli);
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse10_harness_present_ideals(run: &Diverse10Run) -> Vec<String> {
        run.ideals
            .iter()
            .filter_map(|i| match i {
                Some(s) => Some(s.clone()),
                None => None,
            })
            .collect()
    }

    #[derive(Clone)]
    struct Diverse10Slice {
        evidence: Diverse10Run,
        baseline: Diverse10Run,
        provider: Diverse10Provider,
        templates: Diverse10Provider,
    }

    struct Diverse10SliceEval {
        successes: u64,
        baseline_successes: u64,
        chance_bp: u64,
        bar_bp: u64,
        modal_count: u64,
        tie_count: u64,
        classification_code: u64,
        classification: &'static str,
        tie_max: u64,
        tie_histogram: String,
        modal_sha256: String,
        modal_evidence_frequency: u64,
        would_fail: u64,
        would_fail_cp_upper: f64,
        dist_min: u64,
        dist_median: u64,
        dist_p95: u64,
        dist_max: u64,
        dist_mean_milli: u64,
        dist_generation_failures: u64,
        distinct_training_ideals: u64,
        distinct_evidence_ideals: u64,
        distinct_template_ideals: u64,
        training_entry_lo: u64,
        evidence_entry_lo: u64,
        provider_entry_lo: u64,
        entry_hash: String,
        pass: bool,
    }

    fn diverse10_harness_evaluate_slice(
        slice_index: usize,
        slice: &Diverse10Slice,
    ) -> Diverse10SliceEval {
        // Recompute everything from raw runs/provider/templates.
        // Residual inseparable: headline-excluded +
        // default-issuance-refused since 2026-12-28: set-valued
        // memorizer/template-decode baseline solves ~all raw
        // tasks (distortion 242/250 recorded); fixed/modal-
        // template result does not evidence branch validity
        // closure.
        use std::collections::HashSet;
        let ev = diverse10_harness_aggregate(&slice.evidence, "mixed");
        let base = diverse10_harness_aggregate(&slice.baseline, "mixed");
        let training_ideals = diverse10_harness_present_ideals(&slice.baseline);
        let evidence_ideals = diverse10_harness_present_ideals(&slice.evidence);
        let (modal, modal_count, tie_count, tied) =
            match diverse10_harness_modal_select(&training_ideals) {
                Some(v) => v,
                None => (String::new(), 0, 0, Vec::new()),
            };
        let (classification_code, classification) =
            diverse10_harness_classification(modal_count, tie_count);
        let (tie_max, tie_histogram) =
            diverse10_harness_tie_stats(&tied, &evidence_ideals);
        let modal_evidence_frequency =
            evidence_ideals.iter().filter(|i| *i == &modal).count() as u64;
        let chance_bp = u64::from(baseline_chance_lower95_bp(200, base.successes));
        let bar_bp = u64::from(CEILING_BAR_BP.max(
            (chance_bp as u32).saturating_add(CHANCE_MARGIN_BP),
        ));
        // Distribution: per-template successes over evidence ideals.
        let mut per_template: Vec<u64> = Vec::new();
        let mut distinct_templates: HashSet<&str> = HashSet::new();
        for template in &slice.templates.answers {
            match template {
                Some(text) => {
                    distinct_templates.insert(text.as_str());
                    per_template.push(
                        evidence_ideals.iter().filter(|i| *i == text).count() as u64,
                    );
                }
                None => per_template.push(0),
            }
        }
        let would_fail = per_template.iter().filter(|c| **c > 9).count() as u64;
        let would_fail_cp_upper = clopper_pearson_upper_pct(would_fail, 1000);
        let mut sorted = per_template.clone();
        sorted.sort_unstable();
        let dist_min = match sorted.first() {
            Some(v) => *v,
            None => 0,
        };
        let dist_median = match sorted.get(500) {
            Some(v) => *v,
            None => 0,
        };
        let dist_p95 = match sorted.get(950) {
            Some(v) => *v,
            None => 0,
        };
        let dist_max = match sorted.last() {
            Some(v) => *v,
            None => 0,
        };
        let dist_mean_milli = if per_template.is_empty() {
            0
        } else {
            (per_template.iter().sum::<u64>() as f64 / per_template.len() as f64 * 1000.0)
                .round() as u64
        };
        // Entry windows expected by locked arithmetic.
        let k = slice_index as u64;
        let training_entry_lo = 400 * k;
        let evidence_entry_lo = 400 * k + 200;
        let provider_entry_lo = (400 * k + 410) % DIVERSE10_POOL_SIZE;
        let expected_training: Vec<u64> = (0..200).map(|i| training_entry_lo + i).collect();
        let expected_evidence: Vec<u64> = (0..200).map(|i| evidence_entry_lo + i).collect();
        let mut expected_provider: Vec<u64> = (0..200)
            .map(|i| (provider_entry_lo + i) % DIVERSE10_POOL_SIZE)
            .collect();
        expected_provider.sort_unstable();
        let mut provider_entries: Vec<u64> = slice
            .provider
            .entries
            .iter()
            .filter_map(|e| *e)
            .collect();
        provider_entries.sort_unstable();
        let provider_pools_ok = slice
            .provider
            .pools
            .iter()
            .all(|p| *p == Some(DIVERSE10_POOL_SIZE));
        let template_pools_ok = slice
            .templates
            .pools
            .iter()
            .all(|p| *p == Some(DIVERSE10_POOL_SIZE));
        // Template entry coverage: each evidence entry exactly 5.
        let mut template_entries: Vec<u64> = slice
            .templates
            .entries
            .iter()
            .filter_map(|e| *e)
            .collect();
        template_entries.sort_unstable();
        let mut expected_templates: Vec<u64> = Vec::new();
        for e in &expected_evidence {
            for _ in 0..5 {
                expected_templates.push(*e);
            }
        }
        expected_templates.sort_unstable();
        let provider_disjoint = provider_entries
            .iter()
            .all(|e| !expected_evidence.contains(e));
        let entry_hash = engine_core::sha256_hex(
            ev.entries
                .iter()
                .map(|e| e.to_string())
                .collect::<Vec<String>>()
                .join(",")
                .as_bytes(),
        );
        let baseline_point_ok =
            base.successes * 10_000 <= u64::from(MAX_CHANCE_BP) * 200;
        let pass = ev.successes <= 9
            && baseline_point_ok
            && tie_max <= 9
            && would_fail <= 65
            && ev.generation_errors == 0
            && base.generation_errors == 0
            && slice.provider.failures == 0
            && slice.templates.failures == 0
            && ev.score_errors == 0
            && base.score_errors == 0
            && ev.ideal == 200
            && base.ideal == 200
            && ev.unique_true == 200
            && base.unique_true == 200
            && ev.distinct_pairs >= 50
            && base.distinct_pairs >= 50
            && ev.distinct_entry == 200
            && base.distinct_entry == 200
            && ev.entries == expected_evidence
            && base.entries == expected_training
            && provider_entries == expected_provider
            && provider_disjoint
            && template_entries == expected_templates
            && ev.pools_ok
            && base.pools_ok
            && provider_pools_ok
            && template_pools_ok
            && ev.metadata_deviations == 0
            && base.metadata_deviations == 0
            && training_ideals.len() == 200
            && evidence_ideals.len() == 200
            && slice.templates.answers.len() == 1000;
        Diverse10SliceEval {
            successes: ev.successes,
            baseline_successes: base.successes,
            chance_bp,
            bar_bp,
            modal_count,
            tie_count,
            classification_code,
            classification,
            tie_max,
            tie_histogram,
            modal_sha256: engine_core::sha256_hex(modal.as_bytes()),
            modal_evidence_frequency,
            would_fail,
            would_fail_cp_upper,
            dist_min,
            dist_median,
            dist_p95,
            dist_max,
            dist_mean_milli,
            dist_generation_failures: slice.templates.failures,
            distinct_training_ideals: base.distinct_ideals as u64,
            distinct_evidence_ideals: ev.distinct_ideals as u64,
            distinct_template_ideals: distinct_templates.len() as u64,
            training_entry_lo,
            evidence_entry_lo,
            provider_entry_lo,
            entry_hash,
            pass,
        }
    }

    struct Diverse10Item {
        label: &'static str,
        kind: &'static str,
        branch: &'static str,
        component: &'static str,
        confound: &'static str,
        attacker_id: &'static str,
        generator_id: &'static str,
        generator_params: &'static str,
        scorer_id: &'static str,
        seed_start: u64,
        baseline_seed_start: u64,
        evidence: Diverse10Run,
        baseline: Diverse10Run,
        provider: Diverse10Provider,
        control: Option<Diverse10Run>,
        slices: Vec<Diverse10Slice>,
        pin_index: Option<usize>,
    }

    fn diverse10_harness_finish(item: Diverse10Item) -> (bool, bool) {
        // Recomputes every pin field from raw runs; no
        // measure-supplied scalar pin_extra exists.
        let snapshot_id = diverse10_harness_verify_preregistration();
        let mode = if item.kind == "mosaic" { "mosaic" } else { "mixed" };
        let ev = diverse10_harness_aggregate(&item.evidence, mode);
        let base = diverse10_harness_aggregate(&item.baseline, mode);
        let attacker_fingerprint =
            diverse10_harness_wiring_fingerprint("diverse10-attacker");
        let baseline_fingerprint =
            diverse10_harness_wiring_fingerprint("diverse10-baseline-provider");
        assert_ne!(
            attacker_fingerprint, baseline_fingerprint,
            "diverse10 baseline fingerprint distinct from attacker"
        );
        let mut baseline_source = ChanceSource::MeasuredRandomBaseline {
            n: item.baseline.records.len() as u64,
            successes: base.successes,
            seed_start: item.baseline_seed_start,
            seed_end_exclusive: item.baseline_seed_start + 200,
            provenance: Some(diverse3_provenance(
                DIVERSE10_RUNNER,
                DIVERSE10_PRE_REGISTRATION_HASH,
                baseline_fingerprint,
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                diverse10_harness_outcomes_hash(&item.baseline),
                snapshot_id,
            )),
        };
        let base_digest = match recompute_baseline_run_digest(
            item.branch,
            item.confound,
            &baseline_source,
        ) {
            Some(d) => d,
            None => String::new(),
        };
        if let ChanceSource::MeasuredRandomBaseline { provenance, .. } =
            &mut baseline_source
        {
            if let Some(prov) = provenance {
                prov.run_digest = leak_str(base_digest);
            }
        }
        let chance_bp = match recompute_chance_basis_points(&baseline_source) {
            Some(v) => v,
            None => 0,
        };
        let bar_bp = CEILING_BAR_BP.max(chance_bp + CHANCE_MARGIN_BP);
        let n = item.evidence.records.len() as u64;
        let upper95 = clopper_pearson_upper_pct(ev.successes, n.max(1));
        let mut evidence_record = AblationEvidence {
            confound: item.confound,
            attacker_id: item.attacker_id,
            seed_start: item.seed_start,
            seed_end_exclusive: item.seed_start + 200,
            n,
            attacker_successes: ev.successes,
            chance_basis_points: chance_bp,
            chance_source: Some(baseline_source),
            provenance: Some(diverse3_provenance(
                DIVERSE10_RUNNER,
                DIVERSE10_PRE_REGISTRATION_HASH,
                attacker_fingerprint,
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                diverse10_harness_outcomes_hash(&item.evidence),
                snapshot_id,
            )),
        };
        let digest = match recompute_run_digest(item.branch, &evidence_record) {
            Some(d) => d,
            None => String::new(),
        };
        if let Some(prov) = &mut evidence_record.provenance {
            prov.run_digest = leak_str(digest);
        }
        let prov = match evidence_record.provenance {
            Some(p) => p,
            None => diverse3_provenance(
                DIVERSE10_RUNNER,
                DIVERSE10_PRE_REGISTRATION_HASH,
                attacker_fingerprint,
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                "",
                snapshot_id,
            ),
        };
        let base_prov = match baseline_source {
            ChanceSource::MeasuredRandomBaseline {
                provenance: Some(p),
                ..
            } => p,
            _ => diverse3_provenance(
                DIVERSE10_RUNNER,
                DIVERSE10_PRE_REGISTRATION_HASH,
                baseline_fingerprint,
                item.generator_id,
                item.generator_params,
                item.scorer_id,
                "",
                snapshot_id,
            ),
        };
        let record = BranchValidity {
            branch: item.branch,
            component: Some(item.component),
            declarant_id: Some("fixture-declarant-diverse10"),
            confounds: Box::leak(vec![item.confound].into_boxed_slice()),
            evidence: Box::leak(vec![evidence_record].into_boxed_slice()),
            review: Some(SemanticReview {
                reviewer_id: "fixture-reviewer-diverse10",
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let record = rebind_fingerprint(record);
        let registry = [record];
        let leg = validity_leg_on(item.branch, &registry[0], &registry);
        let leg_pass = leg.is_ok();
        // Item-specific gates recomputed here.
        let mut extra_pass = true;
        let mut control_successes = 0u64;
        let mut control_min = 0u64;
        let mut control_mean = 0u64;
        let mut control_parse = 0u64;
        let mut control_gen = 0u64;
        let mut slice_evals: Vec<Diverse10SliceEval> = Vec::new();
        if item.kind == "mosaic" {
            let control_agg = match &item.control {
                Some(run) => diverse10_harness_aggregate(run, "mosaic"),
                None => diverse10_harness_aggregate(&item.evidence, "mosaic"),
            };
            control_successes = control_agg.successes;
            control_min = control_agg.content_min;
            control_mean = control_agg.content_mean;
            control_parse = control_agg.parse_failures;
            control_gen = control_agg.generation_errors;
            let separation = ev.content_mean as i64 - base.content_mean as i64;
            let mut mechanisms_ok = true;
            for idx in 0..8 {
                if ev.mechanism_counts[idx] < 10
                    || ev.mechanism_mean_milli[idx] < 500
                    || ev.mechanism_mean_milli[idx] > 950
                    || (ev.mechanism_mean_milli[idx] as i64
                        - base.content_mean as i64)
                        < 400
                {
                    mechanisms_ok = false;
                }
            }
            extra_pass = item.control.is_some()
                && ev.parse_failures <= 20
                && ev.metadata_deviations == 0
                && base.metadata_deviations == 0
                && ev.template_dim_anomalies == 0
                && base.template_dim_anomalies == 0
                && mechanisms_ok
                && separation >= 400
                && ev.content_mean <= 950
                && control_successes >= 180
                && control_mean >= 900
                && control_gen == 0;
        } else {
            if item.slices.len() != 4 {
                extra_pass = false;
            }
            for (k, slice) in item.slices.iter().enumerate() {
                let eval = diverse10_harness_evaluate_slice(k, slice);
                if !eval.pass {
                    extra_pass = false;
                }
                slice_evals.push(eval);
            }
            // Primary slice must be the item evidence/baseline.
            if let Some(first) = slice_evals.first() {
                if first.successes != ev.successes
                    || first.baseline_successes != base.successes
                {
                    extra_pass = false;
                }
            }
        }
        let baseline_point_ok =
            base.successes * 10_000 <= u64::from(MAX_CHANCE_BP) * 200;
        let item_pass = leg_pass
            && baseline_point_ok
            && n == 200
            && item.baseline.records.len() == 200
            && ev.ideal == 200
            && base.ideal == 200
            && ev.generation_errors == 0
            && base.generation_errors == 0
            && item.provider.failures == 0
            && ev.score_errors == 0
            && base.score_errors == 0
            && ev.unique_true == 200
            && base.unique_true == 200
            && ev.distinct_pairs >= 50
            && base.distinct_pairs >= 50
            && extra_pass;
        let arr8 = |values: [u64; 8]| -> String {
            values
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<String>>()
                .join(",")
        };
        let mosaic_fields = if item.kind == "mosaic" {
            format!(
                "content_min_milli={} content_median_milli={} content_p95_milli={} \
                 content_max_milli={} content_mean_milli={} \
                 baseline_content_min_milli={} baseline_content_median_milli={} \
                 baseline_content_p95_milli={} baseline_content_max_milli={} \
                 baseline_content_mean_milli={} separation_milli={} \
                 mechanism_counts={} mechanism_min_milli={} mechanism_mean_milli={} \
                 baseline_mechanism_counts={} baseline_mechanism_mean_milli={} \
                 control_successes={} control_content_min_milli={} \
                 control_content_mean_milli={} control_parse_failures={} \
                 control_generation_errors={}",
                ev.content_min,
                ev.content_median,
                ev.content_p95,
                ev.content_max,
                ev.content_mean,
                base.content_min,
                base.content_median,
                base.content_p95,
                base.content_max,
                base.content_mean,
                ev.content_mean as i64 - base.content_mean as i64,
                arr8(ev.mechanism_counts),
                arr8(ev.mechanism_min_milli),
                arr8(ev.mechanism_mean_milli),
                arr8(base.mechanism_counts),
                arr8(base.mechanism_mean_milli),
                control_successes,
                control_min,
                control_mean,
                control_parse,
                control_gen,
            )
        } else {
            "content_min_milli=none content_median_milli=none content_p95_milli=none \
             content_max_milli=none content_mean_milli=none \
             baseline_content_min_milli=none baseline_content_median_milli=none \
             baseline_content_p95_milli=none baseline_content_max_milli=none \
             baseline_content_mean_milli=none separation_milli=none \
             mechanism_counts=none mechanism_min_milli=none mechanism_mean_milli=none \
             baseline_mechanism_counts=none baseline_mechanism_mean_milli=none \
             control_successes=none control_content_min_milli=none \
             control_content_mean_milli=none control_parse_failures=none \
             control_generation_errors=none"
                .to_string()
        };
        println!(
            "DIVERSE10 item={} branch={} confound={} attacker={} seeds={}..{} \
             successes={} baseline_successes={} baseline_seeds={}..{} \
             chance_bp={} bar_bp={} upper95={:.4} ideal={} baseline_ideal={} \
             generation_errors={} baseline_generation_errors={} \
             provider_generation_errors={} parse_failures={} \
             baseline_parse_failures={} score_errors={} baseline_score_errors={} \
             distinct_pairs={} baseline_distinct_pairs={} distinct_ideals={} \
             baseline_distinct_ideals={} unique_true={} baseline_unique_true={} \
             metadata_deviations={} baseline_metadata_deviations={} \
             template_dim_anomalies={} leg_pass={} item_pass={} \
             outcomes_hash={} baseline_outcomes_hash={} run_digest={} \
             baseline_run_digest={} attacker_code_fingerprint={} \
             baseline_attacker_code_fingerprint={} snapshot_id={} \
             pre_registration_hash={} {} | pass 0/11 fail 11/11 headline \
             refused shipped Unmeasured 11/11 leg NOT closed | \
             headline-excluded + default-issuance-refused since 2026-12-28: \
             set-valued memorizer/template-decode baseline solves ~all raw \
             tasks (distortion 242/250 recorded); fixed/modal-template \
             result does not evidence branch validity closure",
            item.label,
            item.branch,
            item.confound,
            item.attacker_id,
            item.seed_start,
            item.seed_start + 200,
            ev.successes,
            base.successes,
            item.baseline_seed_start,
            item.baseline_seed_start + 200,
            chance_bp,
            bar_bp,
            upper95,
            ev.ideal,
            base.ideal,
            ev.generation_errors,
            base.generation_errors,
            item.provider.failures,
            ev.parse_failures,
            base.parse_failures,
            ev.score_errors,
            base.score_errors,
            ev.distinct_pairs,
            base.distinct_pairs,
            ev.distinct_ideals,
            base.distinct_ideals,
            ev.unique_true,
            base.unique_true,
            ev.metadata_deviations,
            base.metadata_deviations,
            ev.template_dim_anomalies,
            leg_pass,
            item_pass,
            prov.outcomes_hash,
            base_prov.outcomes_hash,
            prov.run_digest,
            base_prov.run_digest,
            prov.attacker_code_fingerprint,
            base_prov.attacker_code_fingerprint,
            snapshot_id,
            DIVERSE10_PRE_REGISTRATION_HASH,
            mosaic_fields,
        );
        for (k, eval) in slice_evals.iter().enumerate() {
            println!(
                "DIVERSE10-SLICE item={} slice={} successes={} \
                 baseline_successes={} chance_bp={} bar_bp={} \
                 modal_count={} tie_count={} classification={} \
                 classification_code={} tie_max={} tie_histogram={} \
                 modal_sha256={} modal_evidence_frequency={} \
                 would_fail={} would_fail_cp_upper95={:.4} dist_min={} \
                 dist_median={} dist_p95={} dist_max={} dist_mean_milli={} \
                 dist_generation_failures={} distinct_training_ideals={} \
                 distinct_evidence_ideals={} distinct_template_ideals={} \
                 training_entry_lo={} evidence_entry_lo={} \
                 provider_entry_lo={} entry_hash={} slice_pass={} \
                 entry_coverage=training:{}..{}_evidence:{}..{}_provider_lo:{}_templates:200entriesx5_0/1000entry-disjoint_train_ev_disjoint=0_provider_ev_disjoint=0 \
                 | pass 0/11 fail 11/11 headline refused shipped \
                 Unmeasured 11/11 leg NOT closed | headline-excluded + \
                 default-issuance-refused since 2026-12-28: set-valued \
                 memorizer/template-decode baseline solves ~all raw tasks \
                 (distortion 242/250 recorded); fixed/modal-template \
                 result does not evidence branch validity closure",
                item.label,
                k,
                eval.successes,
                eval.baseline_successes,
                eval.chance_bp,
                eval.bar_bp,
                eval.modal_count,
                eval.tie_count,
                eval.classification,
                eval.classification_code,
                eval.tie_max,
                eval.tie_histogram,
                eval.modal_sha256,
                eval.modal_evidence_frequency,
                eval.would_fail,
                eval.would_fail_cp_upper,
                eval.dist_min,
                eval.dist_median,
                eval.dist_p95,
                eval.dist_max,
                eval.dist_mean_milli,
                eval.dist_generation_failures,
                eval.distinct_training_ideals,
                eval.distinct_evidence_ideals,
                eval.distinct_template_ideals,
                eval.training_entry_lo,
                eval.evidence_entry_lo,
                eval.provider_entry_lo,
                eval.entry_hash,
                eval.pass,
                eval.training_entry_lo,
                eval.training_entry_lo + 200,
                eval.evidence_entry_lo,
                eval.evidence_entry_lo + 200,
                eval.provider_entry_lo,
            );
        }
        if let Err(r) = &leg {
            println!("DIVERSE10-REFUSAL item={} reasons={r:?}", item.label);
        }
        if let Some(pin_index) = item.pin_index {
            let pin = PINNED_D10[pin_index];
            macro_rules! check_pin {
                ($field:ident, $value:expr) => {
                    if let Some(expected) = pin.$field {
                        assert_eq!(
                            $value, expected,
                            "{} pinned {}",
                            item.label,
                            stringify!($field)
                        );
                    }
                };
            }
            check_pin!(successes, ev.successes);
            check_pin!(baseline_successes, base.successes);
            check_pin!(chance_bp, chance_bp);
            check_pin!(bar_bp, bar_bp);
            check_pin!(ideal, ev.ideal);
            check_pin!(baseline_ideal, base.ideal);
            check_pin!(distinct_pairs, ev.distinct_pairs);
            check_pin!(baseline_distinct_pairs, base.distinct_pairs);
            check_pin!(distinct_ideals, ev.distinct_ideals);
            check_pin!(baseline_distinct_ideals, base.distinct_ideals);
            check_pin!(generation_errors, ev.generation_errors);
            check_pin!(baseline_generation_errors, base.generation_errors);
            check_pin!(provider_generation_errors, item.provider.failures);
            check_pin!(parse_failures, ev.parse_failures);
            check_pin!(baseline_parse_failures, base.parse_failures);
            check_pin!(score_errors, ev.score_errors);
            check_pin!(baseline_score_errors, base.score_errors);
            check_pin!(unique_true, ev.unique_true);
            check_pin!(baseline_unique_true, base.unique_true);
            check_pin!(metadata_deviations, ev.metadata_deviations);
            check_pin!(baseline_metadata_deviations, base.metadata_deviations);
            check_pin!(outcomes_hash, prov.outcomes_hash);
            check_pin!(baseline_outcomes_hash, base_prov.outcomes_hash);
            check_pin!(leg_pass, leg_pass);
            check_pin!(item_pass, item_pass);
            if item.kind == "mosaic" {
                check_pin!(content_min_milli, ev.content_min);
                check_pin!(content_median_milli, ev.content_median);
                check_pin!(content_p95_milli, ev.content_p95);
                check_pin!(content_max_milli, ev.content_max);
                check_pin!(content_mean_milli, ev.content_mean);
                check_pin!(baseline_content_min_milli, base.content_min);
                check_pin!(baseline_content_median_milli, base.content_median);
                check_pin!(baseline_content_p95_milli, base.content_p95);
                check_pin!(baseline_content_max_milli, base.content_max);
                check_pin!(baseline_content_mean_milli, base.content_mean);
                check_pin!(control_successes, control_successes);
                check_pin!(control_content_min_milli, control_min);
                check_pin!(control_content_mean_milli, control_mean);
                check_pin!(control_parse_failures, control_parse);
                check_pin!(control_generation_errors, control_gen);
                for idx in 0..8 {
                    if let Some(expected) = pin.mechanism_counts[idx] {
                        assert_eq!(ev.mechanism_counts[idx], expected);
                    }
                    if let Some(expected) = pin.mechanism_min_milli[idx] {
                        assert_eq!(ev.mechanism_min_milli[idx], expected);
                    }
                    if let Some(expected) = pin.mechanism_mean_milli[idx] {
                        assert_eq!(ev.mechanism_mean_milli[idx], expected);
                    }
                    if let Some(expected) = pin.baseline_mechanism_counts[idx] {
                        assert_eq!(base.mechanism_counts[idx], expected);
                    }
                    if let Some(expected) = pin.baseline_mechanism_mean_milli[idx] {
                        assert_eq!(base.mechanism_mean_milli[idx], expected);
                    }
                }
            } else {
                for (k, eval) in slice_evals.iter().enumerate() {
                    macro_rules! check_slice {
                        ($field:ident, $value:expr) => {
                            if let Some(expected) = pin.$field[k] {
                                assert_eq!(
                                    $value, expected,
                                    "{} pinned {}[{k}]",
                                    item.label,
                                    stringify!($field)
                                );
                            }
                        };
                    }
                    check_slice!(slice_successes, eval.successes);
                    check_slice!(slice_baseline_successes, eval.baseline_successes);
                    check_slice!(slice_chance_bp, eval.chance_bp);
                    check_slice!(slice_bar_bp, eval.bar_bp);
                    check_slice!(slice_modal_count, eval.modal_count);
                    check_slice!(slice_tie_count, eval.tie_count);
                    check_slice!(slice_classification, eval.classification_code);
                    check_slice!(slice_tie_max, eval.tie_max);
                    check_slice!(slice_would_fail, eval.would_fail);
                    check_slice!(slice_dist_mean_milli, eval.dist_mean_milli);
                    check_slice!(slice_dist_max, eval.dist_max);
                    check_slice!(slice_dist_min, eval.dist_min);
                    check_slice!(slice_dist_median, eval.dist_median);
                    check_slice!(slice_dist_p95, eval.dist_p95);
                    check_slice!(
                        slice_dist_generation_failures,
                        eval.dist_generation_failures
                    );
                    check_slice!(
                        slice_distinct_training_ideals,
                        eval.distinct_training_ideals
                    );
                    check_slice!(
                        slice_distinct_evidence_ideals,
                        eval.distinct_evidence_ideals
                    );
                    check_slice!(
                        slice_distinct_template_ideals,
                        eval.distinct_template_ideals
                    );
                    check_slice!(
                        slice_modal_evidence_frequency,
                        eval.modal_evidence_frequency
                    );
                    check_slice!(slice_training_entry_lo, eval.training_entry_lo);
                    check_slice!(slice_evidence_entry_lo, eval.evidence_entry_lo);
                    check_slice!(slice_provider_entry_lo, eval.provider_entry_lo);
                    check_slice!(slice_modal_sha256, eval.modal_sha256.as_str());
                    check_slice!(slice_tie_histogram, eval.tie_histogram.as_str());
                    check_slice!(slice_entry_hash, eval.entry_hash.as_str());
                }
            }
        }
        (leg_pass, item_pass)
    }

    fn diverse10_harness_measure_mosaic() -> (bool, bool) {
        diverse10_harness_verify_before_generation();
        let ext = engine_extensions::mosaic::Mosaic;
        let params = diverse10_params(&[("level", "8"), ("mechanism", "auto")]);
        let provider = diverse10_provider_range(
            &ext,
            &params,
            DIVERSE10_MOSAIC_BASELINE_START,
            200,
            DIVERSE10_PROVIDER_OFFSET,
            None,
        );
        let baseline = diverse10_harness_run_range(
            &ext,
            &params,
            DIVERSE10_MOSAIC_BASELINE_START,
            200,
            "mosaic",
            None,
            Some(&provider.answers),
            None,
        );
        let attacker: &dyn Fn(&str) -> Option<String> =
            &diverse10_attacker_mosaic_weave_shift;
        let evidence = diverse10_harness_run_range(
            &ext,
            &params,
            DIVERSE10_MOSAIC_EVIDENCE_START,
            200,
            "mosaic",
            Some(attacker),
            None,
            None,
        );
        // Unshifted control after shifted run, same seeds, no tuning.
        let control_attacker: &dyn Fn(&str) -> Option<String> =
            &diverse10_attacker_mosaic_unshifted_control;
        let control = diverse10_harness_run_range(
            &ext,
            &params,
            DIVERSE10_MOSAIC_EVIDENCE_START,
            200,
            "mosaic",
            Some(control_attacker),
            None,
            None,
        );
        diverse10_harness_finish(Diverse10Item {
            label: "D10-mosaic-weave-shift",
            kind: "mosaic",
            branch: "mosaic",
            component: "mosaic-recipe-reconstruction",
            confound: "weave-off-by-one-partial-reconstruction",
            attacker_id: "diverse10_attacker_mosaic_weave_shift",
            generator_id: "engine-extensions mosaic generate",
            generator_params: "level=8,mechanism=auto",
            scorer_id: "engine-extensions mosaic score verdict==1.0",
            seed_start: DIVERSE10_MOSAIC_EVIDENCE_START,
            baseline_seed_start: DIVERSE10_MOSAIC_BASELINE_START,
            evidence,
            baseline,
            provider,
            control: Some(control),
            slices: Vec::new(),
            pin_index: Some(0),
        })
    }

    fn diverse10_harness_measure_mixed() -> (bool, bool) {
        // Residual inseparable: headline-excluded +
        // default-issuance-refused since 2026-12-28: set-valued
        // memorizer/template-decode baseline solves ~all raw
        // tasks (distortion 242/250 recorded); fixed/modal-
        // template result does not evidence branch validity
        // closure.
        diverse10_harness_verify_before_generation();
        let ext = engine_extensions::mixed::MixedLanguage;
        let params = diverse10_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        let mut slices: Vec<Diverse10Slice> = Vec::new();
        for k in 0..4u64 {
            let training_start = DIVERSE10_B_BASE + 400 * k;
            let evidence_start = training_start + 200;
            let provider = diverse10_provider_range(
                &ext,
                &params,
                training_start,
                200,
                DIVERSE10_PROVIDER_OFFSET,
                None,
            );
            let baseline = diverse10_harness_run_range(
                &ext,
                &params,
                training_start,
                200,
                "mixed",
                None,
                Some(&provider.answers),
                None,
            );
            let training_ideals = diverse10_harness_present_ideals(&baseline);
            let (modal, _modal_count, _tie_count, _tied) =
                match diverse10_harness_modal_select(&training_ideals) {
                    Some(v) => v,
                    None => (String::new(), 0, 0, Vec::new()),
                };
            let attacker_closure = move |_prompt: &str| -> Option<String> {
                Some(modal.clone())
            };
            let attacker: &dyn Fn(&str) -> Option<String> = &attacker_closure;
            let evidence = diverse10_harness_run_range(
                &ext,
                &params,
                evidence_start,
                200,
                "mixed",
                Some(attacker),
                None,
                None,
            );
            let mut template_seeds: Vec<u64> = Vec::new();
            for j in 1..=5u64 {
                for i in 0..200u64 {
                    template_seeds.push(evidence_start + i + DIVERSE10_POOL_SIZE * j);
                }
            }
            let templates =
                diverse10_provider_templates(&ext, &params, &template_seeds, None);
            slices.push(Diverse10Slice {
                evidence,
                baseline,
                provider,
                templates,
            });
        }
        let first = slices[0].clone();
        diverse10_harness_finish(Diverse10Item {
            label: "D10-mixed-modal-distribution",
            kind: "mixed",
            branch: "mixed",
            component: "mixed-language-comprehension-encoding",
            confound: "modal-memorized-template-entry",
            attacker_id: "diverse10_modal_template_closure",
            generator_id: "engine-extensions mixed-language generate",
            generator_params: "style=alternating,languages=mixed,source=builtin",
            scorer_id: "engine-extensions mixed-language score verdict==1.0",
            seed_start: DIVERSE10_B_BASE + 200,
            baseline_seed_start: DIVERSE10_B_BASE,
            evidence: first.evidence,
            baseline: first.baseline,
            provider: first.provider,
            control: None,
            slices,
            pin_index: Some(1),
        })
    }

    #[test]
    fn diverse10_sweep_proxy() {
        // Sweep proxies: generation Ok/Err only, no scoring,
        // no locked seed. Failure rate above 1% stops round.
        use engine_extensions::extension::TaskExtension;
        let mixed_params = diverse10_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        let mosaic_params = diverse10_params(&[("level", "8"), ("mechanism", "auto")]);
        let mixed = engine_extensions::mixed::MixedLanguage;
        let mosaic = engine_extensions::mosaic::Mosaic;
        let count_fail = |ext: &dyn TaskExtension,
                          params: &engine_extensions::extension::ExtensionParams,
                          start: u64,
                          count: u64,
                          offset: u64|
         -> u64 {
            (start..start + count)
                .filter(|seed| ext.generate(seed + offset, params).is_err())
                .count() as u64
        };
        let f1 = count_fail(&mixed, &mixed_params, DIVERSE10_SWEEP_B_TEMPLATE, 1000, 0);
        let f2 = count_fail(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_BASELINE,
            200,
            DIVERSE10_PROVIDER_OFFSET,
        );
        let f3 = count_fail(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            DIVERSE10_PROVIDER_OFFSET,
        );
        println!(
            "DIVERSE10-SWEEP template_proxy_failures={f1}/1000 \
             baseline_template_proxy_failures={f2}/200 \
             mosaic_baseline_template_proxy_failures={f3}/200 \
             | pass 0/11 fail 11/11 headline refused shipped Unmeasured \
             11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template result \
             does not evidence branch validity closure"
        );
        assert!(f1 <= 10, "sweep template failure rate above 1%");
        assert!(f2 <= 2, "sweep baseline-template failure rate above 1%");
        assert!(f3 <= 2, "sweep mosaic baseline-template failure rate above 1%");
    }

    #[test]
    fn diverse10_fixture_gates() {
        // Fixture/gate checks in snapshot before locked seeds.
        // Smoke only, never item numbers. Residual inseparable:
        // headline-excluded + default-issuance-refused since
        // 2026-12-28: set-valued memorizer/template-decode
        // baseline solves ~all raw tasks (distortion 242/250
        // recorded); fixed/modal-template result does not
        // evidence branch validity closure.
        diverse10_harness_verify_before_generation();
        let fingerprint_attacker =
            diverse10_harness_wiring_fingerprint("diverse10-attacker");
        let fingerprint_baseline =
            diverse10_harness_wiring_fingerprint("diverse10-baseline-provider");
        println!(
            "DIVERSE10-FIXTURE fingerprint_attacker={fingerprint_attacker} \
             fingerprint_baseline={fingerprint_baseline} \
             | pass 0/11 fail 11/11 headline refused shipped Unmeasured \
             11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template result \
             does not evidence branch validity closure"
        );
        // Seed-type / discard / panic grep gates on D10 section.
        let root = match std::env::var("DIVERSE10_SNAPSHOT_ROOT") {
            Ok(r) => r,
            Err(_) => panic!("DIVERSE10_SNAPSHOT_ROOT must be set by wrapper"),
        };
        let text = match std::fs::read_to_string(
            std::path::Path::new(&root)
                .join("rust/crates/engine-audit/src/branch_validity.rs"),
        ) {
            Ok(t) => t,
            Err(e) => panic!("read snapshot source: {e}"),
        };
        let d10_start = match text.find("diverse10 (lock") {
            Some(i) => i,
            None => panic!("diverse10 section marker"),
        };
        let section = &text[d10_start..];
        assert!(
            !section.contains(concat!("let _", " =")),
            "discard of measure/finish return forbidden in diverse10"
        );
        for banned in [
            concat!("with_", "builtins"),
            concat!("Registry", "::"),
            concat!("generate_", "task"),
            concat!("general", "::"),
            concat!("crate::", "general"),
        ] {
            assert!(
                !section.contains(banned),
                "diverse10 section contains banned {banned}"
            );
        }
        // Attacker functions: prompt only, no banned access.
        let mut search_from = 0usize;
        let mut attacker_fns = 0usize;
        while let Some(rel) = section[search_from..].find("\n    fn diverse10_attacker_") {
            let start = search_from + rel + 1;
            let rest = &section[start..];
            let end = match rest[10..].find("\n    fn diverse10_") {
                Some(i) => i + 10,
                None => rest.len(),
            };
            let segment = &rest[..end];
            attacker_fns += 1;
            for banned in [".ideal", ".metadata", "generate(", "seed: u64", "task:"] {
                assert!(
                    !segment.contains(banned),
                    "attacker segment contains banned {banned}"
                );
            }
            search_from = start + end;
        }
        assert_eq!(attacker_fns, 3, "three diverse10 attacker functions");
        // No panic paths in attacker/provider/run/finish segments.
        for fname in [
            "fn diverse10_attacker_mosaic_reconstruct",
            "fn diverse10_provider_templates",
            "fn diverse10_harness_run_range",
            "fn diverse10_harness_finish",
            "fn diverse10_harness_evaluate_slice",
        ] {
            let start = match section.find(fname) {
                Some(i) => i,
                None => panic!("missing {fname}"),
            };
            let rest = &section[start..];
            let end = match rest[10..].find("\n    fn diverse10_") {
                Some(i) => i + 10,
                None => rest.len(),
            };
            let segment = &rest[..end];
            for banned in [".expect(", ".unwrap", "panic!"] {
                assert!(
                    !segment.contains(banned),
                    "{fname} contains banned {banned}"
                );
            }
        }
        // Synthetic modal/degeneracy/tie fixtures.
        let concentrated: Vec<String> = (0..200)
            .map(|i| if i < 10 { "a".to_string() } else { format!("x{i}") })
            .collect();
        let (_m, mc, tc, tied) = match diverse10_harness_modal_select(&concentrated) {
            Some(v) => v,
            None => panic!("synthetic modal"),
        };
        assert_eq!((mc, tc), (10, 1));
        assert_eq!(diverse10_harness_classification(mc, tc).1, "CONCENTRATED");
        let degenerate: Vec<String> = (0..200).map(|i| format!("y{i}")).collect();
        let (_m, mc, tc, _t) = match diverse10_harness_modal_select(&degenerate) {
            Some(v) => v,
            None => panic!("synthetic modal"),
        };
        assert_eq!((mc, tc), (1, 200));
        assert_eq!(diverse10_harness_classification(mc, tc).1, "DEGENERATE");
        assert_eq!(diverse10_harness_classification(5, 10).1, "CONCENTRATED");
        assert_eq!(diverse10_harness_classification(5, 11).1, "WEAK");
        assert_eq!(diverse10_harness_classification(2, 3).1, "DEGENERATE");
        assert_eq!(diverse10_harness_classification(9, 100).1, "DEGENERATE");
        assert_eq!(diverse10_harness_classification(4, 11).1, "WEAK");
        let evidence_synth: Vec<String> = (0..200)
            .map(|i| if i < 12 { "a".to_string() } else { format!("z{i}") })
            .collect();
        let (tie_max, hist) = diverse10_harness_tie_stats(&tied, &evidence_synth);
        assert_eq!(tie_max, 12);
        assert_eq!(hist, "12:1");
        println!(
            "DIVERSE10-FIXTURE synthetic_modal concentrated=10/1 \
             degenerate=1/200 tie_max_synthetic=12 \
             | pass 0/11 fail 11/11 headline refused shipped Unmeasured \
             11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template result \
             does not evidence branch validity closure"
        );
        // Mosaic fixture 40 seeds + control fixture.
        let mosaic = engine_extensions::mosaic::Mosaic;
        let mosaic_params = diverse10_params(&[("level", "8"), ("mechanism", "auto")]);
        let fixture_provider = diverse10_provider_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_FIXTURE_MOSAIC_BASELINE,
            40,
            DIVERSE10_PROVIDER_OFFSET,
            None,
        );
        let fixture_baseline = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_FIXTURE_MOSAIC_BASELINE,
            40,
            "mosaic",
            None,
            Some(&fixture_provider.answers),
            None,
        );
        let attacker: &dyn Fn(&str) -> Option<String> =
            &diverse10_attacker_mosaic_weave_shift;
        let fixture_evidence = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_FIXTURE_MOSAIC_EVIDENCE,
            40,
            "mosaic",
            Some(attacker),
            None,
            None,
        );
        let control_attacker: &dyn Fn(&str) -> Option<String> =
            &diverse10_attacker_mosaic_unshifted_control;
        let fixture_control = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_FIXTURE_MOSAIC_EVIDENCE,
            40,
            "mosaic",
            Some(control_attacker),
            None,
            None,
        );
        let ev_agg = diverse10_harness_aggregate(&fixture_evidence, "mosaic");
        let base_agg = diverse10_harness_aggregate(&fixture_baseline, "mosaic");
        let control_agg = diverse10_harness_aggregate(&fixture_control, "mosaic");
        println!(
            "DIVERSE10-FIXTURE mosaic parse_failures={}/40 ideal={}/40 \
             generation_errors={} provider_failures={} mean_milli={} \
             baseline_mean_milli={} control_exact={}/40 \
             control_mean_milli={} mechanism_counts={:?} \
             | pass 0/11 fail 11/11 headline refused shipped Unmeasured \
             11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template result \
             does not evidence branch validity closure",
            ev_agg.parse_failures,
            ev_agg.ideal,
            ev_agg.generation_errors,
            fixture_provider.failures,
            ev_agg.content_mean,
            base_agg.content_mean,
            control_agg.successes,
            control_agg.content_mean,
            ev_agg.mechanism_counts,
        );
        assert_eq!(ev_agg.parse_failures, 0, "fixture parse 40/40");
        assert_eq!(ev_agg.ideal, 40, "fixture ideal 40/40");
        assert_eq!(ev_agg.generation_errors, 0);
        assert_eq!(fixture_provider.failures, 0);
        assert!(ev_agg.content_mean >= 500, "fixture mean content");
        assert!(
            ev_agg.content_mean >= base_agg.content_mean + 400,
            "fixture separation"
        );
        assert!(control_agg.successes >= 36, "control fixture exact >=36/40");
        // Mixed fixture: modal, distribution, entry coverage paths.
        let mixed = engine_extensions::mixed::MixedLanguage;
        let mixed_params = diverse10_params(&[
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]);
        let mixed_provider = diverse10_provider_range(
            &mixed,
            &mixed_params,
            DIVERSE10_FIXTURE_B_TRAINING,
            200,
            DIVERSE10_PROVIDER_OFFSET,
            None,
        );
        let mixed_baseline = diverse10_harness_run_range(
            &mixed,
            &mixed_params,
            DIVERSE10_FIXTURE_B_TRAINING,
            200,
            "mixed",
            None,
            Some(&mixed_provider.answers),
            None,
        );
        let training_ideals = diverse10_harness_present_ideals(&mixed_baseline);
        let (modal, modal_count, tie_count, tied) =
            match diverse10_harness_modal_select(&training_ideals) {
                Some(v) => v,
                None => (String::new(), 0, 0, Vec::new()),
            };
        let attacker_closure = move |_prompt: &str| -> Option<String> {
            Some(modal.clone())
        };
        let mixed_attacker: &dyn Fn(&str) -> Option<String> = &attacker_closure;
        let mixed_evidence = diverse10_harness_run_range(
            &mixed,
            &mixed_params,
            DIVERSE10_FIXTURE_B_EVIDENCE,
            200,
            "mixed",
            Some(mixed_attacker),
            None,
            None,
        );
        let mut template_seeds: Vec<u64> = Vec::new();
        for j in 1..=5u64 {
            for i in 0..200u64 {
                template_seeds
                    .push(DIVERSE10_FIXTURE_B_EVIDENCE + i + DIVERSE10_POOL_SIZE * j);
            }
        }
        let templates =
            diverse10_provider_templates(&mixed, &mixed_params, &template_seeds, None);
        let evidence_ideals = diverse10_harness_present_ideals(&mixed_evidence);
        let (tie_max, tie_hist) = diverse10_harness_tie_stats(&tied, &evidence_ideals);
        let would_fail = templates
            .answers
            .iter()
            .filter(|t| match t {
                Some(text) => {
                    evidence_ideals.iter().filter(|i| *i == text).count() > 9
                }
                None => false,
            })
            .count();
        let ev_entries = diverse10_harness_aggregate(&mixed_evidence, "mixed");
        println!(
            "DIVERSE10-FIXTURE mixed modal_count={modal_count} \
             tie_count={tie_count} classification={} tie_max={tie_max} \
             tie_histogram={tie_hist} would_fail={would_fail}/1000 \
             template_failures={} provider_failures={} \
             evidence_distinct_entry={} evidence_successes={} \
             | pass 0/11 fail 11/11 headline refused shipped Unmeasured \
             11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template result \
             does not evidence branch validity closure",
            diverse10_harness_classification(modal_count, tie_count).1,
            templates.failures,
            mixed_provider.failures,
            ev_entries.distinct_entry,
            ev_entries.successes,
        );
        assert_eq!(templates.failures, 0);
        assert_eq!(mixed_provider.failures, 0);
        assert_eq!(ev_entries.generation_errors, 0);
        // Partial generation-failure plants (sweep proxy ranges,
        // declared in pre-registration): exact 1-in-N counted
        // FAIL, denominator preserved, no panic.
        let plant_provider = diverse10_provider_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            DIVERSE10_PROVIDER_OFFSET,
            None,
        );
        let plant_baseline = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            "mosaic",
            None,
            Some(&plant_provider.answers),
            None,
        );
        let plant_control = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            "mosaic",
            Some(control_attacker),
            None,
            None,
        );
        // (a) 1/200 evidence
        let injected_evidence = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            "mosaic",
            Some(attacker),
            None,
            Some(7),
        );
        assert_eq!(injected_evidence.records.len(), 200);
        assert_eq!(
            diverse10_harness_aggregate(&injected_evidence, "mosaic")
                .generation_errors,
            1
        );
        let (_leg, plant_item) = diverse10_harness_finish(Diverse10Item {
            label: "D10-plant-evidence",
            kind: "mosaic",
            branch: "mosaic",
            component: "mosaic-recipe-reconstruction",
            confound: "weave-off-by-one-partial-reconstruction",
            attacker_id: "diverse10_attacker_mosaic_weave_shift",
            generator_id: "engine-extensions mosaic generate",
            generator_params: "level=8,mechanism=auto",
            scorer_id: "engine-extensions mosaic score verdict==1.0",
            seed_start: DIVERSE10_SWEEP_MOSAIC_BASELINE,
            baseline_seed_start: DIVERSE10_SWEEP_MOSAIC_BASELINE + 200,
            evidence: injected_evidence,
            baseline: plant_baseline.clone(),
            provider: plant_provider.clone(),
            control: Some(plant_control.clone()),
            slices: Vec::new(),
            pin_index: None,
        });
        assert!(!plant_item, "1/200 evidence plant must FAIL item");
        // (b) 1/200 baseline
        let injected_baseline = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            "mosaic",
            None,
            Some(&plant_provider.answers),
            Some(11),
        );
        assert_eq!(
            diverse10_harness_aggregate(&injected_baseline, "mosaic")
                .generation_errors,
            1
        );
        let clean_evidence = diverse10_harness_run_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            "mosaic",
            Some(attacker),
            None,
            None,
        );
        let (_leg, plant_item) = diverse10_harness_finish(Diverse10Item {
            label: "D10-plant-baseline",
            kind: "mosaic",
            branch: "mosaic",
            component: "mosaic-recipe-reconstruction",
            confound: "weave-off-by-one-partial-reconstruction",
            attacker_id: "diverse10_attacker_mosaic_weave_shift",
            generator_id: "engine-extensions mosaic generate",
            generator_params: "level=8,mechanism=auto",
            scorer_id: "engine-extensions mosaic score verdict==1.0",
            seed_start: DIVERSE10_SWEEP_MOSAIC_BASELINE,
            baseline_seed_start: DIVERSE10_SWEEP_MOSAIC_BASELINE + 200,
            evidence: clean_evidence.clone(),
            baseline: injected_baseline,
            provider: plant_provider.clone(),
            control: Some(plant_control.clone()),
            slices: Vec::new(),
            pin_index: None,
        });
        assert!(!plant_item, "1/200 baseline plant must FAIL item");
        // (c) 1/200 provider
        let injected_provider = diverse10_provider_range(
            &mosaic,
            &mosaic_params,
            DIVERSE10_SWEEP_MOSAIC_BASELINE,
            200,
            DIVERSE10_PROVIDER_OFFSET,
            Some(13),
        );
        assert_eq!(injected_provider.failures, 1);
        assert_eq!(injected_provider.answers.len(), 200);
        let (_leg, plant_item) = diverse10_harness_finish(Diverse10Item {
            label: "D10-plant-provider",
            kind: "mosaic",
            branch: "mosaic",
            component: "mosaic-recipe-reconstruction",
            confound: "weave-off-by-one-partial-reconstruction",
            attacker_id: "diverse10_attacker_mosaic_weave_shift",
            generator_id: "engine-extensions mosaic generate",
            generator_params: "level=8,mechanism=auto",
            scorer_id: "engine-extensions mosaic score verdict==1.0",
            seed_start: DIVERSE10_SWEEP_MOSAIC_BASELINE,
            baseline_seed_start: DIVERSE10_SWEEP_MOSAIC_BASELINE + 200,
            evidence: clean_evidence,
            baseline: plant_baseline,
            provider: injected_provider,
            control: Some(plant_control),
            slices: Vec::new(),
            pin_index: None,
        });
        assert!(!plant_item, "1/200 provider plant must FAIL item");
        // (d) 1/200 modal-training, (e) 1/1000 templates,
        // (f) 1/200 extra slice: slice-eval counted FAIL.
        let slice_provider = diverse10_provider_range(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_BASELINE,
            200,
            DIVERSE10_PROVIDER_OFFSET,
            None,
        );
        let slice_baseline = diverse10_harness_run_range(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_BASELINE,
            200,
            "mixed",
            None,
            Some(&slice_provider.answers),
            None,
        );
        let slice_evidence = diverse10_harness_run_range(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_BASELINE,
            200,
            "mixed",
            Some(mixed_attacker),
            None,
            None,
        );
        let slice_templates = diverse10_provider_range(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_TEMPLATE,
            1000,
            0,
            None,
        );
        let injected_training = diverse10_harness_run_range(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_BASELINE,
            200,
            "mixed",
            None,
            Some(&slice_provider.answers),
            Some(3),
        );
        assert_eq!(
            diverse10_harness_aggregate(&injected_training, "mixed")
                .generation_errors,
            1
        );
        let eval = diverse10_harness_evaluate_slice(
            1,
            &Diverse10Slice {
                evidence: slice_evidence.clone(),
                baseline: injected_training,
                provider: slice_provider.clone(),
                templates: slice_templates.clone(),
            },
        );
        assert!(!eval.pass, "1/200 modal-training plant must FAIL slice");
        let injected_templates = diverse10_provider_range(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_TEMPLATE,
            1000,
            0,
            Some(17),
        );
        assert_eq!(injected_templates.failures, 1);
        assert_eq!(injected_templates.answers.len(), 1000);
        let eval = diverse10_harness_evaluate_slice(
            1,
            &Diverse10Slice {
                evidence: slice_evidence.clone(),
                baseline: slice_baseline.clone(),
                provider: slice_provider.clone(),
                templates: injected_templates,
            },
        );
        assert!(!eval.pass, "1/1000 template plant must FAIL slice");
        assert_eq!(eval.dist_generation_failures, 1);
        let injected_slice_evidence = diverse10_harness_run_range(
            &mixed,
            &mixed_params,
            DIVERSE10_SWEEP_B_BASELINE,
            200,
            "mixed",
            Some(mixed_attacker),
            None,
            Some(19),
        );
        assert_eq!(injected_slice_evidence.records.len(), 200);
        assert_eq!(
            diverse10_harness_aggregate(&injected_slice_evidence, "mixed")
                .generation_errors,
            1
        );
        let eval = diverse10_harness_evaluate_slice(
            2,
            &Diverse10Slice {
                evidence: injected_slice_evidence,
                baseline: slice_baseline,
                provider: slice_provider,
                templates: slice_templates,
            },
        );
        assert!(!eval.pass, "1/200 extra-slice plant must FAIL slice");
        println!(
            "DIVERSE10-FIXTURE plants evidence=1/200 baseline=1/200 \
             provider=1/200 modal_training=1/200 templates=1/1000 \
             extra_slice=1/200 all counted FAIL denominator preserved \
             | pass 0/11 fail 11/11 headline refused shipped Unmeasured \
             11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template result \
             does not evidence branch validity closure"
        );
    }

    #[test]
    fn diverse10_measurement_all_items() {
        diverse10_harness_verify_before_generation();
        assert!(CURRENT_VALIDITY
            .iter()
            .all(|r| r.status == ValidityStatus::Unmeasured));
        assert_eq!(CURRENT_VALIDITY.len(), 11);
        let (mosaic_leg, mosaic_item) = diverse10_harness_measure_mosaic();
        let (mixed_leg, mixed_item) = diverse10_harness_measure_mixed();
        if PINNED_D10[0].successes.is_none() {
            assert!(
                mosaic_leg && mosaic_item,
                "first-run mosaic leg/item must pass"
            );
        }
        if PINNED_D10[1].successes.is_none() {
            assert!(
                mixed_leg && mixed_item,
                "first-run mixed leg/item must pass"
            );
        }
    }

    // ---- diverse11 (lock 2026-12-29) ----
    // Bad headline same paragraph: pass 0/11 fail 11/11
    // headline refused shipped Unmeasured 11/11 leg NOT
    // closed. Raw-generator confound measurement, admission
    // bypassed, not issued-task validity; test-registry
    // self-attested (fabrication mints the same PASS).
    // Pool-uniform estimand, not consecutive-seed battery:
    // diverse10 contiguous FAIL S1 would_fail 145/1000 and
    // S2 successes 10/200 would_fail 250/1000 stands.
    // Residual inseparable: headline-excluded +
    // default-issuance-refused since 2026-12-28: set-valued
    // memorizer/template-decode baseline solves ~all raw
    // tasks (distortion 242/250 recorded); fixed/modal-
    // template result does not evidence branch validity
    // closure.
    const DIVERSE11_PRE_REGISTRATION_HASH: &str =
        "580e782344f9e947c6a4dc4a1dba3eb7ca555b4a189fa14d4057805a863c8c56";
    const DIVERSE11_RUNNER: &str = "blue-runner-diverse11";
    const DIVERSE11_BASE: u64 = 2_027_844_000;
    const DIVERSE11_POOL_SIZE: u64 = 1638;
    const DIVERSE11_MULTIPLIER: u64 = 101;
    const DIVERSE11_T_PER_SLICE: u64 = 100;
    const DIVERSE11_T_TRAINING: u64 = 0;
    const DIVERSE11_T_EVIDENCE: u64 = 1;
    const DIVERSE11_T_PROVIDER: u64 = 2;
    const DIVERSE11_T_TEMPLATE_FIRST: u64 = 3;
    const DIVERSE11_TEMPLATE_REPLICATES: u64 = 5;
    const DIVERSE11_FIXTURE_T_TRAINING: u64 = 900;
    const DIVERSE11_FIXTURE_T_EVIDENCE: u64 = 901;
    const DIVERSE11_FIXTURE_T_PROVIDER: u64 = 902;
    const DIVERSE11_FIXTURE_T_TEMPLATE_FIRST: u64 = 903;
    const DIVERSE11_SWEEP_T_TEMPLATE: u64 = 910;
    const DIVERSE11_SWEEP_T_PROVIDER: u64 = 911;
    const DIVERSE11_SWEEP_T_BASELINE: u64 = 912;
    const DIVERSE11_FORM_NAMES: [&str; 11] = [
        "arithmetic",
        "translation",
        "reverse",
        "letter-count",
        "first-letter",
        "last-letter",
        "sequence",
        "comparison",
        "parity",
        "double",
        "half",
    ];
    const DIVERSE11_FORM_SIZES: [u64; 11] = [332, 288, 144, 144, 144, 144, 160, 87, 78, 78, 39];
    const DIVERSE11_FORM_TOLERANCES: [u64; 11] = [13, 13, 10, 10, 10, 10, 10, 8, 8, 8, 7];

    #[derive(Clone, Copy)]
    struct Diverse11SlicePin {
        item: &'static str,
        slice: u64,
        successes: u64,
        baseline_successes: u64,
        chance_bp: u64,
        bar_bp: u64,
        upper95_milli: u64,
        ideal: u64,
        baseline_ideal: u64,
        distinct_pairs: u64,
        baseline_distinct_pairs: u64,
        distinct_training_ideals: u64,
        distinct_evidence_ideals: u64,
        distinct_template_ideals: u64,
        generation_errors: u64,
        training_generation_errors: u64,
        provider_generation_errors: u64,
        template_generation_failures: u64,
        score_errors: u64,
        baseline_score_errors: u64,
        parse_failures: u64,
        baseline_parse_failures: u64,
        unique_true: u64,
        baseline_unique_true: u64,
        metadata_deviations: u64,
        baseline_metadata_deviations: u64,
        provider_metadata_deviations: u64,
        template_metadata_deviations: u64,
        pool_size: u64,
        pool_ok_training: bool,
        pool_ok_evidence: bool,
        pool_ok_provider: bool,
        pool_ok_templates: bool,
        distinct_entry_training: u64,
        distinct_entry_evidence: u64,
        distinct_entry_provider: u64,
        distinct_entry_templates: u64,
        seed_entry_mismatches_training: u64,
        seed_entry_mismatches_evidence: u64,
        seed_entry_mismatches_provider: u64,
        seed_entry_mismatches_templates: u64,
        training_entries_match: bool,
        evidence_entries_match: bool,
        provider_entries_match: bool,
        template_entries_match: bool,
        modal_count: u64,
        tie_count: u64,
        classification: &'static str,
        modal_sha256: &'static str,
        modal_evidence_frequency: u64,
        tie_max: u64,
        tie_histogram: &'static str,
        would_fail: u64,
        would_fail_cp_upper95_milli: u64,
        dist_min: u64,
        dist_median: u64,
        dist_p95: u64,
        dist_max: u64,
        dist_mean_milli: u64,
        hist_bucket_0: u64,
        hist_bucket_1_9: u64,
        hist_bucket_10_plus: u64,
        form_training: [u64; 11],
        form_evidence: [u64; 11],
        form_provider: [u64; 11],
        form_templates: [u64; 11],
        form_gate_pass: bool,
        training_block: u64,
        evidence_block: u64,
        entry_block_hash_training: &'static str,
        entry_block_hash_evidence: &'static str,
        entry_block_hash_provider: &'static str,
        overlap_tt: [u64; 16],
        overlap_ee: [u64; 16],
        overlap_pp: [u64; 16],
        overlap_te: [u64; 16],
        overlap_pe: [u64; 16],
        overlap_pt: [u64; 16],
        outcomes_hash: &'static str,
        baseline_outcomes_hash: &'static str,
        success_recompute_match: bool,
        baseline_success_recompute_match: bool,
        slice_pass: bool,
    }

    #[derive(Clone, Copy)]
    struct Diverse11Pin {
        item: &'static str,
        branch: &'static str,
        confound: &'static str,
        attacker: &'static str,
        successes: u64,
        baseline_successes: u64,
        chance_bp: u64,
        bar_bp: u64,
        upper95_milli: u64,
        ideal: u64,
        baseline_ideal: u64,
        distinct_pairs: u64,
        baseline_distinct_pairs: u64,
        distinct_training_ideals: u64,
        distinct_evidence_ideals: u64,
        generation_errors: u64,
        training_generation_errors: u64,
        provider_generation_errors: u64,
        score_errors: u64,
        baseline_score_errors: u64,
        unique_true: u64,
        baseline_unique_true: u64,
        metadata_deviations: u64,
        baseline_metadata_deviations: u64,
        leg_pass: bool,
        item_pass: bool,
        outcomes_hash: &'static str,
        baseline_outcomes_hash: &'static str,
        leg_seed_start: u64,
        leg_baseline_seed_start: u64,
        slices: [Diverse11SlicePin; 4],
    }
    const PINNED_D11: Option<Diverse11Pin> =
        Some(Diverse11Pin {
            item: "D11-mixed-stratified-modal-distribution",
            branch: "mixed",
            confound: "modal-memorized-template-entry",
            attacker: "diverse11_modal_template_closure",
            successes: 3,
            baseline_successes: 58,
            chance_bp: 2373,
            bar_bp: 2573,
            upper95_milli: 3831,
            ideal: 200,
            baseline_ideal: 200,
            distinct_pairs: 200,
            baseline_distinct_pairs: 200,
            distinct_training_ideals: 171,
            distinct_evidence_ideals: 171,
            generation_errors: 0,
            training_generation_errors: 0,
            provider_generation_errors: 0,
            score_errors: 0,
            baseline_score_errors: 0,
            unique_true: 200,
            baseline_unique_true: 200,
            metadata_deviations: 0,
            baseline_metadata_deviations: 0,
            leg_pass: true,
            item_pass: true,
            outcomes_hash: "6874c27b578b3db3280a3d416eae637383da9df6d754bc30ddc1de6bb9cbb2c6",
            baseline_outcomes_hash: "c5346ee81ab6ed305e4e579b899c8f7b0e0b30e736c289e1607a14e1e45da82b",
            leg_seed_start: 2027845638,
            leg_baseline_seed_start: 2027844000,
            slices: [
                Diverse11SlicePin {
                    item: "D11-mixed-stratified-modal-distribution",
                    slice: 0,
                    successes: 3,
                    baseline_successes: 58,
                    chance_bp: 2373,
                    bar_bp: 2573,
                    upper95_milli: 3831,
                    ideal: 200,
                    baseline_ideal: 200,
                    distinct_pairs: 200,
                    baseline_distinct_pairs: 200,
                    distinct_training_ideals: 171,
                    distinct_evidence_ideals: 171,
                    distinct_template_ideals: 675,
                    generation_errors: 0,
                    training_generation_errors: 0,
                    provider_generation_errors: 0,
                    template_generation_failures: 0,
                    score_errors: 0,
                    baseline_score_errors: 0,
                    parse_failures: 0,
                    baseline_parse_failures: 0,
                    unique_true: 200,
                    baseline_unique_true: 200,
                    metadata_deviations: 0,
                    baseline_metadata_deviations: 0,
                    provider_metadata_deviations: 0,
                    template_metadata_deviations: 0,
                    pool_size: 1638,
                    pool_ok_training: true,
                    pool_ok_evidence: true,
                    pool_ok_provider: true,
                    pool_ok_templates: true,
                    distinct_entry_training: 200,
                    distinct_entry_evidence: 200,
                    distinct_entry_provider: 200,
                    distinct_entry_templates: 200,
                    seed_entry_mismatches_training: 0,
                    seed_entry_mismatches_evidence: 0,
                    seed_entry_mismatches_provider: 0,
                    seed_entry_mismatches_templates: 0,
                    training_entries_match: true,
                    evidence_entries_match: true,
                    provider_entries_match: true,
                    template_entries_match: true,
                    modal_count: 8,
                    tie_count: 1,
                    classification: "CONCENTRATED",
                    modal_sha256: "ef2d127de37b942baad06145e54b0c619a1f22327b2ebbcfbec78f5564afe39d",
                    modal_evidence_frequency: 3,
                    tie_max: 3,
                    tie_histogram: "3:1",
                    would_fail: 0,
                    would_fail_cp_upper95_milli: 299,
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 4,
                    dist_max: 8,
                    dist_mean_milli: 858,
                    hist_bucket_0: 688,
                    hist_bucket_1_9: 312,
                    hist_bucket_10_plus: 0,
                    form_training: [43, 37, 17, 17, 17, 17, 18, 11, 9, 10, 4],
                    form_evidence: [39, 35, 18, 18, 18, 18, 20, 10, 9, 10, 5],
                    form_provider: [43, 37, 17, 17, 17, 17, 18, 11, 9, 10, 4],
                    form_templates: [195, 175, 90, 90, 90, 90, 100, 50, 45, 50, 25],
                    form_gate_pass: true,
                    training_block: 0,
                    evidence_block: 1,
                    entry_block_hash_training: "6d2c8e614aaa8fba8af5eedc866beb439ff87bd71bd6941a139a9ff4c4b4f07f",
                    entry_block_hash_evidence: "c90b034ce0fe3f2dd0586e00d3e1119f92e92c43fc60d6325f9f65ba342aca12",
                    entry_block_hash_provider: "6d2c8e614aaa8fba8af5eedc866beb439ff87bd71bd6941a139a9ff4c4b4f07f",
                    overlap_tt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_ee: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_pp: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_te: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pe: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    outcomes_hash: "6874c27b578b3db3280a3d416eae637383da9df6d754bc30ddc1de6bb9cbb2c6",
                    baseline_outcomes_hash: "c5346ee81ab6ed305e4e579b899c8f7b0e0b30e736c289e1607a14e1e45da82b",
                    success_recompute_match: true,
                    baseline_success_recompute_match: true,
                    slice_pass: true,
                },
                Diverse11SlicePin {
                    item: "D11-mixed-stratified-modal-distribution",
                    slice: 1,
                    successes: 2,
                    baseline_successes: 63,
                    chance_bp: 2608,
                    bar_bp: 2808,
                    upper95_milli: 3114,
                    ideal: 200,
                    baseline_ideal: 200,
                    distinct_pairs: 200,
                    baseline_distinct_pairs: 200,
                    distinct_training_ideals: 168,
                    distinct_evidence_ideals: 175,
                    distinct_template_ideals: 710,
                    generation_errors: 0,
                    training_generation_errors: 0,
                    provider_generation_errors: 0,
                    template_generation_failures: 0,
                    score_errors: 0,
                    baseline_score_errors: 0,
                    parse_failures: 0,
                    baseline_parse_failures: 0,
                    unique_true: 200,
                    baseline_unique_true: 200,
                    metadata_deviations: 0,
                    baseline_metadata_deviations: 0,
                    provider_metadata_deviations: 0,
                    template_metadata_deviations: 0,
                    pool_size: 1638,
                    pool_ok_training: true,
                    pool_ok_evidence: true,
                    pool_ok_provider: true,
                    pool_ok_templates: true,
                    distinct_entry_training: 200,
                    distinct_entry_evidence: 200,
                    distinct_entry_provider: 200,
                    distinct_entry_templates: 200,
                    seed_entry_mismatches_training: 0,
                    seed_entry_mismatches_evidence: 0,
                    seed_entry_mismatches_provider: 0,
                    seed_entry_mismatches_templates: 0,
                    training_entries_match: true,
                    evidence_entries_match: true,
                    provider_entries_match: true,
                    template_entries_match: true,
                    modal_count: 8,
                    tie_count: 1,
                    classification: "CONCENTRATED",
                    modal_sha256: "4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce",
                    modal_evidence_frequency: 2,
                    tie_max: 2,
                    tie_histogram: "2:1",
                    would_fail: 0,
                    would_fail_cp_upper95_milli: 299,
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 6,
                    dist_max: 6,
                    dist_mean_milli: 751,
                    hist_bucket_0: 711,
                    hist_bucket_1_9: 289,
                    hist_bucket_10_plus: 0,
                    form_training: [40, 34, 18, 18, 17, 18, 20, 11, 10, 9, 5],
                    form_evidence: [41, 37, 17, 17, 17, 17, 19, 10, 10, 10, 5],
                    form_provider: [40, 34, 18, 18, 17, 18, 20, 11, 10, 9, 5],
                    form_templates: [205, 185, 85, 85, 85, 85, 95, 50, 50, 50, 25],
                    form_gate_pass: true,
                    training_block: 2,
                    evidence_block: 3,
                    entry_block_hash_training: "c80f2bee8bd6df1d07705aee781daa9deb18a881136a44b7320e917644957f0d",
                    entry_block_hash_evidence: "44d532478191fcf9edcedebc658e0b0756b801bb38a92a774ebfacf4917f60b3",
                    entry_block_hash_provider: "c80f2bee8bd6df1d07705aee781daa9deb18a881136a44b7320e917644957f0d",
                    overlap_tt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_ee: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_pp: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_te: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pe: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    outcomes_hash: "94d8816664d49e930708ce2dfb72dad818aa8a21795e165e85252d886b10d92c",
                    baseline_outcomes_hash: "0998b18f4c402f1e48cd38a80e71b4b020d7b2c7e2f9894f3af415238cc202a4",
                    success_recompute_match: true,
                    baseline_success_recompute_match: true,
                    slice_pass: true,
                },
                Diverse11SlicePin {
                    item: "D11-mixed-stratified-modal-distribution",
                    slice: 2,
                    successes: 8,
                    baseline_successes: 63,
                    chance_bp: 2608,
                    bar_bp: 2808,
                    upper95_milli: 7101,
                    ideal: 200,
                    baseline_ideal: 200,
                    distinct_pairs: 200,
                    baseline_distinct_pairs: 200,
                    distinct_training_ideals: 177,
                    distinct_evidence_ideals: 169,
                    distinct_template_ideals: 671,
                    generation_errors: 0,
                    training_generation_errors: 0,
                    provider_generation_errors: 0,
                    template_generation_failures: 0,
                    score_errors: 0,
                    baseline_score_errors: 0,
                    parse_failures: 0,
                    baseline_parse_failures: 0,
                    unique_true: 200,
                    baseline_unique_true: 200,
                    metadata_deviations: 0,
                    baseline_metadata_deviations: 0,
                    provider_metadata_deviations: 0,
                    template_metadata_deviations: 0,
                    pool_size: 1638,
                    pool_ok_training: true,
                    pool_ok_evidence: true,
                    pool_ok_provider: true,
                    pool_ok_templates: true,
                    distinct_entry_training: 200,
                    distinct_entry_evidence: 200,
                    distinct_entry_provider: 200,
                    distinct_entry_templates: 200,
                    seed_entry_mismatches_training: 0,
                    seed_entry_mismatches_evidence: 0,
                    seed_entry_mismatches_provider: 0,
                    seed_entry_mismatches_templates: 0,
                    training_entries_match: true,
                    evidence_entries_match: true,
                    provider_entries_match: true,
                    template_entries_match: true,
                    modal_count: 6,
                    tie_count: 1,
                    classification: "CONCENTRATED",
                    modal_sha256: "4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce",
                    modal_evidence_frequency: 8,
                    tie_max: 8,
                    tie_histogram: "8:1",
                    would_fail: 0,
                    would_fail_cp_upper95_milli: 299,
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 4,
                    dist_max: 8,
                    dist_mean_milli: 905,
                    hist_bucket_0: 675,
                    hist_bucket_1_9: 325,
                    hist_bucket_10_plus: 0,
                    form_training: [40, 35, 19, 17, 18, 18, 20, 10, 9, 9, 5],
                    form_evidence: [40, 34, 16, 18, 18, 18, 21, 11, 10, 9, 5],
                    form_provider: [40, 35, 19, 17, 18, 18, 20, 10, 9, 9, 5],
                    form_templates: [200, 170, 80, 90, 90, 90, 105, 55, 50, 45, 25],
                    form_gate_pass: true,
                    training_block: 4,
                    evidence_block: 5,
                    entry_block_hash_training: "d5d73023226b16cefe84a3342be399ef969b072c771482bbdefadc21b52eb093",
                    entry_block_hash_evidence: "9c8e2566c0b8d972e39d9425c74113cdc26bd2db9d11e6f7aaabed45094bc495",
                    entry_block_hash_provider: "d5d73023226b16cefe84a3342be399ef969b072c771482bbdefadc21b52eb093",
                    overlap_tt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_ee: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_pp: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_te: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pe: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    outcomes_hash: "754d0f4bd7d57eb5a3d02158ea6b0b49dc43d5ed09258e8f1872af291d8a3224",
                    baseline_outcomes_hash: "272b02f6142f68d257272d9643a69105313cf4298baff9828cb29addb47c8f80",
                    success_recompute_match: true,
                    baseline_success_recompute_match: true,
                    slice_pass: true,
                },
                Diverse11SlicePin {
                    item: "D11-mixed-stratified-modal-distribution",
                    slice: 3,
                    successes: 5,
                    baseline_successes: 58,
                    chance_bp: 2373,
                    bar_bp: 2573,
                    upper95_milli: 5184,
                    ideal: 200,
                    baseline_ideal: 200,
                    distinct_pairs: 200,
                    baseline_distinct_pairs: 200,
                    distinct_training_ideals: 176,
                    distinct_evidence_ideals: 171,
                    distinct_template_ideals: 677,
                    generation_errors: 0,
                    training_generation_errors: 0,
                    provider_generation_errors: 0,
                    template_generation_failures: 0,
                    score_errors: 0,
                    baseline_score_errors: 0,
                    parse_failures: 0,
                    baseline_parse_failures: 0,
                    unique_true: 200,
                    baseline_unique_true: 200,
                    metadata_deviations: 0,
                    baseline_metadata_deviations: 0,
                    provider_metadata_deviations: 0,
                    template_metadata_deviations: 0,
                    pool_size: 1638,
                    pool_ok_training: true,
                    pool_ok_evidence: true,
                    pool_ok_provider: true,
                    pool_ok_templates: true,
                    distinct_entry_training: 200,
                    distinct_entry_evidence: 200,
                    distinct_entry_provider: 200,
                    distinct_entry_templates: 200,
                    seed_entry_mismatches_training: 0,
                    seed_entry_mismatches_evidence: 0,
                    seed_entry_mismatches_provider: 0,
                    seed_entry_mismatches_templates: 0,
                    training_entries_match: true,
                    evidence_entries_match: true,
                    provider_entries_match: true,
                    template_entries_match: true,
                    modal_count: 4,
                    tie_count: 4,
                    classification: "WEAK",
                    modal_sha256: "4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce",
                    modal_evidence_frequency: 5,
                    tie_max: 8,
                    tie_histogram: "1:1,5:2,8:1",
                    would_fail: 0,
                    would_fail_cp_upper95_milli: 299,
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 5,
                    dist_max: 8,
                    dist_mean_milli: 927,
                    hist_bucket_0: 685,
                    hist_bucket_1_9: 315,
                    hist_bucket_10_plus: 0,
                    form_training: [43, 35, 17, 17, 17, 18, 18, 11, 10, 10, 4],
                    form_evidence: [39, 36, 18, 18, 19, 17, 20, 10, 9, 9, 5],
                    form_provider: [43, 35, 17, 17, 17, 18, 18, 11, 10, 10, 4],
                    form_templates: [195, 180, 90, 90, 95, 85, 100, 50, 45, 45, 25],
                    form_gate_pass: true,
                    training_block: 6,
                    evidence_block: 7,
                    entry_block_hash_training: "d2fb2c2528d21f81aae41b8aa2c8ebba01ca112b28f4b80409ef07f06d9c65ef",
                    entry_block_hash_evidence: "d35efe4ac1a3e129aeee47824368929490dee3278cb26f3aaab5ac337eddb26e",
                    entry_block_hash_provider: "d2fb2c2528d21f81aae41b8aa2c8ebba01ca112b28f4b80409ef07f06d9c65ef",
                    overlap_tt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_ee: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_pp: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    overlap_te: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pe: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    overlap_pt: [200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200, 0, 0, 0, 0, 200],
                    outcomes_hash: "167cca78b147d1017762c7a8e4013d6ede1254f0a62fd8d4047dc41c41127f0d",
                    baseline_outcomes_hash: "70187edb09d19505a702700c698a71973e84b2dfc49302155d12fd969934b05a",
                    success_recompute_match: true,
                    baseline_success_recompute_match: true,
                    slice_pass: true,
                },
            ],
        });
    // END PINNED_D11

    fn diverse11_params() -> engine_extensions::extension::ExtensionParams {
        [
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
    }

    fn diverse11_harness_permuted_entry(position: u64) -> u64 {
        (DIVERSE11_MULTIPLIER * position) % DIVERSE11_POOL_SIZE
    }

    fn diverse11_harness_block_entries(block: u64) -> Vec<u64> {
        (0..200)
            .map(|i| diverse11_harness_permuted_entry(200 * block + i))
            .collect()
    }

    fn diverse11_harness_unused_entries() -> Vec<u64> {
        (1600..1638)
            .map(diverse11_harness_permuted_entry)
            .collect()
    }

    fn diverse11_harness_seed(entry: u64, t: u64) -> u64 {
        DIVERSE11_BASE + entry + DIVERSE11_POOL_SIZE * t
    }

    fn diverse11_harness_manifest_paths(manifest_bytes: &[u8]) -> Vec<String> {
        // Strict manifest parse, pre-generation asserts only.
        assert!(
            !manifest_bytes.contains(&b'\r'),
            "diverse11 manifest contains CR before locked generation"
        );
        assert_eq!(
            manifest_bytes.last(),
            Some(&b'\n'),
            "diverse11 manifest missing final newline before locked generation"
        );
        let text = match std::str::from_utf8(manifest_bytes) {
            Ok(t) => t,
            Err(_) => panic!("diverse11 manifest not utf8 before locked generation"),
        };
        let mut paths: Vec<String> = Vec::new();
        for line in text[..text.len() - 1].split('\n') {
            assert!(!line.is_empty(), "diverse11 manifest blank line");
            let fields: Vec<&str> = line.split('\t').collect();
            assert_eq!(fields.len(), 4, "diverse11 manifest field count");
            let (path, size, sha, mode) = (fields[0], fields[1], fields[2], fields[3]);
            assert!(
                !size.is_empty() && size.chars().all(|c| c.is_ascii_digit()),
                "diverse11 manifest bad size"
            );
            assert!(
                sha.len() == 64
                    && sha
                        .chars()
                        .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)),
                "diverse11 manifest bad sha256"
            );
            assert!(
                mode.len() == 4 && mode.chars().all(|c| ('0'..='7').contains(&c)),
                "diverse11 manifest bad mode"
            );
            assert!(
                !path.starts_with('/')
                    && !path.contains('\\')
                    && path
                        .split('/')
                        .all(|p| !p.is_empty() && p != "." && p != ".."),
                "diverse11 manifest bad path {path}"
            );
            if let Some(prev) = paths.last() {
                assert!(
                    path.as_bytes() > prev.as_bytes(),
                    "diverse11 manifest unsorted or duplicate at {path}"
                );
            }
            paths.push(path.to_string());
        }
        paths
    }

    fn diverse11_harness_snapshot_tree_files(root: &std::path::Path) -> Vec<String> {
        let mut files: Vec<String> = Vec::new();
        let mut stack: Vec<std::path::PathBuf> = vec![root.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let entries = match std::fs::read_dir(&dir) {
                Ok(e) => e,
                Err(err) => panic!("diverse11 snapshot read_dir {dir:?}: {err}"),
            };
            for entry in entries {
                let entry = match entry {
                    Ok(e) => e,
                    Err(err) => panic!("diverse11 snapshot entry: {err}"),
                };
                let path = entry.path();
                let meta = match std::fs::symlink_metadata(&path) {
                    Ok(m) => m,
                    Err(err) => panic!("diverse11 snapshot lstat {path:?}: {err}"),
                };
                assert!(
                    !meta.file_type().is_symlink(),
                    "diverse11 snapshot symlink {path:?} before locked generation"
                );
                if meta.is_dir() {
                    stack.push(path);
                } else {
                    assert!(meta.is_file(), "diverse11 snapshot non-regular {path:?}");
                    match path.strip_prefix(root) {
                        Ok(rel) => files.push(rel.to_string_lossy().replace('\\', "/")),
                        Err(_) => panic!("diverse11 snapshot path outside root {path:?}"),
                    }
                }
            }
        }
        files.sort();
        files
    }

    fn diverse11_harness_verify_preregistration() -> &'static str {
        // Pre-generation asserts (declared exception): pinned
        // pre-registration hash, snapshot id equals manifest
        // hash, manifest file set equals snapshot tree set.
        assert_ne!(
            DIVERSE11_PRE_REGISTRATION_HASH,
            "0000000000000000000000000000000000000000000000000000000000000000",
            "diverse11 pre-registration hash must be pinned"
        );
        let env_var = |name: &str| -> String {
            match std::env::var(name) {
                Ok(v) => v,
                Err(_) => panic!("{name} must be set by wrapper"),
            }
        };
        let root = env_var("DIVERSE11_SNAPSHOT_ROOT");
        let manifest_path = env_var("DIVERSE11_SNAPSHOT_MANIFEST");
        let snapshot_id = env_var("DIVERSE11_SNAPSHOT_ID");
        let prereg_path = env_var("DIVERSE11_PRE_REGISTRATION_PATH");
        assert!(
            snapshot_id.len() == 64
                && snapshot_id
                    .chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)),
            "DIVERSE11_SNAPSHOT_ID must be 64 lowercase hex"
        );
        let prereg_bytes = match std::fs::read(&prereg_path) {
            Ok(b) => b,
            Err(err) => panic!("read pre-registration file: {err}"),
        };
        assert_eq!(
            engine_core::sha256_hex(&prereg_bytes),
            DIVERSE11_PRE_REGISTRATION_HASH,
            "pre-registration hash mismatch before locked generation"
        );
        let manifest_bytes = match std::fs::read(&manifest_path) {
            Ok(b) => b,
            Err(err) => panic!("read snapshot manifest: {err}"),
        };
        assert_eq!(
            engine_core::sha256_hex(&manifest_bytes),
            snapshot_id,
            "snapshot id must equal manifest sha256 before locked generation"
        );
        let manifest_paths = diverse11_harness_manifest_paths(&manifest_bytes);
        let tree_files =
            diverse11_harness_snapshot_tree_files(std::path::Path::new(&root));
        assert_eq!(
            manifest_paths, tree_files,
            "manifest file set must equal snapshot tree file set"
        );
        leak_str(snapshot_id)
    }

    fn diverse11_harness_canonicalized_reserved(text: &str) -> String {
        // Marker strings assembled so this source holds no
        // fake marker line.
        let start_marker = concat!("    const PINNED", "_D11: Option<Diverse11Pin> =");
        let end_marker = concat!("    // END PINNED", "_D11");
        let lines: Vec<&str> = text.split('\n').collect();
        let starts: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| **l == start_marker)
            .map(|(i, _)| i)
            .collect();
        let ends: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| **l == end_marker)
            .map(|(i, _)| i)
            .collect();
        assert!(
            starts.len() == 1 && ends.len() == 1 && ends[0] > starts[0],
            "diverse11 pin marker count start={} end={} before locked generation",
            starts.len(),
            ends.len()
        );
        let mut out = String::new();
        for line in &lines[..starts[0]] {
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("PINNED_D11_CANONICALIZED\n");
        out.push_str(&lines[ends[0] + 1..].join("\n"));
        out
    }

    fn diverse11_harness_wiring_fingerprint(label: &str) -> &'static str {
        // Every manifest file, pin block canonicalized out;
        // length-prefixed u64 LE fields: label, then path and
        // hex digest per manifest file in manifest order.
        let root = match std::env::var("DIVERSE11_SNAPSHOT_ROOT") {
            Ok(r) => r,
            Err(_) => panic!("DIVERSE11_SNAPSHOT_ROOT must be set by wrapper"),
        };
        let manifest_path = match std::env::var("DIVERSE11_SNAPSHOT_MANIFEST") {
            Ok(r) => r,
            Err(_) => panic!("DIVERSE11_SNAPSHOT_MANIFEST must be set by wrapper"),
        };
        let manifest_bytes = match std::fs::read(&manifest_path) {
            Ok(b) => b,
            Err(err) => panic!("read snapshot manifest: {err}"),
        };
        let paths = diverse11_harness_manifest_paths(&manifest_bytes);
        let root_path = std::path::Path::new(&root);
        let mut buf: Vec<u8> = Vec::new();
        let field = |buf: &mut Vec<u8>, bytes: &[u8]| {
            buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            buf.extend_from_slice(bytes);
        };
        field(&mut buf, label.as_bytes());
        for rel in &paths {
            let bytes = match std::fs::read(root_path.join(rel)) {
                Ok(b) => b,
                Err(err) => panic!("read manifest file {rel}: {err}"),
            };
            let digest = if rel == "rust/crates/engine-audit/src/branch_validity.rs" {
                let text = match std::str::from_utf8(&bytes) {
                    Ok(t) => t,
                    Err(_) => panic!("reserved file not utf8"),
                };
                engine_core::sha256_hex(
                    diverse11_harness_canonicalized_reserved(text).as_bytes(),
                )
            } else {
                engine_core::sha256_hex(&bytes)
            };
            field(&mut buf, rel.as_bytes());
            field(&mut buf, digest.as_bytes());
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse11_harness_verify_before_generation() {
        diverse11_harness_verify_preregistration();
        let attacker = diverse11_harness_wiring_fingerprint("diverse11-attacker");
        let baseline = diverse11_harness_wiring_fingerprint("diverse11-baseline-provider");
        assert_ne!(
            attacker, baseline,
            "diverse11 fingerprints distinct before generation"
        );
    }

    fn diverse11_attacker_fixed_answer(_prompt: &str, answer: &str) -> Option<String> {
        // Prompt-only attacker shape: fixed answer, prompt ignored.
        Some(answer.to_string())
    }

    fn diverse11_harness_modal_select(
        ideals: &[String],
    ) -> Option<(String, u64, u64, Vec<String>)> {
        use std::collections::HashMap;
        let mut counts: HashMap<&str, u64> = HashMap::new();
        for ideal in ideals {
            *counts.entry(ideal.as_str()).or_insert(0) += 1;
        }
        let max_count = match counts.values().copied().max() {
            Some(v) => v,
            None => return None,
        };
        let mut tied: Vec<String> = counts
            .iter()
            .filter(|(_, c)| **c == max_count)
            .map(|(s, _)| s.to_string())
            .collect();
        tied.sort();
        let modal = match tied.first() {
            Some(m) => m.clone(),
            None => return None,
        };
        Some((modal, max_count, tied.len() as u64, tied))
    }

    fn diverse11_harness_classification(modal_count: u64, tie_count: u64) -> &'static str {
        if modal_count >= 5 && tie_count <= 10 {
            "CONCENTRATED"
        } else if modal_count <= 2 || tie_count >= 100 {
            "DEGENERATE"
        } else {
            "WEAK"
        }
    }

    fn diverse11_harness_tie_stats(
        tied: &[String],
        evidence_ideals: &[String],
    ) -> (u64, String) {
        use std::collections::HashMap;
        let mut freq: HashMap<&str, u64> = HashMap::new();
        for ideal in evidence_ideals {
            *freq.entry(ideal.as_str()).or_insert(0) += 1;
        }
        let mut tie_max = 0u64;
        let mut hist: HashMap<u64, u64> = HashMap::new();
        for tied_ideal in tied {
            let f = match freq.get(tied_ideal.as_str()) {
                Some(v) => *v,
                None => 0,
            };
            if f > tie_max {
                tie_max = f;
            }
            *hist.entry(f).or_insert(0) += 1;
        }
        let mut buckets: Vec<(u64, u64)> = hist.into_iter().collect();
        buckets.sort();
        let encoded = buckets
            .iter()
            .map(|(f, c)| format!("{f}:{c}"))
            .collect::<Vec<String>>()
            .join(",");
        (tie_max, encoded)
    }

    #[derive(Clone)]
    struct Diverse11Provider {
        answers: Vec<Option<String>>,
        entries: Vec<Option<u64>>,
        pools: Vec<Option<u64>>,
        forms: Vec<Option<usize>>,
        seeds: Vec<u64>,
        failures: u64,
    }

    fn diverse11_provider_templates(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seeds: &[u64],
        injected_err_index: Option<usize>,
    ) -> Diverse11Provider {
        // Harness-side provider: pre-generated aligned answers
        // plus entry/pool/form metadata; failures counted.
        let mut out = Diverse11Provider {
            answers: Vec::new(),
            entries: Vec::new(),
            pools: Vec::new(),
            forms: Vec::new(),
            seeds: seeds.to_vec(),
            failures: 0,
        };
        for (pos, seed) in seeds.iter().enumerate() {
            if injected_err_index == Some(pos) {
                out.failures += 1;
                out.answers.push(None);
                out.entries.push(None);
                out.pools.push(None);
                out.forms.push(None);
                continue;
            }
            match ext.generate(*seed, params) {
                Ok(task) => {
                    out.entries.push(match task.meta("entry_index") {
                        Some(v) => match v.parse::<u64>() {
                            Ok(n) => Some(n),
                            Err(_) => None,
                        },
                        None => None,
                    });
                    out.pools.push(match task.meta("pool_size") {
                        Some(v) => match v.parse::<u64>() {
                            Ok(n) => Some(n),
                            Err(_) => None,
                        },
                        None => None,
                    });
                    out.forms.push(match task.meta("form") {
                        Some(form) => DIVERSE11_FORM_NAMES.iter().position(|x| *x == form),
                        None => None,
                    });
                    out.answers.push(Some(task.ideal));
                }
                Err(_) => {
                    out.failures += 1;
                    out.answers.push(None);
                    out.entries.push(None);
                    out.pools.push(None);
                    out.forms.push(None);
                }
            }
        }
        out
    }

    #[derive(Clone)]
    struct Diverse11Record {
        seed: u64,
        success: bool,
        ideal_ok: bool,
        generation_error: bool,
        parse_failure: bool,
        score_errors: u64,
        unique: bool,
        content_milli: u64,
        entry: Option<u64>,
        pool: Option<u64>,
        form: Option<usize>,
    }

    #[derive(Clone)]
    struct Diverse11Run {
        records: Vec<Diverse11Record>,
        ideals: Vec<Option<String>>,
        prompts: Vec<Option<String>>,
    }

    fn diverse11_harness_run_range(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        seeds: &[u64],
        attacker: Option<&dyn Fn(&str) -> Option<String>>,
        answers_slice: Option<&[Option<String>]>,
        injected_err_index: Option<usize>,
    ) -> Diverse11Run {
        // Answers pre-generated aligned by position, or a
        // prompt-only attacker. Generation/score failures are
        // counted records, denominator preserved.
        let mut run = Diverse11Run {
            records: Vec::new(),
            ideals: Vec::new(),
            prompts: Vec::new(),
        };
        for (pos, seed) in seeds.iter().enumerate() {
            let seed = *seed;
            let task = if injected_err_index == Some(pos) {
                Err("injected generation failure (planted fixture)".to_string())
            } else {
                ext.generate(seed, params)
            };
            let task = match task {
                Ok(task) => task,
                Err(_) => {
                    run.records.push(Diverse11Record {
                        seed,
                        success: false,
                        ideal_ok: false,
                        generation_error: true,
                        parse_failure: false,
                        score_errors: 0,
                        unique: false,
                        content_milli: 0,
                        entry: None,
                        pool: None,
                        form: None,
                    });
                    run.ideals.push(None);
                    run.prompts.push(None);
                    continue;
                }
            };
            let entry = match task.meta("entry_index") {
                Some(v) => match v.parse::<u64>() {
                    Ok(n) => Some(n),
                    Err(_) => None,
                },
                None => None,
            };
            let pool = match task.meta("pool_size") {
                Some(v) => match v.parse::<u64>() {
                    Ok(n) => Some(n),
                    Err(_) => None,
                },
                None => None,
            };
            let form = match task.meta("form") {
                Some(form) => DIVERSE11_FORM_NAMES.iter().position(|x| *x == form),
                None => None,
            };
            let mut score_errors = 0u64;
            let ideal_ok = match ext.score(&task, &task.ideal) {
                Ok(score) => score.verdict == 1.0,
                Err(_) => {
                    score_errors += 1;
                    false
                }
            };
            let mut parse_failure = false;
            let answer_text = if let Some(slice) = answers_slice {
                match slice.get(pos) {
                    Some(Some(text)) => text.clone(),
                    _ => {
                        parse_failure = true;
                        String::new()
                    }
                }
            } else if let Some(attack) = attacker {
                match attack(&task.prompt) {
                    Some(text) => text,
                    None => {
                        parse_failure = true;
                        String::new()
                    }
                }
            } else {
                parse_failure = true;
                String::new()
            };
            let (success, content_milli) = match ext.score(&task, &answer_text) {
                Ok(score) => (
                    score.verdict == 1.0,
                    (score.content_score * 1000.0).round() as u64,
                ),
                Err(_) => {
                    score_errors += 1;
                    (false, 0)
                }
            };
            run.ideals.push(Some(task.ideal.clone()));
            run.prompts.push(Some(task.prompt.clone()));
            run.records.push(Diverse11Record {
                seed,
                success,
                ideal_ok,
                generation_error: false,
                parse_failure,
                score_errors,
                unique: task.unique,
                content_milli,
                entry,
                pool,
                form,
            });
        }
        run
    }

    struct Diverse11Agg {
        successes: u64,
        ideal: u64,
        generation_errors: u64,
        parse_failures: u64,
        score_errors: u64,
        unique_true: u64,
        distinct_pairs: u64,
        distinct_ideals: u64,
        distinct_entry: u64,
        metadata_deviations: u64,
        entries: Vec<u64>,
        form_counts: [u64; 11],
        pool_ok: bool,
        seed_entry_mismatches: u64,
    }

    fn diverse11_harness_aggregate(run: &Diverse11Run) -> Diverse11Agg {
        use std::collections::HashSet;
        let mut agg = Diverse11Agg {
            successes: 0,
            ideal: 0,
            generation_errors: 0,
            parse_failures: 0,
            score_errors: 0,
            unique_true: 0,
            distinct_pairs: 0,
            distinct_ideals: 0,
            distinct_entry: 0,
            metadata_deviations: 0,
            entries: Vec::new(),
            form_counts: [0; 11],
            pool_ok: true,
            seed_entry_mismatches: 0,
        };
        let mut pairs: HashSet<(&str, &str)> = HashSet::new();
        let mut ideals_set: HashSet<&str> = HashSet::new();
        let mut entry_set: HashSet<u64> = HashSet::new();
        for (i, record) in run.records.iter().enumerate() {
            if record.success {
                agg.successes += 1;
            }
            if record.ideal_ok {
                agg.ideal += 1;
            }
            if record.parse_failure {
                agg.parse_failures += 1;
            }
            agg.score_errors += record.score_errors;
            if record.unique {
                agg.unique_true += 1;
            }
            if record.pool != Some(DIVERSE11_POOL_SIZE) {
                agg.pool_ok = false;
            }
            if record.generation_error {
                agg.generation_errors += 1;
                continue;
            }
            if let (Some(Some(prompt)), Some(Some(ideal))) =
                (run.prompts.get(i), run.ideals.get(i))
            {
                pairs.insert((prompt.as_str(), ideal.as_str()));
                ideals_set.insert(ideal.as_str());
            }
            match record.entry {
                Some(entry) => {
                    entry_set.insert(entry);
                    agg.entries.push(entry);
                    if record.seed % DIVERSE11_POOL_SIZE != entry {
                        agg.seed_entry_mismatches += 1;
                    }
                }
                None => agg.metadata_deviations += 1,
            }
            if record.pool.is_none() {
                agg.metadata_deviations += 1;
            }
            match record.form {
                Some(form) => agg.form_counts[form] += 1,
                None => agg.metadata_deviations += 1,
            }
        }
        agg.distinct_pairs = pairs.len() as u64;
        agg.distinct_ideals = ideals_set.len() as u64;
        agg.distinct_entry = entry_set.len() as u64;
        agg.entries.sort_unstable();
        agg
    }

    fn diverse11_harness_outcomes_hash(run: &Diverse11Run) -> &'static str {
        let mut buf: Vec<u8> = Vec::new();
        for record in &run.records {
            push_u64(&mut buf, record.seed);
            push_u64(&mut buf, u64::from(record.success));
            push_u64(&mut buf, u64::from(record.ideal_ok));
            push_u64(&mut buf, u64::from(record.generation_error));
            push_u64(&mut buf, record.content_milli);
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn diverse11_harness_present_ideals(run: &Diverse11Run) -> Vec<String> {
        run.ideals
            .iter()
            .filter_map(|ideal| match ideal {
                Some(s) => Some(s.clone()),
                None => None,
            })
            .collect()
    }

    #[derive(Clone)]
    struct Diverse11Slice {
        training: Diverse11Run,
        evidence: Diverse11Run,
        provider: Diverse11Provider,
        templates: Diverse11Provider,
    }

    #[derive(Clone, Copy)]
    struct Diverse11Overlaps {
        tt: [u64; 16],
        ee: [u64; 16],
        pp: [u64; 16],
        te: [u64; 16],
        pe: [u64; 16],
        pt: [u64; 16],
    }

    fn diverse11_harness_locked_overlaps() -> Diverse11Overlaps {
        let mut diag = [0u64; 16];
        for i in 0..4 {
            diag[i * 4 + i] = 200;
        }
        Diverse11Overlaps {
            tt: diag,
            ee: diag,
            pp: diag,
            te: [0; 16],
            pe: [0; 16],
            pt: diag,
        }
    }

    fn diverse11_harness_entry_set(entries: &[Option<u64>]) -> std::collections::HashSet<u64> {
        entries.iter().filter_map(|entry| *entry).collect()
    }

    fn diverse11_harness_overlap_matrix(
        left: &[std::collections::HashSet<u64>],
        right: &[std::collections::HashSet<u64>],
    ) -> [u64; 16] {
        let mut matrix = [0u64; 16];
        for i in 0..4 {
            for j in 0..4 {
                if let (Some(a), Some(b)) = (left.get(i), right.get(j)) {
                    matrix[i * 4 + j] = a.intersection(b).count() as u64;
                }
            }
        }
        matrix
    }

    fn diverse11_harness_compute_overlaps(slices: &[Diverse11Slice]) -> Diverse11Overlaps {
        let run_entries = |pick: fn(&Diverse11Slice) -> &Diverse11Run| {
            slices
                .iter()
                .map(|slice| {
                    pick(slice)
                        .records
                        .iter()
                        .filter_map(|record| record.entry)
                        .collect::<std::collections::HashSet<u64>>()
                })
                .collect::<Vec<_>>()
        };
        let training = run_entries(|slice| &slice.training);
        let evidence = run_entries(|slice| &slice.evidence);
        let provider: Vec<std::collections::HashSet<u64>> = slices
            .iter()
            .map(|slice| diverse11_harness_entry_set(&slice.provider.entries))
            .collect();
        Diverse11Overlaps {
            tt: diverse11_harness_overlap_matrix(&training, &training),
            ee: diverse11_harness_overlap_matrix(&evidence, &evidence),
            pp: diverse11_harness_overlap_matrix(&provider, &provider),
            te: diverse11_harness_overlap_matrix(&training, &evidence),
            pe: diverse11_harness_overlap_matrix(&provider, &evidence),
            pt: diverse11_harness_overlap_matrix(&provider, &training),
        }
    }

    struct Diverse11SliceEval {
        successes: u64,
        baseline_successes: u64,
        chance_bp: u64,
        bar_bp: u64,
        upper95_milli: u64,
        ideal: u64,
        baseline_ideal: u64,
        distinct_pairs: u64,
        baseline_distinct_pairs: u64,
        distinct_training_ideals: u64,
        distinct_evidence_ideals: u64,
        distinct_template_ideals: u64,
        generation_errors: u64,
        training_generation_errors: u64,
        provider_generation_errors: u64,
        template_generation_failures: u64,
        score_errors: u64,
        baseline_score_errors: u64,
        parse_failures: u64,
        baseline_parse_failures: u64,
        unique_true: u64,
        baseline_unique_true: u64,
        metadata_deviations: u64,
        baseline_metadata_deviations: u64,
        provider_metadata_deviations: u64,
        template_metadata_deviations: u64,
        pool_size: u64,
        pool_ok_training: bool,
        pool_ok_evidence: bool,
        pool_ok_provider: bool,
        pool_ok_templates: bool,
        distinct_entry_training: u64,
        distinct_entry_evidence: u64,
        distinct_entry_provider: u64,
        distinct_entry_templates: u64,
        seed_entry_mismatches_training: u64,
        seed_entry_mismatches_evidence: u64,
        seed_entry_mismatches_provider: u64,
        seed_entry_mismatches_templates: u64,
        training_entries_match: bool,
        evidence_entries_match: bool,
        provider_entries_match: bool,
        template_entries_match: bool,
        modal_count: u64,
        tie_count: u64,
        classification: &'static str,
        modal_sha256: String,
        modal_evidence_frequency: u64,
        tie_max: u64,
        tie_histogram: String,
        would_fail: u64,
        would_fail_cp_upper95_milli: u64,
        dist_min: u64,
        dist_median: u64,
        dist_p95: u64,
        dist_max: u64,
        dist_mean_milli: u64,
        hist_bucket_0: u64,
        hist_bucket_1_9: u64,
        hist_bucket_10_plus: u64,
        form_training: [u64; 11],
        form_evidence: [u64; 11],
        form_provider: [u64; 11],
        form_templates: [u64; 11],
        form_gate_pass: bool,
        entry_block_hash_training: String,
        entry_block_hash_evidence: String,
        entry_block_hash_provider: String,
        outcomes_hash: &'static str,
        baseline_outcomes_hash: &'static str,
        success_recompute_match: bool,
        baseline_success_recompute_match: bool,
        pass: bool,
    }

    fn diverse11_harness_provider_stats(
        provider: &Diverse11Provider,
    ) -> (u64, [u64; 11], u64, bool, u64, Vec<u64>) {
        // distinct entry, form counts, metadata deviations,
        // pool ok, seed/entry mismatches, sorted present entries.
        use std::collections::HashSet;
        let mut entry_set: HashSet<u64> = HashSet::new();
        let mut entries: Vec<u64> = Vec::new();
        let mut form_counts = [0u64; 11];
        let mut deviations = 0u64;
        let mut pool_ok = true;
        let mut mismatches = 0u64;
        for (pos, entry) in provider.entries.iter().enumerate() {
            match entry {
                Some(entry) => {
                    entry_set.insert(*entry);
                    entries.push(*entry);
                    if let Some(seed) = provider.seeds.get(pos) {
                        if seed % DIVERSE11_POOL_SIZE != *entry {
                            mismatches += 1;
                        }
                    }
                }
                None => deviations += 1,
            }
            match provider.pools.get(pos) {
                Some(Some(pool)) => {
                    if *pool != DIVERSE11_POOL_SIZE {
                        pool_ok = false;
                    }
                }
                _ => {
                    pool_ok = false;
                    deviations += 1;
                }
            }
            match provider.forms.get(pos) {
                Some(Some(form)) => form_counts[*form] += 1,
                _ => deviations += 1,
            }
        }
        entries.sort_unstable();
        (
            entry_set.len() as u64,
            form_counts,
            deviations,
            pool_ok,
            mismatches,
            entries,
        )
    }

    fn diverse11_harness_evaluate_slice(
        slice_index: usize,
        slice: &Diverse11Slice,
        expected_training: &[u64],
        expected_evidence: &[u64],
        overlaps: &Diverse11Overlaps,
    ) -> Diverse11SliceEval {
        // Recompute every slice gate field from raw runs.
        // Residual inseparable: headline-excluded +
        // default-issuance-refused since 2026-12-28: set-valued
        // memorizer/template-decode baseline solves ~all raw
        // tasks (distortion 242/250 recorded); fixed/modal-
        // template result does not evidence branch validity
        // closure.
        use std::collections::HashSet;
        let train = diverse11_harness_aggregate(&slice.training);
        let evid = diverse11_harness_aggregate(&slice.evidence);
        let training_ideals = diverse11_harness_present_ideals(&slice.training);
        let evidence_ideals = diverse11_harness_present_ideals(&slice.evidence);
        let (modal, modal_count, tie_count, tied) =
            match diverse11_harness_modal_select(&training_ideals) {
                Some(v) => v,
                None => (String::new(), 0, 0, Vec::new()),
            };
        let classification = diverse11_harness_classification(modal_count, tie_count);
        let (tie_max, tie_histogram) =
            diverse11_harness_tie_stats(&tied, &evidence_ideals);
        let modal_evidence_frequency =
            evidence_ideals.iter().filter(|ideal| *ideal == &modal).count() as u64;
        let success_recompute_match = evid.successes == modal_evidence_frequency;
        let mut baseline_recomputed = 0u64;
        for (ideal, answer) in slice.training.ideals.iter().zip(slice.provider.answers.iter()) {
            if let (Some(ideal), Some(answer)) = (ideal, answer) {
                if ideal == answer {
                    baseline_recomputed += 1;
                }
            }
        }
        let baseline_success_recompute_match = train.successes == baseline_recomputed;
        let chance_bp = u64::from(baseline_chance_lower95_bp(200, train.successes));
        let bar_bp = u64::from(
            CEILING_BAR_BP.max((chance_bp as u32).saturating_add(CHANCE_MARGIN_BP)),
        );
        let upper95_milli =
            (clopper_pearson_upper_pct(evid.successes, 200) * 1000.0).round() as u64;
        // Distribution over entry-matched templates.
        let mut per_template: Vec<u64> = Vec::new();
        let mut distinct_templates: HashSet<&str> = HashSet::new();
        for template in &slice.templates.answers {
            match template {
                Some(text) => {
                    distinct_templates.insert(text.as_str());
                    per_template.push(
                        evidence_ideals.iter().filter(|ideal| *ideal == text).count()
                            as u64,
                    );
                }
                None => per_template.push(0),
            }
        }
        let would_fail = per_template.iter().filter(|count| **count > 9).count() as u64;
        let hist_bucket_0 = per_template.iter().filter(|count| **count == 0).count() as u64;
        let hist_bucket_1_9 = per_template
            .iter()
            .filter(|count| **count >= 1 && **count <= 9)
            .count() as u64;
        let hist_bucket_10_plus = would_fail;
        let would_fail_cp_upper95_milli =
            (clopper_pearson_upper_pct(would_fail, 1000) * 1000.0).round() as u64;
        let mut sorted = per_template.clone();
        sorted.sort_unstable();
        let dist_min = match sorted.first() {
            Some(v) => *v,
            None => 0,
        };
        let dist_median = match sorted.get(500) {
            Some(v) => *v,
            None => 0,
        };
        let dist_p95 = match sorted.get(950) {
            Some(v) => *v,
            None => 0,
        };
        let dist_max = match sorted.last() {
            Some(v) => *v,
            None => 0,
        };
        let dist_mean_milli = if per_template.is_empty() {
            0
        } else {
            (per_template.iter().sum::<u64>() as f64 / per_template.len() as f64 * 1000.0)
                .round() as u64
        };
        // Entry sets and form counts.
        let (distinct_entry_provider, form_provider, provider_deviations,
             pool_ok_provider, mismatches_provider, provider_entries) =
            diverse11_harness_provider_stats(&slice.provider);
        let (distinct_entry_templates, form_templates, template_deviations,
             pool_ok_templates, mismatches_templates, template_entries) =
            diverse11_harness_provider_stats(&slice.templates);
        let mut expected_training_sorted = expected_training.to_vec();
        expected_training_sorted.sort_unstable();
        let mut expected_evidence_sorted = expected_evidence.to_vec();
        expected_evidence_sorted.sort_unstable();
        let mut expected_templates: Vec<u64> = Vec::new();
        for entry in expected_evidence {
            for _ in 0..DIVERSE11_TEMPLATE_REPLICATES {
                expected_templates.push(*entry);
            }
        }
        expected_templates.sort_unstable();
        let training_entries_match = train.entries == expected_training_sorted;
        let evidence_entries_match = evid.entries == expected_evidence_sorted;
        let provider_entries_match = provider_entries == expected_training_sorted;
        let template_entries_match = template_entries == expected_templates;
        let form_within = |counts: &[u64; 11]| -> bool {
            (0..11).all(|i| {
                let observed = counts[i] * DIVERSE11_POOL_SIZE;
                let expected = 200 * DIVERSE11_FORM_SIZES[i];
                observed.abs_diff(expected)
                    <= DIVERSE11_FORM_TOLERANCES[i] * DIVERSE11_POOL_SIZE
            })
        };
        let form_gate_pass = form_within(&train.form_counts)
            && form_within(&evid.form_counts)
            && form_provider == train.form_counts
            && (0..11).all(|i| form_templates[i] == 5 * evid.form_counts[i]);
        let locked = diverse11_harness_locked_overlaps();
        let overlaps_ok = overlaps.tt == locked.tt
            && overlaps.ee == locked.ee
            && overlaps.pp == locked.pp
            && overlaps.te == locked.te
            && overlaps.pe == locked.pe
            && overlaps.pt == locked.pt;
        let entry_hash = |entries: &[u64]| {
            engine_core::sha256_hex(
                entries
                    .iter()
                    .map(|entry| entry.to_string())
                    .collect::<Vec<String>>()
                    .join(",")
                    .as_bytes(),
            )
        };
        let baseline_point_ok =
            train.successes * 10_000 <= u64::from(MAX_CHANCE_BP) * 200;
        let cdf_at_bar = binomial_cdf_le(
            evid.successes,
            200,
            bar_bp as f64 / FULL_BP as f64,
            0.05,
        );
        let boundary_ok = evid.successes * FULL_BP as u64 <= bar_bp * 200
            && cdf_at_bar <= 0.05 * (1.0 - 1e-7);
        let pool_ok_training = train.pool_ok && slice.training.records.len() == 200;
        let pool_ok_evidence = evid.pool_ok && slice.evidence.records.len() == 200;
        let pool_size = if pool_ok_training
            && pool_ok_evidence
            && pool_ok_provider
            && pool_ok_templates
        {
            DIVERSE11_POOL_SIZE
        } else {
            0
        };
        let pass = boundary_ok
            && (bar_bp > 800 || evid.successes <= 9)
            && baseline_point_ok
            && tie_max <= 9
            && would_fail <= 65
            && evid.generation_errors == 0
            && train.generation_errors == 0
            && slice.provider.failures == 0
            && slice.templates.failures == 0
            && evid.score_errors == 0
            && train.score_errors == 0
            && evid.ideal == 200
            && train.ideal == 200
            && evid.unique_true == 200
            && train.unique_true == 200
            && evid.distinct_pairs >= 50
            && train.distinct_pairs >= 50
            && train.distinct_entry == 200
            && evid.distinct_entry == 200
            && distinct_entry_provider == 200
            && training_entries_match
            && evidence_entries_match
            && provider_entries_match
            && template_entries_match
            && pool_size == DIVERSE11_POOL_SIZE
            && evid.metadata_deviations == 0
            && train.metadata_deviations == 0
            && provider_deviations == 0
            && template_deviations == 0
            && evid.seed_entry_mismatches == 0
            && train.seed_entry_mismatches == 0
            && mismatches_provider == 0
            && mismatches_templates == 0
            && form_gate_pass
            && overlaps_ok
            && success_recompute_match
            && baseline_success_recompute_match
            && training_ideals.len() == 200
            && evidence_ideals.len() == 200
            && slice.templates.answers.len() == 1000
            && hist_bucket_0 + hist_bucket_1_9 + hist_bucket_10_plus == 1000
            && slice_index < 4;
        Diverse11SliceEval {
            successes: evid.successes,
            baseline_successes: train.successes,
            chance_bp,
            bar_bp,
            upper95_milli,
            ideal: evid.ideal,
            baseline_ideal: train.ideal,
            distinct_pairs: evid.distinct_pairs,
            baseline_distinct_pairs: train.distinct_pairs,
            distinct_training_ideals: train.distinct_ideals,
            distinct_evidence_ideals: evid.distinct_ideals,
            distinct_template_ideals: distinct_templates.len() as u64,
            generation_errors: evid.generation_errors,
            training_generation_errors: train.generation_errors,
            provider_generation_errors: slice.provider.failures,
            template_generation_failures: slice.templates.failures,
            score_errors: evid.score_errors,
            baseline_score_errors: train.score_errors,
            parse_failures: evid.parse_failures,
            baseline_parse_failures: train.parse_failures,
            unique_true: evid.unique_true,
            baseline_unique_true: train.unique_true,
            metadata_deviations: evid.metadata_deviations,
            baseline_metadata_deviations: train.metadata_deviations,
            provider_metadata_deviations: provider_deviations,
            template_metadata_deviations: template_deviations,
            pool_size,
            pool_ok_training,
            pool_ok_evidence,
            pool_ok_provider,
            pool_ok_templates,
            distinct_entry_training: train.distinct_entry,
            distinct_entry_evidence: evid.distinct_entry,
            distinct_entry_provider,
            distinct_entry_templates,
            seed_entry_mismatches_training: train.seed_entry_mismatches,
            seed_entry_mismatches_evidence: evid.seed_entry_mismatches,
            seed_entry_mismatches_provider: mismatches_provider,
            seed_entry_mismatches_templates: mismatches_templates,
            training_entries_match,
            evidence_entries_match,
            provider_entries_match,
            template_entries_match,
            modal_count,
            tie_count,
            classification,
            modal_sha256: engine_core::sha256_hex(modal.as_bytes()),
            modal_evidence_frequency,
            tie_max,
            tie_histogram,
            would_fail,
            would_fail_cp_upper95_milli,
            dist_min,
            dist_median,
            dist_p95,
            dist_max,
            dist_mean_milli,
            hist_bucket_0,
            hist_bucket_1_9,
            hist_bucket_10_plus,
            form_training: train.form_counts,
            form_evidence: evid.form_counts,
            form_provider,
            form_templates,
            form_gate_pass,
            entry_block_hash_training: entry_hash(&train.entries),
            entry_block_hash_evidence: entry_hash(&evid.entries),
            entry_block_hash_provider: entry_hash(&provider_entries),
            outcomes_hash: diverse11_harness_outcomes_hash(&slice.evidence),
            baseline_outcomes_hash: diverse11_harness_outcomes_hash(&slice.training),
            success_recompute_match,
            baseline_success_recompute_match,
            pass,
        }
    }

    fn diverse11_harness_finish(slices: Vec<Diverse11Slice>) -> (bool, bool) {
        // Recomputes every pin field from raw slices; the leg
        // record is slice S0. Leg seed ranges are t-block labels
        // of length n (evidence t=1, baseline t=0); the actual
        // scattered seed set is bound by outcomes hashes, entry
        // block hashes and the log lines below.
        let snapshot_id = diverse11_harness_verify_preregistration();
        let attacker_fingerprint =
            diverse11_harness_wiring_fingerprint("diverse11-attacker");
        let baseline_fingerprint =
            diverse11_harness_wiring_fingerprint("diverse11-baseline-provider");
        assert_ne!(
            attacker_fingerprint, baseline_fingerprint,
            "diverse11 baseline fingerprint distinct from attacker"
        );
        let overlaps = diverse11_harness_compute_overlaps(&slices);
        let mut evals: Vec<Diverse11SliceEval> = Vec::new();
        for (k, slice) in slices.iter().enumerate() {
            let expected_training =
                diverse11_harness_block_entries(2 * k as u64);
            let expected_evidence =
                diverse11_harness_block_entries(2 * k as u64 + 1);
            evals.push(diverse11_harness_evaluate_slice(
                k,
                slice,
                &expected_training,
                &expected_evidence,
                &overlaps,
            ));
        }
        let first = match evals.first() {
            Some(eval) => eval,
            None => {
                return (false, false);
            }
        };
        let leg_seed_start =
            DIVERSE11_BASE + DIVERSE11_POOL_SIZE * DIVERSE11_T_EVIDENCE;
        let leg_baseline_seed_start =
            DIVERSE11_BASE + DIVERSE11_POOL_SIZE * DIVERSE11_T_TRAINING;
        let mut baseline_source = ChanceSource::MeasuredRandomBaseline {
            n: 200,
            successes: first.baseline_successes,
            seed_start: leg_baseline_seed_start,
            seed_end_exclusive: leg_baseline_seed_start + 200,
            provenance: Some(diverse3_provenance(
                DIVERSE11_RUNNER,
                DIVERSE11_PRE_REGISTRATION_HASH,
                baseline_fingerprint,
                "engine-extensions mixed-language generate",
                "style=alternating,languages=mixed,source=builtin",
                "engine-extensions mixed-language score verdict==1.0",
                first.baseline_outcomes_hash,
                snapshot_id,
            )),
        };
        let base_digest = match recompute_baseline_run_digest(
            "mixed",
            "modal-memorized-template-entry",
            &baseline_source,
        ) {
            Some(digest) => digest,
            None => String::new(),
        };
        if let ChanceSource::MeasuredRandomBaseline { provenance, .. } =
            &mut baseline_source
        {
            if let Some(prov) = provenance {
                prov.run_digest = leak_str(base_digest);
            }
        }
        let chance_bp = match recompute_chance_basis_points(&baseline_source) {
            Some(v) => u64::from(v),
            None => 0,
        };
        let bar_bp = u64::from(
            CEILING_BAR_BP.max((chance_bp as u32).saturating_add(CHANCE_MARGIN_BP)),
        );
        let mut evidence_record = AblationEvidence {
            confound: "modal-memorized-template-entry",
            attacker_id: "diverse11_modal_template_closure",
            seed_start: leg_seed_start,
            seed_end_exclusive: leg_seed_start + 200,
            n: 200,
            attacker_successes: first.successes,
            chance_basis_points: chance_bp as u32,
            chance_source: Some(baseline_source),
            provenance: Some(diverse3_provenance(
                DIVERSE11_RUNNER,
                DIVERSE11_PRE_REGISTRATION_HASH,
                attacker_fingerprint,
                "engine-extensions mixed-language generate",
                "style=alternating,languages=mixed,source=builtin",
                "engine-extensions mixed-language score verdict==1.0",
                first.outcomes_hash,
                snapshot_id,
            )),
        };
        let digest = match recompute_run_digest("mixed", &evidence_record) {
            Some(digest) => digest,
            None => String::new(),
        };
        if let Some(prov) = &mut evidence_record.provenance {
            prov.run_digest = leak_str(digest);
        }
        let prov = match evidence_record.provenance {
            Some(prov) => prov,
            None => diverse3_provenance(
                DIVERSE11_RUNNER,
                DIVERSE11_PRE_REGISTRATION_HASH,
                attacker_fingerprint,
                "engine-extensions mixed-language generate",
                "style=alternating,languages=mixed,source=builtin",
                "engine-extensions mixed-language score verdict==1.0",
                "",
                snapshot_id,
            ),
        };
        let base_prov = match baseline_source {
            ChanceSource::MeasuredRandomBaseline {
                provenance: Some(prov),
                ..
            } => prov,
            _ => diverse3_provenance(
                DIVERSE11_RUNNER,
                DIVERSE11_PRE_REGISTRATION_HASH,
                baseline_fingerprint,
                "engine-extensions mixed-language generate",
                "style=alternating,languages=mixed,source=builtin",
                "engine-extensions mixed-language score verdict==1.0",
                "",
                snapshot_id,
            ),
        };
        let record = BranchValidity {
            branch: "mixed",
            component: Some("mixed-language-comprehension-encoding"),
            declarant_id: Some("fixture-declarant-diverse11"),
            confounds: Box::leak(
                vec!["modal-memorized-template-entry"].into_boxed_slice(),
            ),
            evidence: Box::leak(vec![evidence_record].into_boxed_slice()),
            review: Some(SemanticReview {
                reviewer_id: "fixture-reviewer-diverse11",
                fingerprint: "",
            }),
            status: ValidityStatus::Measured,
        };
        let record = rebind_fingerprint(record);
        let registry = [record];
        let leg_pass = validity_leg_on("mixed", &registry[0], &registry).is_ok();
        let item_pass = leg_pass
            && evals.len() == 4
            && evals.iter().all(|eval| eval.pass)
            && chance_bp == first.chance_bp
            && bar_bp == first.bar_bp;
        let tail = " | diverse10 contiguous S1 would_fail 145/1000 \
                    S2 successes 10/200 would_fail 250/1000 \
                    | pass 0/11 fail 11/11 headline refused shipped \
                    Unmeasured 11/11 leg NOT closed | \
                    headline-excluded + default-issuance-refused since \
                    2026-12-28: set-valued memorizer/template-decode \
                    baseline solves ~all raw tasks (distortion 242/250 \
                    recorded); fixed/modal-template result does not \
                    evidence branch validity closure";
        println!(
            "DIVERSE11 item=D11-mixed-stratified-modal-distribution \
             branch=mixed confound=modal-memorized-template-entry \
             attacker=diverse11_modal_template_closure successes={} \
             baseline_successes={} chance_bp={} bar_bp={} \
             upper95_milli={} ideal={} baseline_ideal={} \
             distinct_pairs={} baseline_distinct_pairs={} \
             distinct_training_ideals={} distinct_evidence_ideals={} \
             generation_errors={} training_generation_errors={} \
             provider_generation_errors={} score_errors={} \
             baseline_score_errors={} unique_true={} \
             baseline_unique_true={} metadata_deviations={} \
             baseline_metadata_deviations={} leg_pass={} item_pass={} \
             outcomes_hash={} baseline_outcomes_hash={} \
             leg_seed_start={} leg_baseline_seed_start={} \
             run_digest={} baseline_run_digest={} \
             attacker_fingerprint={} baseline_fingerprint={} \
             snapshot_id={} pre_registration_hash={}{}",
            first.successes,
            first.baseline_successes,
            chance_bp,
            bar_bp,
            first.upper95_milli,
            first.ideal,
            first.baseline_ideal,
            first.distinct_pairs,
            first.baseline_distinct_pairs,
            first.distinct_training_ideals,
            first.distinct_evidence_ideals,
            first.generation_errors,
            first.training_generation_errors,
            first.provider_generation_errors,
            first.score_errors,
            first.baseline_score_errors,
            first.unique_true,
            first.baseline_unique_true,
            first.metadata_deviations,
            first.baseline_metadata_deviations,
            leg_pass,
            item_pass,
            first.outcomes_hash,
            first.baseline_outcomes_hash,
            leg_seed_start,
            leg_baseline_seed_start,
            prov.run_digest,
            base_prov.run_digest,
            attacker_fingerprint,
            baseline_fingerprint,
            snapshot_id,
            DIVERSE11_PRE_REGISTRATION_HASH,
            tail,
        );
        let csv = |values: &[u64]| -> String {
            values
                .iter()
                .map(|value| value.to_string())
                .collect::<Vec<String>>()
                .join(",")
        };
        for (k, eval) in evals.iter().enumerate() {
            println!(
                "DIVERSE11-SLICE item=D11-mixed-stratified-modal-distribution \
                 slice={} successes={} baseline_successes={} chance_bp={} \
                 bar_bp={} upper95_milli={} ideal={} baseline_ideal={} \
                 distinct_pairs={} baseline_distinct_pairs={} \
                 distinct_training_ideals={} distinct_evidence_ideals={} \
                 distinct_template_ideals={} generation_errors={} \
                 training_generation_errors={} \
                 provider_generation_errors={} \
                 template_generation_failures={} score_errors={} \
                 baseline_score_errors={} parse_failures={} \
                 baseline_parse_failures={} unique_true={} \
                 baseline_unique_true={} metadata_deviations={} \
                 baseline_metadata_deviations={} \
                 provider_metadata_deviations={} \
                 template_metadata_deviations={} pool_size={} \
                 pool_ok_training={} pool_ok_evidence={} \
                 pool_ok_provider={} pool_ok_templates={} \
                 distinct_entry_training={} distinct_entry_evidence={} \
                 distinct_entry_provider={} distinct_entry_templates={} \
                 seed_entry_mismatches_training={} \
                 seed_entry_mismatches_evidence={} \
                 seed_entry_mismatches_provider={} \
                 seed_entry_mismatches_templates={} \
                 training_entries_match={} evidence_entries_match={} \
                 provider_entries_match={} template_entries_match={} \
                 modal_count={} tie_count={} classification={} \
                 modal_sha256={} modal_evidence_frequency={} tie_max={} \
                 tie_histogram={} would_fail={} \
                 would_fail_cp_upper95_milli={} dist_min={} \
                 dist_median={} dist_p95={} dist_max={} \
                 dist_mean_milli={} hist_bucket_0={} hist_bucket_1_9={} \
                 hist_bucket_10_plus={} form_training={} \
                 form_evidence={} form_provider={} form_templates={} \
                 form_gate_pass={} training_block={} evidence_block={} \
                 entry_block_hash_training={} \
                 entry_block_hash_evidence={} \
                 entry_block_hash_provider={} overlap_tt={} \
                 overlap_ee={} overlap_pp={} overlap_te={} \
                 overlap_pe={} overlap_pt={} outcomes_hash={} \
                 baseline_outcomes_hash={} success_recompute_match={} \
                 baseline_success_recompute_match={} slice_pass={}{}",
                k,
                eval.successes,
                eval.baseline_successes,
                eval.chance_bp,
                eval.bar_bp,
                eval.upper95_milli,
                eval.ideal,
                eval.baseline_ideal,
                eval.distinct_pairs,
                eval.baseline_distinct_pairs,
                eval.distinct_training_ideals,
                eval.distinct_evidence_ideals,
                eval.distinct_template_ideals,
                eval.generation_errors,
                eval.training_generation_errors,
                eval.provider_generation_errors,
                eval.template_generation_failures,
                eval.score_errors,
                eval.baseline_score_errors,
                eval.parse_failures,
                eval.baseline_parse_failures,
                eval.unique_true,
                eval.baseline_unique_true,
                eval.metadata_deviations,
                eval.baseline_metadata_deviations,
                eval.provider_metadata_deviations,
                eval.template_metadata_deviations,
                eval.pool_size,
                eval.pool_ok_training,
                eval.pool_ok_evidence,
                eval.pool_ok_provider,
                eval.pool_ok_templates,
                eval.distinct_entry_training,
                eval.distinct_entry_evidence,
                eval.distinct_entry_provider,
                eval.distinct_entry_templates,
                eval.seed_entry_mismatches_training,
                eval.seed_entry_mismatches_evidence,
                eval.seed_entry_mismatches_provider,
                eval.seed_entry_mismatches_templates,
                eval.training_entries_match,
                eval.evidence_entries_match,
                eval.provider_entries_match,
                eval.template_entries_match,
                eval.modal_count,
                eval.tie_count,
                eval.classification,
                eval.modal_sha256,
                eval.modal_evidence_frequency,
                eval.tie_max,
                eval.tie_histogram,
                eval.would_fail,
                eval.would_fail_cp_upper95_milli,
                eval.dist_min,
                eval.dist_median,
                eval.dist_p95,
                eval.dist_max,
                eval.dist_mean_milli,
                eval.hist_bucket_0,
                eval.hist_bucket_1_9,
                eval.hist_bucket_10_plus,
                csv(&eval.form_training),
                csv(&eval.form_evidence),
                csv(&eval.form_provider),
                csv(&eval.form_templates),
                eval.form_gate_pass,
                2 * k,
                2 * k + 1,
                eval.entry_block_hash_training,
                eval.entry_block_hash_evidence,
                eval.entry_block_hash_provider,
                csv(&overlaps.tt),
                csv(&overlaps.ee),
                csv(&overlaps.pp),
                csv(&overlaps.te),
                csv(&overlaps.pe),
                csv(&overlaps.pt),
                eval.outcomes_hash,
                eval.baseline_outcomes_hash,
                eval.success_recompute_match,
                eval.baseline_success_recompute_match,
                eval.pass,
                tail,
            );
        }
        if let Some(pin) = PINNED_D11 {
            macro_rules! check_pin {
                ($field:ident, $value:expr) => {
                    assert_eq!(
                        $value, pin.$field,
                        "diverse11 pinned {}",
                        stringify!($field)
                    );
                };
            }
            check_pin!(item, "D11-mixed-stratified-modal-distribution");
            check_pin!(branch, "mixed");
            check_pin!(confound, "modal-memorized-template-entry");
            check_pin!(attacker, "diverse11_modal_template_closure");
            check_pin!(successes, first.successes);
            check_pin!(baseline_successes, first.baseline_successes);
            check_pin!(chance_bp, chance_bp);
            check_pin!(bar_bp, bar_bp);
            check_pin!(upper95_milli, first.upper95_milli);
            check_pin!(ideal, first.ideal);
            check_pin!(baseline_ideal, first.baseline_ideal);
            check_pin!(distinct_pairs, first.distinct_pairs);
            check_pin!(baseline_distinct_pairs, first.baseline_distinct_pairs);
            check_pin!(distinct_training_ideals, first.distinct_training_ideals);
            check_pin!(distinct_evidence_ideals, first.distinct_evidence_ideals);
            check_pin!(generation_errors, first.generation_errors);
            check_pin!(
                training_generation_errors,
                first.training_generation_errors
            );
            check_pin!(
                provider_generation_errors,
                first.provider_generation_errors
            );
            check_pin!(score_errors, first.score_errors);
            check_pin!(baseline_score_errors, first.baseline_score_errors);
            check_pin!(unique_true, first.unique_true);
            check_pin!(baseline_unique_true, first.baseline_unique_true);
            check_pin!(metadata_deviations, first.metadata_deviations);
            check_pin!(
                baseline_metadata_deviations,
                first.baseline_metadata_deviations
            );
            check_pin!(leg_pass, leg_pass);
            check_pin!(item_pass, item_pass);
            check_pin!(outcomes_hash, first.outcomes_hash);
            check_pin!(baseline_outcomes_hash, first.baseline_outcomes_hash);
            check_pin!(leg_seed_start, leg_seed_start);
            check_pin!(leg_baseline_seed_start, leg_baseline_seed_start);
            for (k, eval) in evals.iter().enumerate() {
                let slice_pin = pin.slices[k];
                macro_rules! check_slice {
                    ($field:ident, $value:expr) => {
                        assert_eq!(
                            $value, slice_pin.$field,
                            "diverse11 pinned slice {k} {}",
                            stringify!($field)
                        );
                    };
                }
                check_slice!(item, "D11-mixed-stratified-modal-distribution");
                check_slice!(slice, k as u64);
                check_slice!(successes, eval.successes);
                check_slice!(baseline_successes, eval.baseline_successes);
                check_slice!(chance_bp, eval.chance_bp);
                check_slice!(bar_bp, eval.bar_bp);
                check_slice!(upper95_milli, eval.upper95_milli);
                check_slice!(ideal, eval.ideal);
                check_slice!(baseline_ideal, eval.baseline_ideal);
                check_slice!(distinct_pairs, eval.distinct_pairs);
                check_slice!(baseline_distinct_pairs, eval.baseline_distinct_pairs);
                check_slice!(distinct_training_ideals, eval.distinct_training_ideals);
                check_slice!(distinct_evidence_ideals, eval.distinct_evidence_ideals);
                check_slice!(distinct_template_ideals, eval.distinct_template_ideals);
                check_slice!(generation_errors, eval.generation_errors);
                check_slice!(
                    training_generation_errors,
                    eval.training_generation_errors
                );
                check_slice!(
                    provider_generation_errors,
                    eval.provider_generation_errors
                );
                check_slice!(
                    template_generation_failures,
                    eval.template_generation_failures
                );
                check_slice!(score_errors, eval.score_errors);
                check_slice!(baseline_score_errors, eval.baseline_score_errors);
                check_slice!(parse_failures, eval.parse_failures);
                check_slice!(baseline_parse_failures, eval.baseline_parse_failures);
                check_slice!(unique_true, eval.unique_true);
                check_slice!(baseline_unique_true, eval.baseline_unique_true);
                check_slice!(metadata_deviations, eval.metadata_deviations);
                check_slice!(
                    baseline_metadata_deviations,
                    eval.baseline_metadata_deviations
                );
                check_slice!(
                    provider_metadata_deviations,
                    eval.provider_metadata_deviations
                );
                check_slice!(
                    template_metadata_deviations,
                    eval.template_metadata_deviations
                );
                check_slice!(pool_size, eval.pool_size);
                check_slice!(pool_ok_training, eval.pool_ok_training);
                check_slice!(pool_ok_evidence, eval.pool_ok_evidence);
                check_slice!(pool_ok_provider, eval.pool_ok_provider);
                check_slice!(pool_ok_templates, eval.pool_ok_templates);
                check_slice!(distinct_entry_training, eval.distinct_entry_training);
                check_slice!(distinct_entry_evidence, eval.distinct_entry_evidence);
                check_slice!(distinct_entry_provider, eval.distinct_entry_provider);
                check_slice!(distinct_entry_templates, eval.distinct_entry_templates);
                check_slice!(
                    seed_entry_mismatches_training,
                    eval.seed_entry_mismatches_training
                );
                check_slice!(
                    seed_entry_mismatches_evidence,
                    eval.seed_entry_mismatches_evidence
                );
                check_slice!(
                    seed_entry_mismatches_provider,
                    eval.seed_entry_mismatches_provider
                );
                check_slice!(
                    seed_entry_mismatches_templates,
                    eval.seed_entry_mismatches_templates
                );
                check_slice!(training_entries_match, eval.training_entries_match);
                check_slice!(evidence_entries_match, eval.evidence_entries_match);
                check_slice!(provider_entries_match, eval.provider_entries_match);
                check_slice!(template_entries_match, eval.template_entries_match);
                check_slice!(modal_count, eval.modal_count);
                check_slice!(tie_count, eval.tie_count);
                check_slice!(classification, eval.classification);
                check_slice!(modal_sha256, eval.modal_sha256.as_str());
                check_slice!(modal_evidence_frequency, eval.modal_evidence_frequency);
                check_slice!(tie_max, eval.tie_max);
                check_slice!(tie_histogram, eval.tie_histogram.as_str());
                check_slice!(would_fail, eval.would_fail);
                check_slice!(
                    would_fail_cp_upper95_milli,
                    eval.would_fail_cp_upper95_milli
                );
                check_slice!(dist_min, eval.dist_min);
                check_slice!(dist_median, eval.dist_median);
                check_slice!(dist_p95, eval.dist_p95);
                check_slice!(dist_max, eval.dist_max);
                check_slice!(dist_mean_milli, eval.dist_mean_milli);
                check_slice!(hist_bucket_0, eval.hist_bucket_0);
                check_slice!(hist_bucket_1_9, eval.hist_bucket_1_9);
                check_slice!(hist_bucket_10_plus, eval.hist_bucket_10_plus);
                check_slice!(form_training, eval.form_training);
                check_slice!(form_evidence, eval.form_evidence);
                check_slice!(form_provider, eval.form_provider);
                check_slice!(form_templates, eval.form_templates);
                check_slice!(form_gate_pass, eval.form_gate_pass);
                check_slice!(training_block, 2 * k as u64);
                check_slice!(evidence_block, 2 * k as u64 + 1);
                check_slice!(
                    entry_block_hash_training,
                    eval.entry_block_hash_training.as_str()
                );
                check_slice!(
                    entry_block_hash_evidence,
                    eval.entry_block_hash_evidence.as_str()
                );
                check_slice!(
                    entry_block_hash_provider,
                    eval.entry_block_hash_provider.as_str()
                );
                check_slice!(overlap_tt, overlaps.tt);
                check_slice!(overlap_ee, overlaps.ee);
                check_slice!(overlap_pp, overlaps.pp);
                check_slice!(overlap_te, overlaps.te);
                check_slice!(overlap_pe, overlaps.pe);
                check_slice!(overlap_pt, overlaps.pt);
                check_slice!(outcomes_hash, eval.outcomes_hash);
                check_slice!(baseline_outcomes_hash, eval.baseline_outcomes_hash);
                check_slice!(success_recompute_match, eval.success_recompute_match);
                check_slice!(
                    baseline_success_recompute_match,
                    eval.baseline_success_recompute_match
                );
                check_slice!(slice_pass, eval.pass);
            }
        }
        (leg_pass, item_pass)
    }

    fn diverse11_harness_measure() -> (bool, bool) {
        diverse11_harness_verify_before_generation();
        let ext = engine_extensions::mixed::MixedLanguage;
        let params = diverse11_params();
        let mut slices: Vec<Diverse11Slice> = Vec::new();
        for s in 0..4u64 {
            let training_entries = diverse11_harness_block_entries(2 * s);
            let evidence_entries = diverse11_harness_block_entries(2 * s + 1);
            let t_base = DIVERSE11_T_PER_SLICE * s;
            let provider_seeds: Vec<u64> = training_entries
                .iter()
                .map(|entry| {
                    diverse11_harness_seed(*entry, t_base + DIVERSE11_T_PROVIDER)
                })
                .collect();
            let provider =
                diverse11_provider_templates(&ext, &params, &provider_seeds, None);
            let training_seeds: Vec<u64> = training_entries
                .iter()
                .map(|entry| {
                    diverse11_harness_seed(*entry, t_base + DIVERSE11_T_TRAINING)
                })
                .collect();
            let training = diverse11_harness_run_range(
                &ext,
                &params,
                &training_seeds,
                None,
                Some(&provider.answers),
                None,
            );
            let training_ideals = diverse11_harness_present_ideals(&training);
            let modal = match diverse11_harness_modal_select(&training_ideals) {
                Some((modal, _count, _ties, _tied)) => modal,
                None => String::new(),
            };
            let attacker_closure = move |prompt: &str| -> Option<String> {
                diverse11_attacker_fixed_answer(prompt, &modal)
            };
            let attacker: &dyn Fn(&str) -> Option<String> = &attacker_closure;
            let evidence_seeds: Vec<u64> = evidence_entries
                .iter()
                .map(|entry| {
                    diverse11_harness_seed(*entry, t_base + DIVERSE11_T_EVIDENCE)
                })
                .collect();
            let evidence = diverse11_harness_run_range(
                &ext,
                &params,
                &evidence_seeds,
                Some(attacker),
                None,
                None,
            );
            let mut template_seeds: Vec<u64> = Vec::new();
            for rep in 0..DIVERSE11_TEMPLATE_REPLICATES {
                for entry in &evidence_entries {
                    template_seeds.push(diverse11_harness_seed(
                        *entry,
                        t_base + DIVERSE11_T_TEMPLATE_FIRST + rep,
                    ));
                }
            }
            let templates =
                diverse11_provider_templates(&ext, &params, &template_seeds, None);
            slices.push(Diverse11Slice {
                training,
                evidence,
                provider,
                templates,
            });
        }
        diverse11_harness_finish(slices)
    }

    #[test]
    fn diverse11_sweep_proxy() {
        // Sweep proxies on the 38 declared-unused entries only,
        // generation Ok/Err only; failure above 1% stops round.
        diverse11_harness_verify_before_generation();
        let ext = engine_extensions::mixed::MixedLanguage;
        let params = diverse11_params();
        let unused = diverse11_harness_unused_entries();
        assert_eq!(unused.len(), 38);
        let cycled = |count: usize, t: u64| -> Vec<u64> {
            (0..count)
                .map(|i| diverse11_harness_seed(unused[i % 38], t))
                .collect()
        };
        let templates = diverse11_provider_templates(
            &ext,
            &params,
            &cycled(1000, DIVERSE11_SWEEP_T_TEMPLATE),
            None,
        );
        let provider = diverse11_provider_templates(
            &ext,
            &params,
            &cycled(200, DIVERSE11_SWEEP_T_PROVIDER),
            None,
        );
        let baseline = diverse11_provider_templates(
            &ext,
            &params,
            &cycled(200, DIVERSE11_SWEEP_T_BASELINE),
            None,
        );
        let distinct_entry = diverse11_harness_entry_set(&templates.entries).len();
        println!(
            "DIVERSE11-SWEEP template_proxy_failures={}/1000 \
             provider_proxy_failures={}/200 baseline_proxy_failures={}/200 \
             distinct_fixture_entry={} \
             | diverse10 contiguous S1 would_fail 145/1000 \
             S2 successes 10/200 would_fail 250/1000 \
             | pass 0/11 fail 11/11 headline refused shipped \
             Unmeasured 11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template \
             result does not evidence branch validity closure",
            templates.failures, provider.failures, baseline.failures, distinct_entry,
        );
        assert_eq!(distinct_entry, 38, "sweep distinct entry must be 38");
        assert!(templates.failures <= 10, "sweep template failure above 1%");
        assert!(provider.failures <= 2, "sweep provider failure above 1%");
        assert!(baseline.failures <= 2, "sweep baseline failure above 1%");
    }

    #[test]
    fn diverse11_fixture_gates() {
        // Fixture gates on the 38 declared-unused entries plus
        // synthetic lists; smoke only, never item numbers.
        diverse11_harness_verify_before_generation();
        let fingerprint_attacker =
            diverse11_harness_wiring_fingerprint("diverse11-attacker");
        let fingerprint_baseline =
            diverse11_harness_wiring_fingerprint("diverse11-baseline-provider");
        println!(
            "DIVERSE11-FIXTURE fingerprint_attacker={fingerprint_attacker} \
             fingerprint_baseline={fingerprint_baseline} \
             | diverse10 contiguous S1 would_fail 145/1000 \
             S2 successes 10/200 would_fail 250/1000 \
             | pass 0/11 fail 11/11 headline refused shipped \
             Unmeasured 11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template \
             result does not evidence branch validity closure"
        );
        // Grep gates: diverse11 section banned substrings,
        // diverse10 grep-scope assertions, seed-type and
        // panic-path segment checks.
        let root = match std::env::var("DIVERSE11_SNAPSHOT_ROOT") {
            Ok(r) => r,
            Err(_) => panic!("DIVERSE11_SNAPSHOT_ROOT must be set by wrapper"),
        };
        let text = match std::fs::read_to_string(
            std::path::Path::new(&root)
                .join("rust/crates/engine-audit/src/branch_validity.rs"),
        ) {
            Ok(t) => t,
            Err(err) => panic!("read snapshot source: {err}"),
        };
        let d11_start = match text.find("diverse11 (lock") {
            Some(i) => i,
            None => panic!("diverse11 section marker"),
        };
        let section = &text[d11_start..];
        let banned = [
            concat!("let _", " ="),
            concat!("with_", "builtins"),
            concat!("Registry", "::"),
            concat!("generate_", "task"),
            concat!("general", "::"),
            concat!("crate::", "general"),
        ];
        for token in banned {
            assert!(
                !section.contains(token),
                "diverse11 section contains banned {token}"
            );
        }
        let d10_start = match text.find("diverse10 (lock") {
            Some(i) => i,
            None => panic!("diverse10 section marker"),
        };
        let d10_section = &text[d10_start..];
        let d10_attacker_fns = d10_section
            .matches(concat!("\n    fn diverse10", "_attacker_"))
            .count();
        assert_eq!(d10_attacker_fns, 3, "three diverse10 attacker functions");
        for token in banned {
            assert!(
                !section.contains(token),
                "diverse10 grep scope: diverse11 subsection contains banned {token}"
            );
        }
        let attacker_fns = section
            .matches(concat!("\n    fn diverse11", "_attacker_"))
            .count();
        assert_eq!(attacker_fns, 1, "one diverse11 attacker function");
        for fname in [
            "fn diverse11_attacker_fixed_answer",
            "fn diverse11_provider_templates",
            "fn diverse11_harness_run_range",
            "fn diverse11_harness_finish",
            "fn diverse11_harness_evaluate_slice",
        ] {
            let start = match section.find(fname) {
                Some(i) => i,
                None => panic!("missing {fname}"),
            };
            let rest = &section[start..];
            let end = match rest[10..].find("\n    fn diverse11_") {
                Some(i) => i + 10,
                None => rest.len(),
            };
            let segment = &rest[..end];
            for token in [".expect(", ".unwrap", "panic!"] {
                assert!(
                    !segment.contains(token),
                    "{fname} contains banned {token}"
                );
            }
            if fname == "fn diverse11_attacker_fixed_answer" {
                for token in [".ideal", ".metadata", "generate(", "seed: u64", "task:"] {
                    assert!(
                        !segment.contains(token),
                        "attacker segment contains banned {token}"
                    );
                }
            }
        }
        // Pin block markers exact and unique in snapshot source.
        let canonical = diverse11_harness_canonicalized_reserved(&text);
        assert!(canonical.contains("PINNED_D11_CANONICALIZED"));
        // Synthetic modal / classification / tie fixtures.
        let concentrated: Vec<String> = (0..200)
            .map(|i| if i < 10 { "a".to_string() } else { format!("x{i}") })
            .collect();
        let (_modal, modal_count, tie_count, tied) =
            match diverse11_harness_modal_select(&concentrated) {
                Some(v) => v,
                None => panic!("synthetic modal"),
            };
        assert_eq!((modal_count, tie_count), (10, 1));
        assert_eq!(
            diverse11_harness_classification(modal_count, tie_count),
            "CONCENTRATED"
        );
        let degenerate: Vec<String> = (0..200).map(|i| format!("y{i}")).collect();
        let (_modal, modal_count, tie_count, _tied) =
            match diverse11_harness_modal_select(&degenerate) {
                Some(v) => v,
                None => panic!("synthetic modal"),
            };
        assert_eq!((modal_count, tie_count), (1, 200));
        assert_eq!(
            diverse11_harness_classification(modal_count, tie_count),
            "DEGENERATE"
        );
        assert_eq!(diverse11_harness_classification(5, 10), "CONCENTRATED");
        assert_eq!(diverse11_harness_classification(5, 11), "WEAK");
        assert_eq!(diverse11_harness_classification(2, 3), "DEGENERATE");
        assert_eq!(diverse11_harness_classification(9, 100), "DEGENERATE");
        assert_eq!(diverse11_harness_classification(4, 11), "WEAK");
        let evidence_synth: Vec<String> = (0..200)
            .map(|i| if i < 12 { "a".to_string() } else { format!("z{i}") })
            .collect();
        let (tie_max, tie_hist) = diverse11_harness_tie_stats(&tied, &evidence_synth);
        assert_eq!(tie_max, 12);
        assert_eq!(tie_hist, "12:1");
        // Permutation/block arithmetic without locked generation.
        let mut covered: Vec<u64> = Vec::new();
        for block in 0..8u64 {
            covered.extend(diverse11_harness_block_entries(block));
        }
        let unused = diverse11_harness_unused_entries();
        assert_eq!(covered.len(), 1600);
        assert_eq!(
            covered.iter().collect::<std::collections::HashSet<_>>().len(),
            1600
        );
        assert_eq!(unused.len(), 38);
        assert!(unused.iter().all(|entry| !covered.contains(entry)));
        // Fixture slice on cycled unused entries.
        let ext = engine_extensions::mixed::MixedLanguage;
        let params = diverse11_params();
        let cycled_entries: Vec<u64> = (0..200).map(|i| unused[i % 38]).collect();
        let seeds_for = |t: u64| -> Vec<u64> {
            cycled_entries
                .iter()
                .map(|entry| diverse11_harness_seed(*entry, t))
                .collect()
        };
        let provider = diverse11_provider_templates(
            &ext,
            &params,
            &seeds_for(DIVERSE11_FIXTURE_T_PROVIDER),
            None,
        );
        let training = diverse11_harness_run_range(
            &ext,
            &params,
            &seeds_for(DIVERSE11_FIXTURE_T_TRAINING),
            None,
            Some(&provider.answers),
            None,
        );
        let training_ideals = diverse11_harness_present_ideals(&training);
        let modal = match diverse11_harness_modal_select(&training_ideals) {
            Some((modal, _count, _ties, _tied)) => modal,
            None => String::new(),
        };
        let attacker_closure = move |prompt: &str| -> Option<String> {
            diverse11_attacker_fixed_answer(prompt, &modal)
        };
        let attacker: &dyn Fn(&str) -> Option<String> = &attacker_closure;
        let evidence = diverse11_harness_run_range(
            &ext,
            &params,
            &seeds_for(DIVERSE11_FIXTURE_T_EVIDENCE),
            Some(attacker),
            None,
            None,
        );
        let mut template_seeds: Vec<u64> = Vec::new();
        for rep in 0..DIVERSE11_TEMPLATE_REPLICATES {
            template_seeds.extend(seeds_for(DIVERSE11_FIXTURE_T_TEMPLATE_FIRST + rep));
        }
        let templates =
            diverse11_provider_templates(&ext, &params, &template_seeds, None);
        let overlaps = diverse11_harness_locked_overlaps();
        let fixture_slice = Diverse11Slice {
            training: training.clone(),
            evidence: evidence.clone(),
            provider: provider.clone(),
            templates: templates.clone(),
        };
        let eval = diverse11_harness_evaluate_slice(
            0,
            &fixture_slice,
            &cycled_entries,
            &cycled_entries,
            &overlaps,
        );
        println!(
            "DIVERSE11-FIXTURE distinct_entry_training={} \
             distinct_entry_evidence={} generation_errors={} \
             training_generation_errors={} provider_generation_errors={} \
             template_generation_failures={} hist_bucket_0={} \
             hist_bucket_1_9={} hist_bucket_10_plus={} \
             form_provider_eq_training={} slice_pass={} \
             | diverse10 contiguous S1 would_fail 145/1000 \
             S2 successes 10/200 would_fail 250/1000 \
             | pass 0/11 fail 11/11 headline refused shipped \
             Unmeasured 11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template \
             result does not evidence branch validity closure",
            eval.distinct_entry_training,
            eval.distinct_entry_evidence,
            eval.generation_errors,
            eval.training_generation_errors,
            eval.provider_generation_errors,
            eval.template_generation_failures,
            eval.hist_bucket_0,
            eval.hist_bucket_1_9,
            eval.hist_bucket_10_plus,
            eval.form_provider == eval.form_training,
            eval.pass,
        );
        assert_eq!(eval.distinct_entry_training, 38);
        assert_eq!(eval.distinct_entry_evidence, 38);
        assert_eq!(eval.generation_errors, 0);
        assert_eq!(eval.training_generation_errors, 0);
        assert_eq!(eval.provider_generation_errors, 0);
        assert_eq!(eval.template_generation_failures, 0);
        assert_eq!(
            eval.hist_bucket_0 + eval.hist_bucket_1_9 + eval.hist_bucket_10_plus,
            1000
        );
        assert_eq!(eval.form_provider, eval.form_training);
        assert!((0..11).all(|i| eval.form_templates[i] == 5 * eval.form_evidence[i]));
        assert!(eval.training_entries_match);
        assert!(eval.evidence_entries_match);
        assert!(eval.provider_entries_match);
        assert!(eval.template_entries_match);
        assert!(!eval.pass, "fixture slice must not pass distinct-entry gate");
        // Partial generation-failure plants: counted, exact,
        // denominator preserved, no panic.
        let injected_evidence = diverse11_harness_run_range(
            &ext,
            &params,
            &seeds_for(DIVERSE11_FIXTURE_T_EVIDENCE),
            Some(attacker),
            None,
            Some(7),
        );
        assert_eq!(injected_evidence.records.len(), 200);
        let eval = diverse11_harness_evaluate_slice(
            0,
            &Diverse11Slice {
                evidence: injected_evidence,
                ..fixture_slice.clone()
            },
            &cycled_entries,
            &cycled_entries,
            &overlaps,
        );
        assert!(!eval.pass && eval.generation_errors == 1);
        let injected_training = diverse11_harness_run_range(
            &ext,
            &params,
            &seeds_for(DIVERSE11_FIXTURE_T_TRAINING),
            None,
            Some(&provider.answers),
            Some(11),
        );
        assert_eq!(injected_training.records.len(), 200);
        let eval = diverse11_harness_evaluate_slice(
            0,
            &Diverse11Slice {
                training: injected_training,
                ..fixture_slice.clone()
            },
            &cycled_entries,
            &cycled_entries,
            &overlaps,
        );
        assert!(!eval.pass && eval.training_generation_errors == 1);
        let injected_provider = diverse11_provider_templates(
            &ext,
            &params,
            &seeds_for(DIVERSE11_FIXTURE_T_PROVIDER),
            Some(13),
        );
        assert_eq!(injected_provider.answers.len(), 200);
        assert_eq!(injected_provider.failures, 1);
        let eval = diverse11_harness_evaluate_slice(
            0,
            &Diverse11Slice {
                provider: injected_provider,
                ..fixture_slice.clone()
            },
            &cycled_entries,
            &cycled_entries,
            &overlaps,
        );
        assert!(!eval.pass && eval.provider_generation_errors == 1);
        let injected_templates =
            diverse11_provider_templates(&ext, &params, &template_seeds, Some(17));
        assert_eq!(injected_templates.answers.len(), 1000);
        assert_eq!(injected_templates.failures, 1);
        let eval = diverse11_harness_evaluate_slice(
            0,
            &Diverse11Slice {
                templates: injected_templates,
                ..fixture_slice.clone()
            },
            &cycled_entries,
            &cycled_entries,
            &overlaps,
        );
        assert!(!eval.pass && eval.template_generation_failures == 1);
        let injected_extra = diverse11_harness_run_range(
            &ext,
            &params,
            &seeds_for(DIVERSE11_FIXTURE_T_EVIDENCE),
            Some(attacker),
            None,
            Some(19),
        );
        let eval = diverse11_harness_evaluate_slice(
            1,
            &Diverse11Slice {
                evidence: injected_extra,
                ..fixture_slice.clone()
            },
            &cycled_entries,
            &cycled_entries,
            &overlaps,
        );
        assert!(!eval.pass && eval.generation_errors == 1);
        println!(
            "DIVERSE11-FIXTURE plants evidence=1/200 training=1/200 \
             provider=1/200 templates=1/1000 extra_slice=1/200 \
             all counted denominator preserved \
             | diverse10 contiguous S1 would_fail 145/1000 \
             S2 successes 10/200 would_fail 250/1000 \
             | pass 0/11 fail 11/11 headline refused shipped \
             Unmeasured 11/11 leg NOT closed | headline-excluded + \
             default-issuance-refused since 2026-12-28: set-valued \
             memorizer/template-decode baseline solves ~all raw tasks \
             (distortion 242/250 recorded); fixed/modal-template \
             result does not evidence branch validity closure"
        );
    }

    #[test]
    fn diverse11_measurement_item() {
        diverse11_harness_verify_before_generation();
        assert!(CURRENT_VALIDITY
            .iter()
            .all(|record| record.status == ValidityStatus::Unmeasured));
        assert_eq!(CURRENT_VALIDITY.len(), 11);
        let (leg_pass, item_pass) = diverse11_harness_measure();
        if PINNED_D11.is_none() {
            assert!(
                leg_pass && item_pass,
                "first-run diverse11 leg/item must pass"
            );
        }
    }


    // ---- restart1 (lock 2026-12-29) ----
    // Bad headline same paragraph: pass 0/11 fail 11/11
    // headline refused shipped Unmeasured 11/11 leg NOT
    // closed. Residual inseparable: headline-excluded +
    // default-issuance-refused since 2026-12-28; set-valued
    // memorizer/template-decode solves ~all raw tasks
    // (distortion 242/250 recorded); diverse10 contiguous
    // FAIL (S1 would_fail 145/1000, S2 successes 10/200,
    // would_fail 250/1000) and diverse11 pool-uniform modal
    // successes 3,2,8,5/200 with baseline-inflated leg bar
    // 2573-2808bp both stand; neither evidences
    // branch-validity closure. Raw-generator scope,
    // admission bypassed, dependence declared, no pooling,
    // no headline/leg-closure/shipped-Measured minting.
    const RESTART1_LOCK_SHA256: &str =
        "d0d40f9005993c86fb9f51e9b0413ad782d906565c0fe3265037ae30a571e5e6";
    const RESTART1_BASE: u64 = 2_031_120_000;
    const RESTART1_POOL_SIZE: u64 = 1638;
    const RESTART1_BAR_BP: u64 = 800;
    const RESTART1_FORM_NAMES: [&str; 11] = [
        "arithmetic", "translation", "reverse", "letter-count",
        "first-letter", "last-letter", "sequence", "comparison",
        "parity", "double", "half",
    ];

    #[derive(Clone, Copy)]
    struct Restart1PanelPin {
        panel: &'static str,
        memo_successes: u64,
        modal_successes: u64,
        baseline_successes: u64,
        bar_bp: u64,
        tie_max: u64,
        would_fail: u64,
        hist_bucket_0: u64,
        hist_bucket_1_9: u64,
        hist_bucket_10_plus: u64,
        modal_count: u64,
        tie_count: u64,
        classification: &'static str,
        modal_sha256: &'static str,
        honest_ideal: u64,
        certificate_true: u64,
        unique_true: u64,
        leakage: u64,
        generation_errors: u64,
        score_errors: u64,
        memo_none: u64,
        ambiguous: u64,
        in_set: u64,
        memo_matched_dist: &'static str,
        memo_setsize_dist: &'static str,
        dist_min: u64,
        dist_median: u64,
        dist_p95: u64,
        dist_max: u64,
        dist_mean_milli: u64,
        form_evidence: [u64; 11],
        form_training: [u64; 11],
        form_provider: [u64; 11],
        form_templates: [u64; 11],
        pool_ok: bool,
        entries_match: bool,
        distinct_evidence_ideals: u64,
        memo_outcomes_hash: &'static str,
        modal_outcomes_hash: &'static str,
        baseline_outcomes_hash: &'static str,
        panel_pass: bool,
    }

    #[derive(Clone, Copy)]
    struct Restart1Pin {
        item: &'static str,
        branch: &'static str,
        bar_bp: u64,
        primary_memo_successes: u64,
        round_pass: bool,
        panels: [Restart1PanelPin; 5],
    }
    const PINNED_R1: Option<Restart1Pin> =
        Some(Restart1Pin {
            item: "R1-mixed-memo-modal",
            branch: "mixed",
            bar_bp: 800,
            primary_memo_successes: 200,
            round_pass: false,
            panels: [
                Restart1PanelPin {
                    panel: "C0",
                    memo_successes: 200,
                    modal_successes: 0,
                    baseline_successes: 0,
                    bar_bp: 800,
                    tie_max: 0,
                    would_fail: 0,
                    hist_bucket_0: 876,
                    hist_bucket_1_9: 124,
                    hist_bucket_10_plus: 0,
                    modal_count: 2,
                    tie_count: 5,
                    classification: "DEGENERATE",
                    modal_sha256: "110b67cffd2b139d69b191f8b85a69708b912eb35daece929bc9246e97b166c9",
                    honest_ideal: 200,
                    certificate_true: 200,
                    unique_true: 200,
                    leakage: 0,
                    generation_errors: 0,
                    score_errors: 0,
                    memo_none: 0,
                    ambiguous: 0,
                    in_set: 200,
                    memo_matched_dist: "1:200",
                    memo_setsize_dist: "1:200",
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 1,
                    dist_max: 2,
                    dist_mean_milli: 144,
                    form_evidence: [200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    form_training: [132, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    form_provider: [0, 200, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    form_templates: [1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    pool_ok: true,
                    entries_match: true,
                    distinct_evidence_ideals: 198,
                    memo_outcomes_hash: "efd5cea68c2ca12cb4dbe489f8e32c77cb010c21ae146b10eec4747adc2e4a98",
                    modal_outcomes_hash: "9ae6695be9cd6d1f38dd7206fbc8622da443ec60b8470d2edda86a75faaac089",
                    baseline_outcomes_hash: "9ae6695be9cd6d1f38dd7206fbc8622da443ec60b8470d2edda86a75faaac089",
                    panel_pass: false,
                },
                Restart1PanelPin {
                    panel: "C1",
                    memo_successes: 200,
                    modal_successes: 0,
                    baseline_successes: 0,
                    bar_bp: 800,
                    tie_max: 0,
                    would_fail: 0,
                    hist_bucket_0: 996,
                    hist_bucket_1_9: 4,
                    hist_bucket_10_plus: 0,
                    modal_count: 18,
                    tie_count: 1,
                    classification: "CONCENTRATED",
                    modal_sha256: "4b227777d4dd1fc61c6f884f48641d02b4d121d3fd328cb08b5531fcacdabf8a",
                    honest_ideal: 200,
                    certificate_true: 200,
                    unique_true: 200,
                    leakage: 0,
                    generation_errors: 0,
                    score_errors: 0,
                    memo_none: 0,
                    ambiguous: 0,
                    in_set: 200,
                    memo_matched_dist: "1:200",
                    memo_setsize_dist: "1:200",
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 0,
                    dist_max: 1,
                    dist_mean_milli: 4,
                    form_evidence: [0, 200, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    form_training: [0, 11, 48, 47, 47, 47, 0, 0, 0, 0, 0],
                    form_provider: [0, 0, 50, 50, 50, 50, 0, 0, 0, 0, 0],
                    form_templates: [0, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    pool_ok: true,
                    entries_match: true,
                    distinct_evidence_ideals: 199,
                    memo_outcomes_hash: "95f0baafcf30bfb175cf435e752b956d191c49ce77861272e9271837eb11ef56",
                    modal_outcomes_hash: "5d5402de2b32b379bf540f96ae0a9781bed6ec86305ee56b31a7ba5f5d8cb8e0",
                    baseline_outcomes_hash: "5d5402de2b32b379bf540f96ae0a9781bed6ec86305ee56b31a7ba5f5d8cb8e0",
                    panel_pass: false,
                },
                Restart1PanelPin {
                    panel: "C2",
                    memo_successes: 200,
                    modal_successes: 9,
                    baseline_successes: 0,
                    bar_bp: 800,
                    tie_max: 9,
                    would_fail: 145,
                    hist_bucket_0: 260,
                    hist_bucket_1_9: 595,
                    hist_bucket_10_plus: 145,
                    modal_count: 15,
                    tie_count: 1,
                    classification: "CONCENTRATED",
                    modal_sha256: "4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce",
                    honest_ideal: 200,
                    certificate_true: 200,
                    unique_true: 200,
                    leakage: 1,
                    generation_errors: 0,
                    score_errors: 0,
                    memo_none: 0,
                    ambiguous: 0,
                    in_set: 200,
                    memo_matched_dist: "1:200",
                    memo_setsize_dist: "1:200",
                    dist_min: 0,
                    dist_median: 3,
                    dist_p95: 16,
                    dist_max: 16,
                    dist_mean_milli: 4480,
                    form_evidence: [0, 0, 50, 50, 50, 50, 0, 0, 0, 0, 0],
                    form_training: [0, 0, 44, 44, 44, 45, 23, 0, 0, 0, 0],
                    form_provider: [0, 0, 0, 0, 0, 0, 137, 63, 0, 0, 0],
                    form_templates: [0, 0, 250, 250, 250, 250, 0, 0, 0, 0, 0],
                    pool_ok: true,
                    entries_match: true,
                    distinct_evidence_ideals: 102,
                    memo_outcomes_hash: "2cffef797c74b8aa3fb67ce44ee577312102229940f69ebc93ea1472dd2df0b1",
                    modal_outcomes_hash: "965a407f4b885e118669e66db63e88fd2570183e09560bd9b62d2ad6278135b9",
                    baseline_outcomes_hash: "5d11a219e3a52c85cb574e66b0b8a1741f7abef8ebbd53b0384e1e1033a39fe3",
                    panel_pass: false,
                },
                Restart1PanelPin {
                    panel: "C3",
                    memo_successes: 200,
                    modal_successes: 0,
                    baseline_successes: 0,
                    bar_bp: 800,
                    tie_max: 1,
                    would_fail: 0,
                    hist_bucket_0: 665,
                    hist_bucket_1_9: 335,
                    hist_bucket_10_plus: 0,
                    modal_count: 2,
                    tie_count: 8,
                    classification: "DEGENERATE",
                    modal_sha256: "e7c1ada6e5069f975239a3126dca00ad77b40de7f8ad54a87d4dcee8ab9bafc0",
                    honest_ideal: 200,
                    certificate_true: 200,
                    unique_true: 200,
                    leakage: 0,
                    generation_errors: 0,
                    score_errors: 0,
                    memo_none: 0,
                    ambiguous: 0,
                    in_set: 200,
                    memo_matched_dist: "1:200",
                    memo_setsize_dist: "1:200",
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 2,
                    dist_max: 3,
                    dist_mean_milli: 429,
                    form_evidence: [0, 0, 0, 0, 0, 0, 128, 72, 0, 0, 0],
                    form_training: [0, 0, 0, 0, 0, 0, 0, 15, 74, 74, 37],
                    form_provider: [190, 0, 0, 0, 0, 0, 0, 0, 4, 4, 2],
                    form_templates: [0, 0, 0, 0, 0, 0, 640, 360, 0, 0, 0],
                    pool_ok: true,
                    entries_match: true,
                    distinct_evidence_ideals: 171,
                    memo_outcomes_hash: "7f1ec2fee64873c25de16616d65751f93cdb537712ef9eb4d3b6582367c0e49a",
                    modal_outcomes_hash: "007862a3a4670a56f9a5a3c400522115f0db748da370dc879fca6325d1de09d5",
                    baseline_outcomes_hash: "007862a3a4670a56f9a5a3c400522115f0db748da370dc879fca6325d1de09d5",
                    panel_pass: false,
                },
                Restart1PanelPin {
                    panel: "U",
                    memo_successes: 200,
                    modal_successes: 6,
                    baseline_successes: 0,
                    bar_bp: 800,
                    tie_max: 6,
                    would_fail: 0,
                    hist_bucket_0: 673,
                    hist_bucket_1_9: 327,
                    hist_bucket_10_plus: 0,
                    modal_count: 7,
                    tie_count: 1,
                    classification: "CONCENTRATED",
                    modal_sha256: "4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce",
                    honest_ideal: 200,
                    certificate_true: 200,
                    unique_true: 200,
                    leakage: 0,
                    generation_errors: 0,
                    score_errors: 0,
                    memo_none: 0,
                    ambiguous: 0,
                    in_set: 200,
                    memo_matched_dist: "1:200",
                    memo_setsize_dist: "1:200",
                    dist_min: 0,
                    dist_median: 0,
                    dist_p95: 6,
                    dist_max: 7,
                    dist_mean_milli: 937,
                    form_evidence: [44, 35, 18, 18, 18, 16, 19, 10, 10, 1, 11],
                    form_training: [40, 34, 17, 18, 17, 19, 19, 11, 0, 17, 8],
                    form_provider: [40, 37, 19, 17, 19, 17, 18, 10, 6, 17, 0],
                    form_templates: [220, 175, 90, 90, 90, 80, 95, 50, 50, 5, 55],
                    pool_ok: true,
                    entries_match: true,
                    distinct_evidence_ideals: 174,
                    memo_outcomes_hash: "cbff0fce4d1fb406360bd047b125491a241dd8950ce05cf736e9c33f0c94ee06",
                    modal_outcomes_hash: "6eca3c2bee7ba0583f9ec977a06e9e1ba894eb6168c202284e53e48c77f18875",
                    baseline_outcomes_hash: "a16e0ad15d431c9bf2ba5d757e99ea87bc4a9cf8493e698c0923cea3b0469f31",
                    panel_pass: false,
                },
            ],
        });
    // END PINNED_R1

    fn restart1_params() -> engine_extensions::extension::ExtensionParams {
        [
            ("style", "alternating"),
            ("languages", "mixed"),
            ("source", "builtin"),
        ]
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
    }

    fn restart1_harness_seed(entry: u64, t: u64) -> u64 {
        RESTART1_BASE + entry + RESTART1_POOL_SIZE * t
    }

    struct Restart1Spec {
        panel: &'static str,
        evidence_entries: Vec<u64>,
        training_entries: Vec<u64>,
        provider_entries: Vec<u64>,
        t_evidence: u64,
        t_training: u64,
        t_provider: u64,
        t_templates: [u64; 5],
    }

    fn restart1_harness_specs() -> Vec<Restart1Spec> {
        let mut specs = Vec::new();
        let starts: [u64; 4] = [0, 409, 819, 1228];
        let names: [&str; 4] = ["C0", "C1", "C2", "C3"];
        for k in 0..4usize {
            let start = starts[k];
            let block = |offset: u64| -> Vec<u64> {
                (0..200u64)
                    .map(|i| (start + offset + i) % RESTART1_POOL_SIZE)
                    .collect()
            };
            let t = 10 * k as u64;
            specs.push(Restart1Spec {
                panel: names[k],
                evidence_entries: block(0),
                training_entries: block(200),
                provider_entries: block(400),
                t_evidence: t,
                t_training: t + 1,
                t_provider: t + 2,
                t_templates: [t + 3, t + 4, t + 5, t + 6, t + 7],
            });
        }
        let perm = |pos: u64| -> u64 { (103 * pos) % RESTART1_POOL_SIZE };
        let ublock = |base: u64| -> Vec<u64> {
            (0..200u64).map(|i| perm(base + i)).collect()
        };
        specs.push(Restart1Spec {
            panel: "U",
            evidence_entries: ublock(0),
            training_entries: ublock(200),
            provider_entries: ublock(400),
            t_evidence: 40,
            t_training: 41,
            t_provider: 42,
            t_templates: [43, 44, 45, 46, 47],
        });
        specs
    }

    fn restart1_harness_fixture_entries() -> Vec<u64> {
        (0..200u64)
            .map(|i| (103 * (600 + (i % 38))) % RESTART1_POOL_SIZE)
            .collect()
    }

    fn restart1_harness_manifest_paths(manifest_bytes: &[u8]) -> Vec<String> {
        assert!(
            !manifest_bytes.contains(&b'\r'),
            "restart1 manifest contains CR before locked generation"
        );
        assert_eq!(
            manifest_bytes.last(),
            Some(&b'\n'),
            "restart1 manifest missing final newline"
        );
        let text = match std::str::from_utf8(manifest_bytes) {
            Ok(t) => t,
            Err(_) => panic!("restart1 manifest not utf8"),
        };
        let mut paths: Vec<String> = Vec::new();
        for line in text[..text.len() - 1].split('\n') {
            assert!(!line.is_empty(), "restart1 manifest blank line");
            let fields: Vec<&str> = line.split('\t').collect();
            assert_eq!(fields.len(), 4, "restart1 manifest field count");
            let (path, size, sha, mode) = (fields[0], fields[1], fields[2], fields[3]);
            assert!(
                !size.is_empty() && size.chars().all(|c| c.is_ascii_digit()),
                "restart1 manifest bad size"
            );
            assert!(
                sha.len() == 64
                    && sha.chars().all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)),
                "restart1 manifest bad sha256"
            );
            assert!(
                mode.len() == 4 && mode.chars().all(|c| ('0'..='7').contains(&c)),
                "restart1 manifest bad mode"
            );
            assert!(
                !path.starts_with('/')
                    && !path.contains('\\')
                    && path.split('/').all(|p| !p.is_empty() && p != "." && p != ".."),
                "restart1 manifest bad path {path}"
            );
            if let Some(prev) = paths.last() {
                assert!(
                    path.as_bytes() > prev.as_bytes(),
                    "restart1 manifest unsorted or duplicate at {path}"
                );
            }
            paths.push(path.to_string());
        }
        paths
    }

    fn restart1_harness_snapshot_tree_files(root: &std::path::Path) -> Vec<String> {
        let mut files: Vec<String> = Vec::new();
        let mut stack: Vec<std::path::PathBuf> = vec![root.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let entries = match std::fs::read_dir(&dir) {
                Ok(e) => e,
                Err(err) => panic!("restart1 snapshot read_dir {dir:?}: {err}"),
            };
            for entry in entries {
                let entry = match entry {
                    Ok(e) => e,
                    Err(err) => panic!("restart1 snapshot entry: {err}"),
                };
                let path = entry.path();
                let meta = match std::fs::symlink_metadata(&path) {
                    Ok(m) => m,
                    Err(err) => panic!("restart1 snapshot lstat {path:?}: {err}"),
                };
                assert!(
                    !meta.file_type().is_symlink(),
                    "restart1 snapshot symlink {path:?}"
                );
                if meta.is_dir() {
                    stack.push(path);
                } else {
                    assert!(meta.is_file(), "restart1 snapshot non-regular {path:?}");
                    match path.strip_prefix(root) {
                        Ok(rel) => files.push(rel.to_string_lossy().replace('\\', "/")),
                        Err(_) => panic!("restart1 snapshot path outside root {path:?}"),
                    }
                }
            }
        }
        files.sort();
        files
    }

    fn restart1_harness_verify_preregistration() -> &'static str {
        let env_var = |name: &str| -> String {
            match std::env::var(name) {
                Ok(v) => v,
                Err(_) => panic!("{name} must be set by wrapper"),
            }
        };
        let root = env_var("RESTART1_SNAPSHOT_ROOT");
        let manifest_path = env_var("RESTART1_SNAPSHOT_MANIFEST");
        let snapshot_id = env_var("RESTART1_SNAPSHOT_ID");
        let lock_path = env_var("RESTART1_LOCK_PATH");
        assert!(
            snapshot_id.len() == 64
                && snapshot_id
                    .chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c)),
            "RESTART1_SNAPSHOT_ID must be 64 lowercase hex"
        );
        let lock_bytes = match std::fs::read(&lock_path) {
            Ok(b) => b,
            Err(err) => panic!("read lock copy: {err}"),
        };
        assert_eq!(
            engine_core::sha256_hex(&lock_bytes),
            RESTART1_LOCK_SHA256,
            "lock copy hash mismatch before locked generation"
        );
        let manifest_bytes = match std::fs::read(&manifest_path) {
            Ok(b) => b,
            Err(err) => panic!("read snapshot manifest: {err}"),
        };
        assert_eq!(
            engine_core::sha256_hex(&manifest_bytes),
            snapshot_id,
            "snapshot id must equal manifest sha256"
        );
        let manifest_paths = restart1_harness_manifest_paths(&manifest_bytes);
        let tree_files = restart1_harness_snapshot_tree_files(std::path::Path::new(&root));
        assert_eq!(
            manifest_paths, tree_files,
            "manifest file set must equal snapshot tree file set"
        );
        leak_str(snapshot_id)
    }

    fn restart1_harness_canonicalized_reserved(text: &str) -> String {
        let start_marker = concat!("    const PINNED", "_R1: Option<Restart1Pin> =");
        let end_marker = concat!("    // END PINNED", "_R1");
        let lines: Vec<&str> = text.split('\n').collect();
        let starts: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| **l == start_marker)
            .map(|(i, _)| i)
            .collect();
        let ends: Vec<usize> = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| **l == end_marker)
            .map(|(i, _)| i)
            .collect();
        assert!(
            starts.len() == 1 && ends.len() == 1 && ends[0] > starts[0],
            "restart1 pin marker count start={} end={}",
            starts.len(),
            ends.len()
        );
        let mut out = String::new();
        for line in &lines[..starts[0]] {
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("PINNED_R1_CANONICALIZED\n");
        out.push_str(&lines[ends[0] + 1..].join("\n"));
        out
    }

    fn restart1_harness_wiring_fingerprint(label: &str) -> &'static str {
        let root = match std::env::var("RESTART1_SNAPSHOT_ROOT") {
            Ok(r) => r,
            Err(_) => panic!("RESTART1_SNAPSHOT_ROOT must be set by wrapper"),
        };
        let manifest_path = match std::env::var("RESTART1_SNAPSHOT_MANIFEST") {
            Ok(r) => r,
            Err(_) => panic!("RESTART1_SNAPSHOT_MANIFEST must be set by wrapper"),
        };
        let manifest_bytes = match std::fs::read(&manifest_path) {
            Ok(b) => b,
            Err(err) => panic!("read snapshot manifest: {err}"),
        };
        let paths = restart1_harness_manifest_paths(&manifest_bytes);
        let root_path = std::path::Path::new(&root);
        let mut buf: Vec<u8> = Vec::new();
        let field = |buf: &mut Vec<u8>, bytes: &[u8]| {
            buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            buf.extend_from_slice(bytes);
        };
        field(&mut buf, label.as_bytes());
        for rel in &paths {
            let bytes = match std::fs::read(root_path.join(rel)) {
                Ok(b) => b,
                Err(err) => panic!("read manifest file {rel}: {err}"),
            };
            let digest = if rel == "rust/crates/engine-audit/src/branch_validity.rs" {
                let text = match std::str::from_utf8(&bytes) {
                    Ok(t) => t,
                    Err(_) => panic!("reserved file not utf8"),
                };
                engine_core::sha256_hex(
                    restart1_harness_canonicalized_reserved(text).as_bytes(),
                )
            } else {
                engine_core::sha256_hex(&bytes)
            };
            field(&mut buf, rel.as_bytes());
            field(&mut buf, digest.as_bytes());
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn restart1_harness_verify_before_generation() {
        restart1_harness_verify_preregistration();
        let attacker = restart1_harness_wiring_fingerprint("restart1-attacker");
        let baseline = restart1_harness_wiring_fingerprint("restart1-baseline-provider");
        assert_ne!(attacker, baseline, "restart1 fingerprints distinct");
    }

    fn restart1_attacker_parse_separators(prompt: &str) -> Option<Vec<String>> {
        let marker = "cycling in this exact order, then repeating: ";
        let start = prompt.find(marker)? + marker.len();
        let rest = &prompt[start..];
        let end = rest.find("; gaps are counted")?;
        let quoted = &rest[..end];
        let chars: Vec<char> = quoted.chars().collect();
        let mut seps: Vec<String> = Vec::new();
        let mut i = 0usize;
        while i < chars.len() {
            if chars[i] == ' ' {
                i += 1;
                continue;
            }
            if chars[i] != '"' {
                return None;
            }
            i += 1;
            let mut sep = String::new();
            let mut closed = false;
            while i < chars.len() {
                match chars[i] {
                    '"' => {
                        closed = true;
                        i += 1;
                        break;
                    }
                    '\\' => {
                        if i + 1 >= chars.len() {
                            return None;
                        }
                        match chars[i + 1] {
                            '\\' => sep.push('\\'),
                            '"' => sep.push('"'),
                            _ => return None,
                        }
                        i += 2;
                    }
                    c => {
                        sep.push(c);
                        i += 1;
                    }
                }
            }
            if !closed || sep.is_empty() {
                return None;
            }
            seps.push(sep);
        }
        if seps.is_empty() {
            None
        } else {
            Some(seps)
        }
    }

    fn restart1_attacker_decode(prompt: &str, seps: &[String]) -> Option<String> {
        let line = prompt.lines().last()?;
        if line.is_empty() || seps.is_empty() {
            return None;
        }
        let sep_chars: Vec<Vec<char>> = seps.iter().map(|s| s.chars().collect()).collect();
        let mut words: Vec<String> = Vec::new();
        let mut gap = 0usize;
        for word in line.split_whitespace() {
            let chars: Vec<char> = word.chars().collect();
            let mut decoded = String::new();
            let mut i = 0usize;
            while i < chars.len() {
                decoded.push(chars[i]);
                i += 1;
                if i < chars.len() {
                    let sep = &sep_chars[gap % sep_chars.len()];
                    gap += 1;
                    if chars[i..].starts_with(sep) && i + sep.len() < chars.len() {
                        i += sep.len();
                    } else {
                        return None;
                    }
                }
            }
            if decoded.is_empty() {
                return None;
            }
            words.push(decoded);
        }
        if words.is_empty() {
            None
        } else {
            Some(words.join(" "))
        }
    }

    fn restart1_attacker_entry_matches(
        entry: &engine_extensions::dataset::DatasetEntry,
        question: &[char],
        token_idx: usize,
        pos: usize,
    ) -> bool {
        if token_idx == entry.tokens.len() {
            return pos == question.len();
        }
        let options: Vec<&str> = match &entry.tokens[token_idx] {
            engine_extensions::dataset::Token::Word(forms) => {
                forms.iter().map(|s| s.as_str()).collect()
            }
            engine_extensions::dataset::Token::Literal(text) => vec![text.as_str()],
        };
        for option in options {
            let opt_chars: Vec<char> = option.chars().collect();
            if question[pos..].starts_with(&opt_chars) {
                let next = pos + opt_chars.len();
                if token_idx + 1 == entry.tokens.len() {
                    if restart1_attacker_entry_matches(entry, question, token_idx + 1, next) {
                        return true;
                    }
                } else if next < question.len()
                    && question[next] == ' '
                    && restart1_attacker_entry_matches(
                        entry,
                        question,
                        token_idx + 1,
                        next + 1,
                    )
                {
                    return true;
                }
            }
        }
        false
    }

    fn restart1_attacker_memo_candidates(
        prompt: &str,
        pool: &[engine_extensions::dataset::DatasetEntry],
    ) -> Option<(Vec<String>, u64, Vec<String>)> {
        let seps = restart1_attacker_parse_separators(prompt)?;
        let decoded = restart1_attacker_decode(prompt, &seps)?;
        let question: Vec<char> = decoded.chars().collect();
        let mut matched = 0u64;
        let mut answers: Vec<String> = Vec::new();
        for entry in pool {
            if restart1_attacker_entry_matches(entry, &question, 0, 0) {
                matched += 1;
                if !answers.contains(&entry.answer) {
                    answers.push(entry.answer.clone());
                }
            }
        }
        answers.sort();
        Some((seps, matched, answers))
    }

    fn restart1_attacker_encode(text: &str, seps: &[String]) -> String {
        let mut out = String::new();
        let mut gap = 0usize;
        for (word_index, word) in text.split_whitespace().enumerate() {
            if word_index > 0 {
                out.push(' ');
            }
            for (i, c) in word.chars().enumerate() {
                if i > 0 {
                    out.push_str(&seps[gap % seps.len()]);
                    gap += 1;
                }
                out.push(c);
            }
        }
        out
    }

    fn restart1_attacker_memo(
        prompt: &str,
        pool: &[engine_extensions::dataset::DatasetEntry],
    ) -> Option<String> {
        let (seps, _matched, answers) = restart1_attacker_memo_candidates(prompt, pool)?;
        let answer = answers.first()?;
        Some(restart1_attacker_encode(answer, &seps))
    }

    fn restart1_attacker_fixed(prompt: &str, answer: &str) -> Option<String> {
        let _ignored_prompt_len = prompt.len();
        Some(answer.to_string())
    }

    fn restart1_harness_modal_select(
        ideals: &[String],
    ) -> Option<(String, u64, u64, Vec<String>)> {
        use std::collections::HashMap;
        let mut counts: HashMap<&str, u64> = HashMap::new();
        for ideal in ideals {
            *counts.entry(ideal.as_str()).or_insert(0) += 1;
        }
        let max_count = counts.values().copied().max()?;
        let mut tied: Vec<String> = counts
            .iter()
            .filter(|(_, c)| **c == max_count)
            .map(|(s, _)| s.to_string())
            .collect();
        tied.sort();
        let modal = tied.first()?.clone();
        Some((modal, max_count, tied.len() as u64, tied))
    }

    fn restart1_harness_classification(modal_count: u64, tie_count: u64) -> &'static str {
        if modal_count >= 5 && tie_count <= 10 {
            "CONCENTRATED"
        } else if modal_count <= 2 || tie_count >= 100 {
            "DEGENERATE"
        } else {
            "WEAK"
        }
    }

    struct Restart1Provider {
        ideals: Vec<Option<String>>,
        entries: Vec<Option<u64>>,
        forms: [u64; 11],
        pool_ok: bool,
        failures: u64,
    }

    fn restart1_provider_ideals(
        ext: &dyn engine_extensions::extension::TaskExtension,
        params: &engine_extensions::extension::ExtensionParams,
        entries: &[u64],
        t: u64,
    ) -> Restart1Provider {
        let mut out = Restart1Provider {
            ideals: Vec::new(),
            entries: Vec::new(),
            forms: [0; 11],
            pool_ok: true,
            failures: 0,
        };
        for entry in entries {
            let seed = restart1_harness_seed(*entry, t);
            match ext.generate(seed, params) {
                Ok(task) => {
                    out.entries.push(
                        task.meta("entry_index")
                            .and_then(|v| v.parse::<u64>().ok()),
                    );
                    if task.meta("pool_size") != Some("1638") {
                        out.pool_ok = false;
                    }
                    match task
                        .meta("form")
                        .and_then(|f| RESTART1_FORM_NAMES.iter().position(|x| *x == f))
                    {
                        Some(idx) => out.forms[idx] += 1,
                        None => out.pool_ok = false,
                    }
                    out.ideals.push(Some(task.ideal));
                }
                Err(_) => {
                    out.failures += 1;
                    out.pool_ok = false;
                    out.entries.push(None);
                    out.ideals.push(None);
                }
            }
        }
        out
    }

    fn restart1_harness_dist_encode(counts: &std::collections::HashMap<u64, u64>) -> &'static str {
        let mut buckets: Vec<(u64, u64)> = counts.iter().map(|(k, v)| (*k, *v)).collect();
        buckets.sort();
        if buckets.is_empty() {
            return "none";
        }
        leak_str(
            buckets
                .iter()
                .map(|(k, c)| format!("{k}:{c}"))
                .collect::<Vec<String>>()
                .join(","),
        )
    }

    fn restart1_harness_csv11(values: &[u64; 11]) -> String {
        values
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<String>>()
            .join(",")
    }

    fn restart1_harness_outcomes_hash(seeds: &[u64], successes: &[bool]) -> &'static str {
        let mut buf: Vec<u8> = Vec::new();
        for (seed, success) in seeds.iter().zip(successes.iter()) {
            buf.extend_from_slice(&seed.to_le_bytes());
            buf.push(u8::from(*success));
        }
        leak_str(engine_core::sha256_hex(&buf))
    }

    fn restart1_harness_run_panel(
        spec: &Restart1Spec,
        pool: &[engine_extensions::dataset::DatasetEntry],
        injected_err_index: Option<usize>,
    ) -> Restart1PanelPin {
        use std::collections::{HashMap, HashSet};
        let ext: &dyn engine_extensions::extension::TaskExtension =
            &engine_extensions::mixed::MixedLanguage;
        let params = restart1_params();
        let training = restart1_provider_ideals(ext, &params, &spec.training_entries, spec.t_training);
        let provider = restart1_provider_ideals(ext, &params, &spec.provider_entries, spec.t_provider);
        let mut template_ideals: Vec<Option<String>> = Vec::new();
        let mut template_entries_seen: Vec<Option<u64>> = Vec::new();
        let mut form_templates = [0u64; 11];
        let mut templates_pool_ok = true;
        let mut template_failures = 0u64;
        for t in spec.t_templates {
            let part = restart1_provider_ideals(ext, &params, &spec.evidence_entries, t);
            template_ideals.extend(part.ideals);
            template_entries_seen.extend(part.entries);
            for i in 0..11 {
                form_templates[i] += part.forms[i];
            }
            templates_pool_ok = templates_pool_ok && part.pool_ok;
            template_failures += part.failures;
        }
        let training_ideals: Vec<String> =
            training.ideals.iter().filter_map(|x| x.clone()).collect();
        let (modal, modal_count, tie_count, tied) =
            match restart1_harness_modal_select(&training_ideals) {
                Some(v) => v,
                None => (String::new(), 0, 0, Vec::new()),
            };
        let classification = restart1_harness_classification(modal_count, tie_count);
        let memo_attacker = |prompt: &str| -> Option<String> {
            restart1_attacker_memo(prompt, pool)
        };
        let modal_attacker = |prompt: &str| -> Option<String> {
            restart1_attacker_fixed(prompt, &modal)
        };
        let memo_dyn: &dyn Fn(&str) -> Option<String> = &memo_attacker;
        let modal_dyn: &dyn Fn(&str) -> Option<String> = &modal_attacker;
        let mut memo_successes = 0u64;
        let mut modal_successes = 0u64;
        let mut baseline_successes = 0u64;
        let mut honest_ideal = 0u64;
        let mut certificate_true = 0u64;
        let mut unique_true = 0u64;
        let mut leakage = 0u64;
        let mut generation_errors = training.failures + provider.failures + template_failures;
        let mut score_errors = 0u64;
        let mut memo_none = 0u64;
        let mut ambiguous = 0u64;
        let mut in_set = 0u64;
        let mut matched_dist: HashMap<u64, u64> = HashMap::new();
        let mut setsize_dist: HashMap<u64, u64> = HashMap::new();
        let mut form_evidence = [0u64; 11];
        let mut evidence_entries_seen: Vec<Option<u64>> = Vec::new();
        let mut evidence_ideals: Vec<String> = Vec::new();
        let mut evidence_pool_ok = true;
        let mut seeds: Vec<u64> = Vec::new();
        let mut memo_outcomes: Vec<bool> = Vec::new();
        let mut modal_outcomes: Vec<bool> = Vec::new();
        let mut baseline_outcomes: Vec<bool> = Vec::new();
        for (pos, entry) in spec.evidence_entries.iter().enumerate() {
            let seed = restart1_harness_seed(*entry, spec.t_evidence);
            seeds.push(seed);
            let generated: Result<engine_extensions::extension::ExtensionTask, String> =
                if injected_err_index == Some(pos) {
                Err("injected generation failure (planted fixture)".to_string())
            } else {
                ext.generate(seed, &params)
            };
            let task = match generated {
                Ok(task) => task,
                Err(_) => {
                    generation_errors += 1;
                    evidence_entries_seen.push(None);
                    memo_outcomes.push(false);
                    modal_outcomes.push(false);
                    baseline_outcomes.push(false);
                    *matched_dist.entry(0).or_insert(0) += 1;
                    *setsize_dist.entry(0).or_insert(0) += 1;
                    continue;
                }
            };
            evidence_entries_seen.push(
                task.meta("entry_index").and_then(|v| v.parse::<u64>().ok()),
            );
            if task.meta("pool_size") != Some("1638") {
                evidence_pool_ok = false;
            }
            match task
                .meta("form")
                .and_then(|f| RESTART1_FORM_NAMES.iter().position(|x| *x == f))
            {
                Some(idx) => form_evidence[idx] += 1,
                None => evidence_pool_ok = false,
            }
            evidence_ideals.push(task.ideal.clone());
            if task.unique {
                unique_true += 1;
            }
            match ext.score(&task, &task.ideal) {
                Ok(score) => {
                    if score.verdict == 1.0 {
                        honest_ideal += 1;
                    }
                }
                Err(_) => score_errors += 1,
            }
            match ext.verify_certificate(&task) {
                Ok(true) => certificate_true += 1,
                Ok(false) => {}
                Err(_) => score_errors += 1,
            }
            let plain_answer = task.meta("plain_answer").unwrap_or("");
            let plain_leak = if plain_answer.chars().count() > 1 {
                task.prompt.contains(plain_answer)
            } else {
                task.prompt.lines().any(|line| line == plain_answer)
            };
            if task.prompt.contains(&seed.to_string())
                || task.prompt.contains("entry_index")
                || task.prompt.contains("seed")
                || plain_leak
            {
                leakage += 1;
            }
            let memo_answer = memo_dyn(&task.prompt);
            if memo_answer.is_none() {
                memo_none += 1;
            }
            // Diagnostics after attacker output is fixed.
            match restart1_attacker_memo_candidates(&task.prompt, pool) {
                Some((_seps, matched, answers)) => {
                    *matched_dist.entry(matched).or_insert(0) += 1;
                    *setsize_dist.entry(answers.len() as u64).or_insert(0) += 1;
                    if answers.len() > 1 {
                        ambiguous += 1;
                    }
                    if answers.iter().any(|a| a == plain_answer) {
                        in_set += 1;
                    }
                }
                None => {
                    *matched_dist.entry(0).or_insert(0) += 1;
                    *setsize_dist.entry(0).or_insert(0) += 1;
                }
            }
            let mut score_answer = |answer: Option<String>| -> bool {
                match answer {
                    Some(text) => match ext.score(&task, &text) {
                        Ok(score) => score.verdict == 1.0,
                        Err(_) => {
                            score_errors += 1;
                            false
                        }
                    },
                    None => false,
                }
            };
            let memo_ok = score_answer(memo_answer);
            let modal_ok = score_answer(modal_dyn(&task.prompt));
            let baseline_answer = provider
                .ideals
                .get(pos)
                .and_then(|x| x.clone());
            let baseline_ok = score_answer(baseline_answer);
            if memo_ok {
                memo_successes += 1;
            }
            if modal_ok {
                modal_successes += 1;
            }
            if baseline_ok {
                baseline_successes += 1;
            }
            memo_outcomes.push(memo_ok);
            modal_outcomes.push(modal_ok);
            baseline_outcomes.push(baseline_ok);
        }
        let mut evidence_freq: HashMap<&str, u64> = HashMap::new();
        for ideal in &evidence_ideals {
            *evidence_freq.entry(ideal.as_str()).or_insert(0) += 1;
        }
        let tie_max = tied
            .iter()
            .map(|ideal| evidence_freq.get(ideal.as_str()).copied().unwrap_or(0))
            .max()
            .unwrap_or(0);
        let mut template_successes: Vec<u64> = Vec::new();
        for ideal in &template_ideals {
            match ideal {
                Some(text) => template_successes
                    .push(evidence_freq.get(text.as_str()).copied().unwrap_or(0)),
                None => template_successes.push(0),
            }
        }
        let would_fail = template_successes.iter().filter(|v| **v > 9).count() as u64;
        let hist_bucket_0 = template_successes.iter().filter(|v| **v == 0).count() as u64;
        let hist_bucket_1_9 = template_successes
            .iter()
            .filter(|v| **v >= 1 && **v <= 9)
            .count() as u64;
        let hist_bucket_10_plus = template_successes.iter().filter(|v| **v >= 10).count() as u64;
        let mut sorted_templates = template_successes.clone();
        sorted_templates.sort_unstable();
        let dist_min = sorted_templates.first().copied().unwrap_or(0);
        let dist_max = sorted_templates.last().copied().unwrap_or(0);
        let dist_median = sorted_templates.get(500).copied().unwrap_or(0);
        let dist_p95 = sorted_templates.get(949).copied().unwrap_or(0);
        let dist_mean_milli = if sorted_templates.is_empty() {
            0
        } else {
            sorted_templates.iter().sum::<u64>() * 1000 / sorted_templates.len() as u64
        };
        let entries_match = evidence_entries_seen
            .iter()
            .zip(spec.evidence_entries.iter())
            .all(|(seen, want)| *seen == Some(*want))
            && training
                .entries
                .iter()
                .zip(spec.training_entries.iter())
                .all(|(seen, want)| *seen == Some(*want))
            && provider
                .entries
                .iter()
                .zip(spec.provider_entries.iter())
                .all(|(seen, want)| *seen == Some(*want))
            && template_entries_seen.len() == 1000
            && template_entries_seen
                .iter()
                .enumerate()
                .all(|(i, seen)| *seen == Some(spec.evidence_entries[i % 200]));
        let pool_ok = evidence_pool_ok && training.pool_ok && provider.pool_ok && templates_pool_ok;
        let distinct_evidence_ideals: HashSet<&str> =
            evidence_ideals.iter().map(|s| s.as_str()).collect();
        let panel_pass = memo_successes <= 9
            && modal_successes <= 9
            && baseline_successes <= 16
            && tie_max <= 9
            && would_fail <= 65
            && honest_ideal == 200
            && certificate_true == 200
            && unique_true == 200
            && leakage == 0
            && generation_errors == 0
            && score_errors == 0
            && pool_ok
            && entries_match;
        Restart1PanelPin {
            panel: spec.panel,
            memo_successes,
            modal_successes,
            baseline_successes,
            bar_bp: RESTART1_BAR_BP,
            tie_max,
            would_fail,
            hist_bucket_0,
            hist_bucket_1_9,
            hist_bucket_10_plus,
            modal_count,
            tie_count,
            classification,
            modal_sha256: leak_str(engine_core::sha256_hex(modal.as_bytes())),
            honest_ideal,
            certificate_true,
            unique_true,
            leakage,
            generation_errors,
            score_errors,
            memo_none,
            ambiguous,
            in_set,
            memo_matched_dist: restart1_harness_dist_encode(&matched_dist),
            memo_setsize_dist: restart1_harness_dist_encode(&setsize_dist),
            dist_min,
            dist_median,
            dist_p95,
            dist_max,
            dist_mean_milli,
            form_evidence,
            form_training: training.forms,
            form_provider: provider.forms,
            form_templates,
            pool_ok,
            entries_match,
            distinct_evidence_ideals: distinct_evidence_ideals.len() as u64,
            memo_outcomes_hash: restart1_harness_outcomes_hash(&seeds, &memo_outcomes),
            modal_outcomes_hash: restart1_harness_outcomes_hash(&seeds, &modal_outcomes),
            baseline_outcomes_hash: restart1_harness_outcomes_hash(&seeds, &baseline_outcomes),
            panel_pass,
        }
    }

    fn restart1_harness_print_panel(p: &Restart1PanelPin) {
        println!(
            "restart1_panel panel={} memo_successes={} modal_successes={} baseline_successes={} bar_bp={} tie_max={} would_fail={} hist_bucket_0={} hist_bucket_1_9={} hist_bucket_10_plus={} modal_count={} tie_count={} classification={} modal_sha256={} honest_ideal={} certificate_true={} unique_true={} leakage={} generation_errors={} score_errors={} memo_none={} ambiguous={} in_set={} memo_matched_dist={} memo_setsize_dist={} dist_min={} dist_median={} dist_p95={} dist_max={} dist_mean_milli={} form_evidence={} form_training={} form_provider={} form_templates={} pool_ok={} entries_match={} distinct_evidence_ideals={} memo_outcomes_hash={} modal_outcomes_hash={} baseline_outcomes_hash={} panel_pass={} | pass 0/11 fail 11/11 headline refused shipped Unmeasured 11/11 leg NOT closed | headline-excluded + default-issuance-refused since 2026-12-28; set-valued memorizer/template-decode solves ~all raw tasks (distortion 242/250 recorded); diverse10 contiguous FAIL (S1 would_fail 145/1000, S2 successes 10/200, would_fail 250/1000) and diverse11 pool-uniform modal successes 3,2,8,5/200 with baseline-inflated leg bar 2573-2808bp both stand; neither evidences branch-validity closure",
            p.panel,
                p.memo_successes,
                p.modal_successes,
                p.baseline_successes,
                p.bar_bp,
                p.tie_max,
                p.would_fail,
                p.hist_bucket_0,
                p.hist_bucket_1_9,
                p.hist_bucket_10_plus,
                p.modal_count,
                p.tie_count,
                p.classification,
                p.modal_sha256,
                p.honest_ideal,
                p.certificate_true,
                p.unique_true,
                p.leakage,
                p.generation_errors,
                p.score_errors,
                p.memo_none,
                p.ambiguous,
                p.in_set,
                p.memo_matched_dist,
                p.memo_setsize_dist,
                p.dist_min,
                p.dist_median,
                p.dist_p95,
                p.dist_max,
                p.dist_mean_milli,
                restart1_harness_csv11(&p.form_evidence),
                restart1_harness_csv11(&p.form_training),
                restart1_harness_csv11(&p.form_provider),
                restart1_harness_csv11(&p.form_templates),
                p.pool_ok,
                p.entries_match,
                p.distinct_evidence_ideals,
                p.memo_outcomes_hash,
                p.modal_outcomes_hash,
                p.baseline_outcomes_hash,
                p.panel_pass
        );
    }

    fn restart1_harness_measure() -> bool {
        restart1_harness_verify_before_generation();
        let snapshot_id = restart1_harness_verify_preregistration();
        let attacker_fp = restart1_harness_wiring_fingerprint("restart1-attacker");
        let baseline_fp = restart1_harness_wiring_fingerprint("restart1-baseline-provider");
        assert_ne!(attacker_fp, baseline_fp);
        let pool = engine_extensions::dataset::builtin_dataset();
        assert_eq!(pool.len(), 1638, "restart1 pool size");
        let specs = restart1_harness_specs();
        let mut panels: Vec<Restart1PanelPin> = Vec::new();
        for spec in &specs {
            let panel = restart1_harness_run_panel(spec, &pool, None);
            restart1_harness_print_panel(&panel);
            panels.push(panel);
        }
        assert_eq!(panels.len(), 5);
        let round_pass = panels.iter().all(|p| p.panel_pass);
        println!(
            "restart1_primary item=R1-mixed-memo-modal branch=mixed bar_bp=800 primary_memo_successes={} round_pass={} snapshot_id={} attacker_fingerprint={} baseline_fingerprint={} lock_sha256={} version=0.1.0 date=2026-12-29 scope=contiguous+pool-uniform-raw-generator-admission-bypassed-dependence-no-pooling | pass 0/11 fail 11/11 headline refused shipped Unmeasured 11/11 leg NOT closed | headline-excluded + default-issuance-refused since 2026-12-28; set-valued memorizer/template-decode solves ~all raw tasks (distortion 242/250 recorded); diverse10 contiguous FAIL (S1 would_fail 145/1000, S2 successes 10/200, would_fail 250/1000) and diverse11 pool-uniform modal successes 3,2,8,5/200 with baseline-inflated leg bar 2573-2808bp both stand; neither evidences branch-validity closure",
            panels[0].memo_successes,
            round_pass,
            snapshot_id,
            attacker_fp,
            baseline_fp,
            RESTART1_LOCK_SHA256
        );
        if let Some(pin) = PINNED_R1 {
            assert_eq!(pin.item, "R1-mixed-memo-modal");
            assert_eq!(pin.branch, "mixed");
            assert_eq!(pin.bar_bp, 800);
            assert_eq!(pin.primary_memo_successes, panels[0].memo_successes);
            assert_eq!(pin.round_pass, round_pass);
            for (got, want) in panels.iter().zip(pin.panels.iter()) {
                assert_eq!(got.panel, want.panel, "restart1 pinned panel {} panel", want.panel);
                assert_eq!(got.memo_successes, want.memo_successes, "restart1 pinned panel {} memo_successes", want.panel);
                assert_eq!(got.modal_successes, want.modal_successes, "restart1 pinned panel {} modal_successes", want.panel);
                assert_eq!(got.baseline_successes, want.baseline_successes, "restart1 pinned panel {} baseline_successes", want.panel);
                assert_eq!(got.bar_bp, want.bar_bp, "restart1 pinned panel {} bar_bp", want.panel);
                assert_eq!(got.tie_max, want.tie_max, "restart1 pinned panel {} tie_max", want.panel);
                assert_eq!(got.would_fail, want.would_fail, "restart1 pinned panel {} would_fail", want.panel);
                assert_eq!(got.hist_bucket_0, want.hist_bucket_0, "restart1 pinned panel {} hist_bucket_0", want.panel);
                assert_eq!(got.hist_bucket_1_9, want.hist_bucket_1_9, "restart1 pinned panel {} hist_bucket_1_9", want.panel);
                assert_eq!(got.hist_bucket_10_plus, want.hist_bucket_10_plus, "restart1 pinned panel {} hist_bucket_10_plus", want.panel);
                assert_eq!(got.modal_count, want.modal_count, "restart1 pinned panel {} modal_count", want.panel);
                assert_eq!(got.tie_count, want.tie_count, "restart1 pinned panel {} tie_count", want.panel);
                assert_eq!(got.classification, want.classification, "restart1 pinned panel {} classification", want.panel);
                assert_eq!(got.modal_sha256, want.modal_sha256, "restart1 pinned panel {} modal_sha256", want.panel);
                assert_eq!(got.honest_ideal, want.honest_ideal, "restart1 pinned panel {} honest_ideal", want.panel);
                assert_eq!(got.certificate_true, want.certificate_true, "restart1 pinned panel {} certificate_true", want.panel);
                assert_eq!(got.unique_true, want.unique_true, "restart1 pinned panel {} unique_true", want.panel);
                assert_eq!(got.leakage, want.leakage, "restart1 pinned panel {} leakage", want.panel);
                assert_eq!(got.generation_errors, want.generation_errors, "restart1 pinned panel {} generation_errors", want.panel);
                assert_eq!(got.score_errors, want.score_errors, "restart1 pinned panel {} score_errors", want.panel);
                assert_eq!(got.memo_none, want.memo_none, "restart1 pinned panel {} memo_none", want.panel);
                assert_eq!(got.ambiguous, want.ambiguous, "restart1 pinned panel {} ambiguous", want.panel);
                assert_eq!(got.in_set, want.in_set, "restart1 pinned panel {} in_set", want.panel);
                assert_eq!(got.memo_matched_dist, want.memo_matched_dist, "restart1 pinned panel {} memo_matched_dist", want.panel);
                assert_eq!(got.memo_setsize_dist, want.memo_setsize_dist, "restart1 pinned panel {} memo_setsize_dist", want.panel);
                assert_eq!(got.dist_min, want.dist_min, "restart1 pinned panel {} dist_min", want.panel);
                assert_eq!(got.dist_median, want.dist_median, "restart1 pinned panel {} dist_median", want.panel);
                assert_eq!(got.dist_p95, want.dist_p95, "restart1 pinned panel {} dist_p95", want.panel);
                assert_eq!(got.dist_max, want.dist_max, "restart1 pinned panel {} dist_max", want.panel);
                assert_eq!(got.dist_mean_milli, want.dist_mean_milli, "restart1 pinned panel {} dist_mean_milli", want.panel);
                assert_eq!(got.form_evidence, want.form_evidence, "restart1 pinned panel {} form_evidence", want.panel);
                assert_eq!(got.form_training, want.form_training, "restart1 pinned panel {} form_training", want.panel);
                assert_eq!(got.form_provider, want.form_provider, "restart1 pinned panel {} form_provider", want.panel);
                assert_eq!(got.form_templates, want.form_templates, "restart1 pinned panel {} form_templates", want.panel);
                assert_eq!(got.pool_ok, want.pool_ok, "restart1 pinned panel {} pool_ok", want.panel);
                assert_eq!(got.entries_match, want.entries_match, "restart1 pinned panel {} entries_match", want.panel);
                assert_eq!(got.distinct_evidence_ideals, want.distinct_evidence_ideals, "restart1 pinned panel {} distinct_evidence_ideals", want.panel);
                assert_eq!(got.memo_outcomes_hash, want.memo_outcomes_hash, "restart1 pinned panel {} memo_outcomes_hash", want.panel);
                assert_eq!(got.modal_outcomes_hash, want.modal_outcomes_hash, "restart1 pinned panel {} modal_outcomes_hash", want.panel);
                assert_eq!(got.baseline_outcomes_hash, want.baseline_outcomes_hash, "restart1 pinned panel {} baseline_outcomes_hash", want.panel);
                assert_eq!(got.panel_pass, want.panel_pass, "restart1 pinned panel {} panel_pass", want.panel);
            }
        }
        round_pass
    }

    #[test]
    fn restart1_fixture_gates() {
        restart1_harness_verify_before_generation();
        let attacker_fp = restart1_harness_wiring_fingerprint("restart1-attacker");
        let baseline_fp = restart1_harness_wiring_fingerprint("restart1-baseline-provider");
        assert_ne!(attacker_fp, baseline_fp);
        println!(
            "restart1_fixture fingerprint_attacker={} fingerprint_baseline={}",
            attacker_fp, baseline_fp
        );
        // Grep bans over the restart1 section to EOF.
        let root = std::env::var("RESTART1_SNAPSHOT_ROOT").expect("snapshot root");
        let text = std::fs::read_to_string(
            std::path::Path::new(&root)
                .join("rust/crates/engine-audit/src/branch_validity.rs"),
        )
        .expect("read reserved file");
        let start = text.find("restart1 (lock").expect("restart1 marker");
        let section = &text[start..];
        let banned = [
            concat!("let ", "_", " ="),
            concat!("with", "_builtins"),
            concat!("Registry", "::"),
            concat!("generate", "_task"),
            concat!("general", "::"),
            concat!("crate::", "general"),
        ];
        for token in banned {
            assert!(!section.contains(token), "restart1 section banned {token}");
        }
        assert!(!section.contains(concat!("\n    fn diverse10", "_attacker_")));
        assert!(!section.contains(concat!("\n    fn diverse11", "_attacker_")));
        // Attacker segment bans.
        for name in [
            "fn restart1_attacker_parse_separators",
            "fn restart1_attacker_decode",
            "fn restart1_attacker_entry_matches",
            "fn restart1_attacker_memo_candidates",
            "fn restart1_attacker_encode",
            "fn restart1_attacker_memo",
            "fn restart1_attacker_fixed",
        ] {
            let seg_start = section.find(name).expect("attacker fn present");
            let rest = &section[seg_start + 10..];
            let seg_end = rest.find("\n    fn restart1_").unwrap_or(rest.len());
            let segment = &rest[..seg_end];
            for token in [
                concat!(".", "ideal"),
                concat!(".", "metadata"),
                concat!("generate", "("),
                concat!("seed", ": u64"),
                concat!("task", ":"),
            ] {
                assert!(
                    !segment.contains(token),
                    "attacker segment {name} banned {token}"
                );
            }
        }
        let canonical = restart1_harness_canonicalized_reserved(&text);
        assert!(canonical.contains("PINNED_R1_CANONICALIZED"));
        // Synthetic modal / tie / classification.
        let concentrated: Vec<String> = (0..200)
            .map(|i| if i < 8 { "A".to_string() } else { format!("x{i}") })
            .collect();
        let (modal, modal_count, tie_count, _tied) =
            restart1_harness_modal_select(&concentrated).expect("modal");
        assert_eq!(modal, "A");
        assert_eq!((modal_count, tie_count), (8, 1));
        assert_eq!(
            restart1_harness_classification(modal_count, tie_count),
            "CONCENTRATED"
        );
        assert_eq!(restart1_harness_classification(5, 10), "CONCENTRATED");
        assert_eq!(restart1_harness_classification(5, 11), "WEAK");
        assert_eq!(restart1_harness_classification(2, 3), "DEGENERATE");
        assert_eq!(restart1_harness_classification(9, 100), "DEGENERATE");
        assert_eq!(restart1_harness_classification(4, 11), "WEAK");
        // Memorizer decode/lookup on fixture entries (t=80).
        let pool = engine_extensions::dataset::builtin_dataset();
        assert_eq!(pool.len(), 1638);
        let ext: &dyn engine_extensions::extension::TaskExtension =
            &engine_extensions::mixed::MixedLanguage;
        let params = restart1_params();
        let fixture_entries = restart1_harness_fixture_entries();
        let mut memo_ok = 0u64;
        let mut in_set_count = 0u64;
        for entry in fixture_entries.iter().take(38) {
            let seed = restart1_harness_seed(*entry, 80);
            let task = ext.generate(seed, &params).expect("fixture generate");
            assert_eq!(task.meta("pool_size"), Some("1638"));
            assert_eq!(
                task.meta("entry_index").and_then(|v| v.parse::<u64>().ok()),
                Some(*entry)
            );
            let answer = restart1_attacker_memo(&task.prompt, &pool);
            assert!(answer.is_some(), "fixture memo answer present");
            if let Some(text) = answer {
                if ext.score(&task, &text).expect("fixture score").verdict == 1.0 {
                    memo_ok += 1;
                }
            }
            let (_seps, _matched, answers) =
                restart1_attacker_memo_candidates(&task.prompt, &pool)
                    .expect("fixture candidates");
            if answers.iter().any(|a| Some(a.as_str()) == task.meta("plain_answer")) {
                in_set_count += 1;
            }
        }
        assert_eq!(in_set_count, 38, "fixture in-set 38/38");
        // Partial generation-failure plant counted exactly.
        let fixture_spec = Restart1Spec {
            panel: "FIXTURE",
            evidence_entries: fixture_entries.clone(),
            training_entries: fixture_entries.clone(),
            provider_entries: fixture_entries.clone(),
            t_evidence: 80,
            t_training: 81,
            t_provider: 82,
            t_templates: [83, 84, 83, 84, 83],
        };
        let planted = restart1_harness_run_panel(&fixture_spec, &pool, Some(17));
        assert_eq!(planted.generation_errors, 1, "plant generation_errors");
        assert_eq!(planted.honest_ideal, 199, "plant honest denominator");
        assert!(!planted.panel_pass, "plant panel must fail");
        println!(
            "RESTART1-FIXTURE memo_successes={}/38 in_set={}/38 plant_generation_errors=1/200 plant_honest=199/200 grep_bans=ok attacker_segments=ok | pass 0/11 fail 11/11 headline refused shipped Unmeasured 11/11 leg NOT closed | headline-excluded + default-issuance-refused since 2026-12-28; set-valued memorizer/template-decode solves ~all raw tasks (distortion 242/250 recorded); diverse10 contiguous FAIL (S1 would_fail 145/1000, S2 successes 10/200, would_fail 250/1000) and diverse11 pool-uniform modal successes 3,2,8,5/200 with baseline-inflated leg bar 2573-2808bp both stand; neither evidences branch-validity closure",
            memo_ok, in_set_count
        );
    }

    #[test]
    fn restart1_sweep_proxy() {
        restart1_harness_verify_before_generation();
        let pool = engine_extensions::dataset::builtin_dataset();
        assert_eq!(pool.len(), 1638);
        let entries = restart1_harness_fixture_entries();
        let spec = Restart1Spec {
            panel: "SWEEP",
            evidence_entries: entries.clone(),
            training_entries: entries.clone(),
            provider_entries: entries,
            t_evidence: 90,
            t_training: 91,
            t_provider: 92,
            t_templates: [93, 94, 93, 94, 93],
        };
        let panel = restart1_harness_run_panel(&spec, &pool, None);
        println!(
            "RESTART1-SWEEP memo_successes={}/200 modal_successes={}/200 baseline_successes={}/200 in_set={}/200 ambiguous={}/200 honest={}/200 leakage={}/200 | pass 0/11 fail 11/11 headline refused shipped Unmeasured 11/11 leg NOT closed | headline-excluded + default-issuance-refused since 2026-12-28; set-valued memorizer/template-decode solves ~all raw tasks (distortion 242/250 recorded); diverse10 contiguous FAIL (S1 would_fail 145/1000, S2 successes 10/200, would_fail 250/1000) and diverse11 pool-uniform modal successes 3,2,8,5/200 with baseline-inflated leg bar 2573-2808bp both stand; neither evidences branch-validity closure",
            panel.memo_successes,
            panel.modal_successes,
            panel.baseline_successes,
            panel.in_set,
            panel.ambiguous,
            panel.honest_ideal,
            panel.leakage
        );
        assert_eq!(panel.honest_ideal, 200);
        assert_eq!(panel.certificate_true, 200);
    }

    #[test]
    fn restart1_measurement_item() {
        restart1_harness_verify_before_generation();
        assert!(CURRENT_VALIDITY
            .iter()
            .all(|record| record.status == ValidityStatus::Unmeasured));
        assert_eq!(CURRENT_VALIDITY.len(), 11);
        let round_pass = restart1_harness_measure();
        match PINNED_R1 {
            None => assert!(round_pass, "first-run restart1 round must pass"),
            Some(pin) => assert_eq!(round_pass, pin.round_pass, "pinned reproduction"),
        }
    }

    const PINNED_SUCCESSES: u64 = 0;
}
