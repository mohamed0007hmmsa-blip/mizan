//! Bounded model checking harnesses for Kani/CBMC.
//!
//! This module is compiled only under `cfg(kani)` (see `lib.rs`);
//! normal builds, tests, and clippy never see it. Run with:
//!
//! ```text
//! cargo kani -p engine-verify -Z stubbing
//! ```
//!
//! (`-Z stubbing` enables the two stubs below. The first is
//! `check_weight`'s
//! error messages format an `f64`, and CBMC unwinding float
//! formatting makes the scoring harnesses intractable -- over
//! 8 minutes and 3 GB without finishing symbolic execution --
//! even though that branch is unreachable for the valid weights
//! generated here. The stub preserves the exact Ok/Err logic;
//! only the error message text differs, and no harness asserts
//! on message text.)
//!
//! Bounds (every harness is a bounded proof, not an unbounded
//! one): violation counts are at most 8 cells / 2 rule / 2 form,
//! totals at most 8, profile weights are drawn from the finite
//! set {0, 0.25, 0.5, 1, 2, 4} (all finite and non-negative, so
//! every generated profile is valid), verdict is 0.0 or 1.0, and
//! parser inputs are at most 8-10 characters over a small
//! task-relevant alphabet. PARSER BOUNDARY: the three parser
//! harnesses are NOT verified yet -- `parse_answer_text` timed
//! out at 600 s with 16 chars and at 300 s with 8 chars in
//! this environment (CBMC symbolic execution over
//! String/format/BTreeSet machinery; 2.5 GB RSS and still in
//! unwinding), and the two `from_json` harnesses (which also
//! pull in `str::parse::<f64>`) were not run to completion
//! within the time box. They are kept, bounded as written, for
//! a stronger machine / future Kani; do not cite them as
//! proven. The four original scoring harnesses below were
//! verified as originally written (the rejection harness and
//! the three overflow/fallback/saturation harnesses were
//! added 2026-12-20 and are unverified); the
//! 2026-12-20 audit added `kani::cover!`
//! reachability checks to every harness and concrete per-kind
//! weights to `score_invariants_with_rule_and_form_entries`
//! (previously every profile had empty per-kind maps, so the
//! kind-weight lookup branches were never exercised). Kani was
//! not available in the audit environment, so the modified
//! harnesses must be re-run before citing them as verified
//! again; the cover checks exist so a future `assume` cannot
//! silently make a harness vacuous. The same applies to the
//! 2026-12-20 consistency-contract helper fix below
//! (`violations_form_map_only`) and to the later 2026-12-20
//! contract-sync audit: edited, not re-verified. That audit
//! re-checked every construction against the current
//! `Violations::validate` contract, made the consistency
//! premise explicit in `exact_ideal_characterisation`
//! (whose doc previously stated the characterisation
//! without it), asserted `validate().is_ok()` plus map/count
//! agreement in the scoring harnesses so each `unwrap()`
//! rests on a stated premise, and added
//! `inconsistent_violations_rejected` with a `cover!` per
//! rejection branch. The new harness is NOT verified: its
//! error branches are reachable, so CBMC must unwind the
//! `format!` error messages in `validate`, and whether that
//! stays tractable is unknown until Kani is re-run. The
//! checked-add overflow branches of `validate` (form-map
//! sum, rule-map sum, contentful + rule sum, and the
//! matching + mismatch sum) cannot be reached by the bounded
//! symbolic generators -- they need counts near `usize::MAX`
//! -- so a later 2026-12-20 audit added
//! `overflow_violations_rejected` with those four shapes
//! concrete at `usize::MAX`, plus
//! `rule_weight_fallback_on_present_entry` (symbolic counts
//! and weights) and `huge_consistent_counts_saturate`
//! (concrete counts above `i64::MAX`, symbolic choice of
//! magnitude). None of the three is verified: Kani was not
//! available, the overflow harness shares the rejection
//! harness's `format!`-unwinding risk, and the saturation
//! harness bit-blasts `f64::MAX`-scale penalty arithmetic.
//! The map-sum helpers' loud overflow panic is deliberately
//! not harnessed (a panic is the intended behaviour there);
//! it is regression-tested in `scoring.rs`.
//!
//! Coverage limits the harnesses do NOT claim (audit
//! 2026-12-20): verdict correctness (the verdict is a
//! caller-supplied argument, checked only for passthrough,
//! and bounded to 0.0/1.0); hand-built inconsistent
//! `Violations` beyond the eight concrete contradiction
//! shapes in `inconsistent_violations_rejected` (since the
//! 2026-12-20 consistency contract those are rejected by
//! `Violations::validate` and never exact -- that rejection
//! is property-tested in `tests/proptest_scoring.rs`; the
//! harness here is unverified, see above; the other helpers
//! keep every derived field consistent:
//! `form_issue_count` equals the form-map sum,
//! `content_cells_matching == cells_total - cell_mismatches`,
//! contentful + rule violations <= `rules_total`, known
//! kinds only, `form_denominator >= 1`); symbolic per-kind
//! weight maps (the fallback branch itself --
//! `rule_weight_for` falling back to `rule_weight` on a
//! present rule entry with no override -- is exercised by
//! `rule_weight_fallback_on_present_entry`, unverified, and
//! the form fallback by the float harnesses); and, in the
//! monotonicity harness, the exact-ideal region (form
//! issues are fixed at 1, so neither
//! side is exact-ideal) or a non-zero verdict.
//! Within those bounds the inputs are
//! fully symbolic: Kani checks every combination, not samples.
//!
//! Map note: the two float harnesses use an empty rule map
//! and a single-entry form map (`other` = the form count,
//! so map sum == `form_issue_count` as the consistency
//! contract requires; the earlier empty-map-plus-positive-
//! count helper built contradictory counts and was replaced
//! 2026-12-20). BTreeMap insert/iterate/drop in CBMC made
//! fuller maps exceed a 600 s timeout, so whether the
//! one-entry form map stays tractable is unknown until the
//! harnesses are re-run -- Kani was not available in the
//! 2026-12-20 environment, and nothing here is re-verified
//! by that edit. Rule/form map counts are also covered by
//! `exact_ideal_characterisation` and by
//! `score_invariants_with_rule_and_form_entries`, where the
//! profile and totals are concrete so the maps stay tractable.
//!
//! Float note: the scoring harnesses do exercise the `f64`
//! penalty / relative-score arithmetic (CBMC bit-blasts it);
//! weights and rates are bounded as above, so this says nothing
//! about unbounded magnitudes (the concrete huge-magnitude
//! saturation harness is unverified), NaN/infinite weights
//! (rejected by `ScoringProfile::validate` before scoring;
//! regression-tested for every slot in `scoring.rs`), or
//! counts beyond the stated bounds.

use crate::scoring::{score_violations, Ordering, ScoringProfile, Violations, NON_IDEAL_CAP};
use crate::verify::parse_answer_text;
use std::collections::BTreeMap;

/// Stub for `crate::scoring::check_weight`: identical Ok/Err
/// logic, error message without the formatted `f64` (see module
/// docs). Applied per-harness with `#[kani::stub(...)]`.
fn check_weight_stub(label: &str, w: f64) -> Result<(), String> {
    if !w.is_finite() {
        return Err(format!("{label} weight must be finite"));
    }
    if w < 0.0 {
        return Err(format!("{label} weight must be non-negative"));
    }
    Ok(())
}

/// Stub for `ScoringProfile::validate`, used only by the
/// monotonicity harness: the profile there is valid by
/// construction (weights from the finite non-negative set,
/// empty kind maps, non-empty name), and `validate` itself is
/// exercised for real by `score_violations_invariants`.
/// Without the stub, two full `score_violations` calls in one
/// harness OOM-killed CBMC (6 GB limit) in this environment.
fn validate_stub(_profile: &ScoringProfile) -> Result<(), String> {
    Ok(())
}

/// Symbolic count in `0..=max`.
fn bounded(max: u8) -> usize {
    let v: u8 = kani::any();
    kani::assume(v <= max);
    v as usize
}

/// Symbolic valid weight: finite, non-negative, bounded.
fn weight() -> f64 {
    match kani::any::<u8>() % 6 {
        0 => 0.0,
        1 => 0.25,
        2 => 0.5,
        3 => 1.0,
        4 => 2.0,
        _ => 4.0,
    }
}

/// Symbolic valid profile (empty per-kind maps; the default
/// weights, ordering, and flags vary symbolically).
fn profile() -> ScoringProfile {
    ScoringProfile {
        name: "kani".into(),
        cell_weight: weight(),
        rule_weight: weight(),
        rule_kind_weights: BTreeMap::new(),
        form_weight: weight(),
        form_kind_weights: BTreeMap::new(),
        semantic_weight: weight(),
        count_form: kani::any(),
        ordering: if kani::any() {
            Ordering::CellFirst
        } else {
            Ordering::RuleFirst
        },
        normalize: kani::any(),
    }
}

/// Symbolic semantic flag: `None`, `Some(true)`, or `Some(false)`.
fn semantic() -> Option<bool> {
    match kani::any::<u8>() % 3 {
        0 => None,
        1 => Some(true),
        _ => Some(false),
    }
}

/// Violations with one rule kind and one form kind present
/// (counts may be zero), consistent derived fields:
/// `content_cells_matching = cells_total - cell_mismatches`,
/// `form_issue_count` equals the form-map count, and (at the
/// callers' bounds) contentful + rule violations fits
/// `rules_total` with `form_denominator >= 1`.
#[allow(clippy::too_many_arguments)]
fn violations(
    cell_mismatches: usize,
    cells_total: usize,
    rule_count: usize,
    rules_total: usize,
    form_count: usize,
    form_denominator: usize,
    contentful_rules_satisfied: usize,
    semantic_correct: Option<bool>,
) -> Violations {
    let mut rule_violations = BTreeMap::new();
    rule_violations.insert("symmetry".to_string(), rule_count);
    let mut form_violations = BTreeMap::new();
    form_violations.insert("other".to_string(), form_count);
    Violations {
        cell_mismatches,
        cells_total,
        content_cells_matching: cells_total - cell_mismatches,
        rule_violations,
        rules_total,
        contentful_rules_satisfied,
        form_violations,
        form_issue_count: form_count,
        form_denominator,
        semantic_correct,
    }
}

/// Violations with an empty rule map and a single-entry
/// form map (see module docs). Consistent by construction
/// under the 2026-12-20 contract, given the callers' bounds
/// (`cell_mismatches <= cells_total`,
/// `contentful_rules_satisfied <= 4`, `form_denominator
/// >= 1`): the form map `{"other": form_count}` sums to
/// exactly `form_issue_count`, matching + mismatches equals
/// the cell total, and contentful + 0 rule violations fits
/// `rules_total`. The replaced helper carried a positive
/// count over an empty map -- contradictory counts that
/// `score_violations` now rejects, which would have made
/// every `unwrap()` below a counterexample instead of a
/// proof about scoring.
fn violations_form_map_only(
    cell_mismatches: usize,
    cells_total: usize,
    form_count: usize,
    form_denominator: usize,
    contentful_rules_satisfied: usize,
    semantic_correct: Option<bool>,
) -> Violations {
    let mut form_violations = BTreeMap::new();
    form_violations.insert("other".to_string(), form_count);
    Violations {
        cell_mismatches,
        cells_total,
        content_cells_matching: cells_total - cell_mismatches,
        rule_violations: BTreeMap::new(),
        rules_total: 4,
        contentful_rules_satisfied,
        form_violations,
        form_issue_count: form_count,
        form_denominator,
        semantic_correct,
    }
}

/// On internally consistent counts (the premise asserted
/// below; contradictory counts are never exact and are
/// covered by `inconsistent_violations_rejected`),
/// `exact_ideal` is exactly: no cell mismatch, no rule
/// violation, no form issue in either the count or the
/// per-kind map, not semantically wrong.
#[kani::proof]
#[kani::unwind(6)]
fn exact_ideal_characterisation() {
    let cell = bounded(8);
    let rule = bounded(2);
    let form = bounded(2);
    let sem = semantic();
    let v = violations(cell, 8, rule, 4, form, 4, 0, sem);
    let expected = cell == 0 && rule == 0 && form == 0 && sem != Some(false);
    kani::cover!(expected, "exact-ideal case reachable");
    kani::cover!(!expected, "non-ideal case reachable");
    kani::cover!(form > 0, "form issue in map and count reachable");
    // The consistency premise of the characterisation: the
    // helper's derived fields agree, so the `validate` gate
    // inside `exact_ideal` passes on every execution here.
    assert!(v.validate().is_ok());
    assert!(v.exact_ideal() == expected);
    assert!(v.rule_violation_count() == rule);
    assert!(v.form_violation_count() == form);
    assert!(v.form_issue_count == form);
}

/// Fixed-core invariants of `score_violations` on bounded
/// symbolic inputs: verdict passthrough, penalty >= 0,
/// relative score in [0, 1], full grade 1.0 iff exact ideal
/// (non-ideal capped at `NON_IDEAL_CAP`), exact ideal penalty
/// 0, and the closeness key's verdict/integer components.
#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn score_violations_invariants() {
    let cells_total = 1 + bounded(7);
    let cell = bounded(8);
    kani::assume(cell <= cells_total);
    let form = bounded(2);
    let form_denominator = 1 + bounded(3);
    let contentful = bounded(4);
    let v = violations_form_map_only(
        cell,
        cells_total,
        form,
        form_denominator,
        contentful,
        semantic(),
    );
    let profile = profile();
    let verdict = if kani::any() { 1.0 } else { 0.0 };
    // Premise of the unwrap: consistent counts under the
    // current contract, form map sum == form count == `form`.
    assert!(v.validate().is_ok());
    assert!(v.form_violation_count() == form && v.form_issue_count == form);
    let scored = score_violations(verdict, &v, &profile).unwrap();

    kani::cover!(scored.exact_ideal, "exact-ideal scoring reachable");
    kani::cover!(!scored.exact_ideal, "non-ideal scoring reachable");
    kani::cover!(
        verdict == 1.0 && !scored.exact_ideal,
        "verdict/exact mismatch reachable"
    );
    // The single-entry form map must actually carry issues
    // in some executions (and none in others), or the
    // consistent-map helper silently degenerates to the old
    // form-free shape.
    kani::cover!(form > 0, "form issue in map reachable");
    kani::cover!(form == 0, "form-clean reachable");
    assert!(scored.verdict == verdict);
    assert!(scored.exact_ideal == v.exact_ideal());
    assert!(scored.penalty >= 0.0);
    assert!(scored.relative_score >= 0.0 && scored.relative_score <= 1.0);
    assert!((scored.relative_score == 1.0) == scored.exact_ideal);
    if scored.exact_ideal {
        assert!(scored.penalty == 0.0);
    } else {
        assert!(scored.relative_score <= NON_IDEAL_CAP);
    }
    // Closeness key: verdict first (fixed), then the profile's
    // integer components in the profile's order.
    let form_component = if profile.count_form {
        -(form as i64)
    } else {
        0
    };
    assert!(scored.closeness_key.0 == verdict);
    assert!(scored.closeness_key.3 == form_component);
    match profile.ordering {
        Ordering::CellFirst => {
            assert!(scored.closeness_key.1 == (cells_total - cell) as i64);
            assert!(scored.closeness_key.2 == contentful as i64);
        }
        Ordering::RuleFirst => {
            assert!(scored.closeness_key.1 == contentful as i64);
            assert!(scored.closeness_key.2 == (cells_total - cell) as i64);
        }
    }
}

/// Monotonicity, bounded: with totals, other violations, and
/// profile fixed, more cell mismatches never raise the relative
/// score and never lower the penalty. Totals/form/semantic
/// context is concrete and `validate` is stubbed (see
/// `validate_stub`) to keep two scoring calls in one harness
/// within memory; the profile and both mismatch counts are
/// fully symbolic.
#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
#[kani::stub(crate::scoring::ScoringProfile::validate, validate_stub)]
fn score_monotone_in_cell_mismatches() {
    let fewer = bounded(8);
    let more = bounded(8);
    kani::assume(fewer <= more);
    let sem = semantic();
    let profile = profile();

    let a = violations_form_map_only(fewer, 8, 1, 4, 2, sem);
    let b = violations_form_map_only(more, 8, 1, 4, 2, sem);
    // Premise of the unwraps: both sides consistent (the
    // stubbed validate is the profile's, never this one).
    assert!(a.validate().is_ok() && b.validate().is_ok());
    let sa = score_violations(0.0, &a, &profile).unwrap();
    let sb = score_violations(0.0, &b, &profile).unwrap();
    kani::cover!(fewer < more, "strictly-more-mismatches case reachable");
    kani::cover!(fewer == more, "equal-mismatches case reachable");
    // Both sides carry the fixed form issue through the map
    // (sum == count == 1), so neither side is exact-ideal
    // for a form reason, as the module docs state.
    kani::cover!(
        a.form_violation_count() == 1 && b.form_violation_count() == 1,
        "fixed form issue carried by map"
    );
    assert!(sb.penalty >= sa.penalty);
    assert!(sb.relative_score <= sa.relative_score);
    assert!(sa.verdict == 0.0 && sb.verdict == 0.0);
}

/// Same fixed-core invariants with one rule-kind and one
/// form-kind map entry present (so the per-kind penalty terms
/// are exercised), at the cost of a concrete profile and
/// concrete totals; counts and the semantic flag stay symbolic.
#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn score_invariants_with_rule_and_form_entries() {
    let cell = bounded(4);
    let rule = bounded(2);
    let form = bounded(2);
    let v = violations(cell, 4, rule, 4, form, 4, 2, semantic());
    // Concrete per-kind weights (audit 2026-12-20): the map
    // entries below are "symmetry"/"other", so the kind-weight
    // lookup overrides the defaults and that branch is
    // exercised; symbolic kind maps remain uncovered.
    let mut rule_kind_weights = BTreeMap::new();
    rule_kind_weights.insert("symmetry".to_string(), 2.0);
    let mut form_kind_weights = BTreeMap::new();
    form_kind_weights.insert("other".to_string(), 0.5);
    let profile = ScoringProfile {
        name: "kani".into(),
        cell_weight: 1.0,
        rule_weight: 0.5,
        rule_kind_weights,
        form_weight: 0.25,
        form_kind_weights,
        semantic_weight: 2.0,
        count_form: true,
        ordering: Ordering::CellFirst,
        normalize: true,
    };
    let verdict = if kani::any() { 1.0 } else { 0.0 };
    // Premise of the unwrap: consistent counts, both map
    // sums tied to the symbolic counts they carry.
    assert!(v.validate().is_ok());
    assert!(v.rule_violation_count() == rule);
    assert!(v.form_violation_count() == form && v.form_issue_count == form);
    let scored = score_violations(verdict, &v, &profile).unwrap();
    kani::cover!(scored.exact_ideal, "exact-ideal with maps reachable");
    kani::cover!(!scored.exact_ideal, "non-ideal with maps reachable");
    assert!(scored.verdict == verdict);
    assert!(scored.exact_ideal == v.exact_ideal());
    assert!(scored.penalty >= 0.0);
    assert!(scored.relative_score >= 0.0 && scored.relative_score <= 1.0);
    assert!((scored.relative_score == 1.0) == scored.exact_ideal);
    if scored.exact_ideal {
        assert!(scored.penalty == 0.0);
    } else {
        assert!(scored.relative_score <= NON_IDEAL_CAP);
        // Non-ideal here means some counted violation, and every
        // weight in this profile is positive, so penalty > 0.
        assert!(scored.penalty > 0.0);
    }
}

/// Consistency-contract rejection (2026-12-20): each of the
/// eight contradiction shapes below breaks exactly one
/// `Violations::validate` relation while keeping the others
/// consistent, so each `cover!` names the branch it reaches.
/// Every shape is rejected by `validate`, is never
/// `exact_ideal` (even shape 0, whose every exactness field
/// is zero -- the audit forgery case), and is rejected by
/// `score_violations` even at verdict 1.0, so no
/// contradiction can take the full grade. NOT verified:
/// the error branches are reachable here, so CBMC must
/// unwind `validate`'s `format!` messages (and the
/// known-kind scans); tractability is unknown until Kani is
/// re-run, and the checked-add overflow branches are out of
/// bounds by design (see module docs). The same rejection
/// is property-tested in `tests/proptest_scoring.rs`.
#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn inconsistent_violations_rejected() {
    // Consistent base: exact-ideal counts.
    let mut v = Violations {
        cell_mismatches: 0,
        cells_total: 6,
        content_cells_matching: 6,
        rule_violations: BTreeMap::new(),
        rules_total: 2,
        contentful_rules_satisfied: 2,
        form_violations: BTreeMap::new(),
        form_issue_count: 0,
        form_denominator: 2,
        semantic_correct: None,
    };
    let shape = bounded(7);
    match shape {
        // Form map hides behind a zero count.
        0 => {
            v.form_violations.insert("other".to_string(), 2);
        }
        // Form count with no per-kind breakdown.
        1 => v.form_issue_count = 2,
        // Matching + mismatches != cells_total.
        2 => v.content_cells_matching = 5,
        // Contentful rules alone exceed rules_total.
        3 => v.contentful_rules_satisfied = 3,
        // Contentful + rule violations exceed rules_total.
        4 => {
            v.rule_violations.insert("symmetry".to_string(), 1);
        }
        // Unknown form kind (map sum still equals count).
        5 => {
            v.form_violations.insert("bogus_form".to_string(), 1);
            v.form_issue_count = 1;
        }
        // Unknown rule kind (totals still fit).
        6 => {
            v.rule_violations.insert("bogus_rule".to_string(), 1);
            v.contentful_rules_satisfied = 1;
        }
        // Form denominator zero (map and count agree).
        _ => {
            v.form_violations.insert("other".to_string(), 1);
            v.form_issue_count = 1;
            v.form_denominator = 0;
        }
    }
    kani::cover!(shape == 0, "form map behind zero count reachable");
    kani::cover!(shape == 1, "form count without map reachable");
    kani::cover!(shape == 2, "matching mismatch reachable");
    kani::cover!(shape == 3, "contentful over total reachable");
    kani::cover!(shape == 4, "contentful plus rule over total reachable");
    kani::cover!(shape == 5, "unknown form kind reachable");
    kani::cover!(shape == 6, "unknown rule kind reachable");
    kani::cover!(shape == 7, "zero form denominator reachable");
    assert!(v.validate().is_err());
    assert!(!v.exact_ideal());
    // A valid concrete profile, so the rejection below is
    // the violations gate, not the profile gate.
    let profile = ScoringProfile {
        name: "kani".into(),
        cell_weight: 1.0,
        rule_weight: 0.0,
        rule_kind_weights: BTreeMap::new(),
        form_weight: 1.0,
        form_kind_weights: BTreeMap::new(),
        semantic_weight: 0.0,
        count_form: true,
        ordering: Ordering::CellFirst,
        normalize: true,
    };
    assert!(profile.validate().is_ok());
    assert!(score_violations(1.0, &v, &profile).is_err());
}

/// Symbolic string of at most `max_len` characters drawn from
/// `alphabet` (ASCII, so always valid UTF-8).
fn bounded_text(alphabet: &[u8], max_len: u8) -> String {
    let len = bounded(max_len);
    let mut text = String::new();
    for _ in 0..len {
        let i = kani::any::<u8>() as usize % alphabet.len();
        text.push(alphabet[i] as char);
    }
    text
}

/// Parser robustness: `parse_answer_text` never panics on
/// bounded arbitrary answer text (<= 8 chars over an alphabet
/// containing the canonical-format delimiters and colour/symbol
/// letters), for a 2x2 task, with or without an alphabet
/// restriction; the drawing always has the requested shape.
#[kani::proof]
#[kani::unwind(12)]
fn parse_answer_text_no_panic() {
    let text = bounded_text(b"redblu=*,.\n# ", 8);
    let colors = vec!["red".to_string(), "blue".to_string()];
    let alphabet = vec!["*".to_string(), "#".to_string()];
    let restricted: Option<&[String]> = if kani::any() { Some(&alphabet) } else { None };
    kani::cover!(text.is_empty(), "empty answer reachable");
    kani::cover!(!text.is_empty(), "non-empty answer reachable");
    kani::cover!(restricted.is_some(), "restricted alphabet reachable");
    kani::cover!(restricted.is_none(), "unrestricted alphabet reachable");
    let (drawing, _issues) = parse_answer_text(&text, 2, 2, restricted, &colors);
    assert!(drawing.width == 2 && drawing.height == 2);
    assert!(drawing.cells.len() == 2);
    assert!(drawing.cells[0].len() == 2 && drawing.cells[1].len() == 2);
}

/// Parser robustness: profile `from_json` never panics on
/// bounded arbitrary text (<= 10 chars over a JSON-relevant
/// alphabet); it returns `Ok` (a validated profile) or `Err`.
#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn profile_from_json_no_panic() {
    let text = bounded_text(b"{}[]\",:0123456789.eE+-truefalsncel_wight ", 10);
    // "{}" (the default profile) is in range, so Ok is
    // reachable; most strings are Err. Note validate() here
    // runs with check_weight stubbed (same Ok/Err logic).
    let parsed = ScoringProfile::from_json(&text);
    kani::cover!(parsed.is_ok(), "accepted profile reachable");
    kani::cover!(parsed.is_err(), "rejected profile reachable");
    if let Ok(profile) = parsed {
        // Anything it accepts must pass validation.
        assert!(profile.validate().is_ok());
    }
}

/// Parser robustness, structured: a `cell_weight` value slot
/// filled with bounded arbitrary number-ish text (<= 6 chars)
/// never panics; accepted profiles validate (so negative or
/// non-finite weights are rejected, never scored).
#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn profile_from_json_weight_slot_no_panic() {
    let value = bounded_text(b"0123456789.eE+-infNaN} ", 6);
    let text = format!("{{\"cell_weight\":{value}}}");
    let parsed = ScoringProfile::from_json(&text);
    kani::cover!(parsed.is_ok(), "accepted weight reachable");
    kani::cover!(parsed.is_err(), "rejected weight reachable");
    if let Ok(profile) = parsed {
        // validate() runs with check_weight stubbed (same
        // Ok/Err logic); the direct finite/non-negative
        // assertion below does not rely on the stub.
        assert!(profile.validate().is_ok());
        assert!(profile.cell_weight.is_finite() && profile.cell_weight >= 0.0);
    }
}

/// Rule-weight fallback (2026-12-20): a present rule entry
/// whose kind has no per-kind override (`count`) is charged
/// exactly `rule_weight`, while a kind with an override
/// (`symmetry`) is charged the override. Counts (<= 2 each)
/// and both weights (from the finite valid set) are symbolic;
/// unnormalised, so the penalty arithmetic is exact in f64
/// and asserted with equality. NOT verified (Kani absent);
/// the same branch is regression-tested with exact counts in
/// `scoring.rs`.
#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn rule_weight_fallback_on_present_entry() {
    let count_n = bounded(2);
    let sym_n = bounded(2);
    let rule_weight = weight();
    let override_weight = weight();
    let mut rule_violations = BTreeMap::new();
    rule_violations.insert("count".to_string(), count_n);
    rule_violations.insert("symmetry".to_string(), sym_n);
    let v = Violations {
        cell_mismatches: 0,
        cells_total: 10,
        content_cells_matching: 10,
        rule_violations,
        rules_total: 4,
        contentful_rules_satisfied: 4 - count_n - sym_n,
        form_violations: BTreeMap::new(),
        form_issue_count: 0,
        form_denominator: 1,
        semantic_correct: None,
    };
    let mut rule_kind_weights = BTreeMap::new();
    rule_kind_weights.insert("symmetry".to_string(), override_weight);
    let profile = ScoringProfile {
        name: "kani".into(),
        cell_weight: 0.0,
        rule_weight,
        rule_kind_weights,
        form_weight: 0.0,
        form_kind_weights: BTreeMap::new(),
        semantic_weight: 0.0,
        count_form: true,
        ordering: Ordering::CellFirst,
        normalize: false,
    };
    assert!(v.validate().is_ok());
    assert!(profile.validate().is_ok());
    let scored = score_violations(0.0, &v, &profile).unwrap();
    // The fallback entry actually carries violations at a
    // positive default weight in some executions, and the
    // override entry in others, or the equality below could
    // hold vacuously at zero.
    kani::cover!(
        count_n > 0 && rule_weight > 0.0,
        "fallback entry charged rule_weight reachable"
    );
    kani::cover!(
        sym_n > 0 && override_weight > 0.0,
        "override entry charged override reachable"
    );
    kani::cover!(
        count_n > 0 && sym_n > 0,
        "fallback and override entries together reachable"
    );
    assert!(scored.penalty == rule_weight * count_n as f64 + override_weight * sym_n as f64);
    assert!(scored.exact_ideal == (count_n == 0 && sym_n == 0));
}

/// Checked-add overflow rejection (2026-12-20): the four
/// overflow branches of `Violations::validate`, concrete at
/// `usize::MAX` (the bounded symbolic generators cannot
/// reach them), each breaking one relation. Every shape is
/// rejected by `validate`, is never `exact_ideal`, and is
/// rejected by `score_violations` at verdict 1.0. NOT
/// verified: like `inconsistent_violations_rejected`, CBMC
/// must unwind `validate`'s `format!` error messages, and
/// tractability is unknown until Kani is re-run. The same
/// four shapes are regression-tested in `scoring.rs`.
#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn overflow_violations_rejected() {
    let mut v = Violations {
        cell_mismatches: 0,
        cells_total: 6,
        content_cells_matching: 6,
        rule_violations: BTreeMap::new(),
        rules_total: 2,
        contentful_rules_satisfied: 2,
        form_violations: BTreeMap::new(),
        form_issue_count: 0,
        form_denominator: 2,
        semantic_correct: None,
    };
    let shape = bounded(3);
    match shape {
        // Form-map sum overflows (MAX + 1).
        0 => {
            v.form_violations.insert("other".to_string(), usize::MAX);
            v.form_violations.insert("colour".to_string(), 1);
            v.form_issue_count = usize::MAX;
        }
        // Rule-map sum overflows (MAX + 1).
        1 => {
            v.rule_violations.insert("symmetry".to_string(), usize::MAX);
            v.rule_violations.insert("count".to_string(), 1);
            v.rules_total = usize::MAX;
            v.contentful_rules_satisfied = 0;
        }
        // Matching + mismatches overflows (MAX + 1).
        2 => {
            v.content_cells_matching = usize::MAX;
            v.cell_mismatches = 1;
            v.cells_total = usize::MAX;
        }
        // Contentful + rule violations overflows (MAX + 1).
        _ => {
            v.contentful_rules_satisfied = usize::MAX;
            v.rule_violations.insert("symmetry".to_string(), 1);
            v.rules_total = usize::MAX;
        }
    }
    kani::cover!(shape == 0, "form map sum overflow reachable");
    kani::cover!(shape == 1, "rule map sum overflow reachable");
    kani::cover!(shape == 2, "matching plus mismatches overflow reachable");
    kani::cover!(shape == 3, "contentful plus rule overflow reachable");
    assert!(v.validate().is_err());
    assert!(!v.exact_ideal());
    let profile = ScoringProfile {
        name: "kani".into(),
        cell_weight: 1.0,
        rule_weight: 0.0,
        rule_kind_weights: BTreeMap::new(),
        form_weight: 1.0,
        form_kind_weights: BTreeMap::new(),
        semantic_weight: 0.0,
        count_form: true,
        ordering: Ordering::CellFirst,
        normalize: true,
    };
    assert!(profile.validate().is_ok());
    assert!(score_violations(1.0, &v, &profile).is_err());
}

/// Huge consistent counts saturate, never wrap (2026-12-20):
/// matching / form counts above `i64::MAX` (symbolic choice
/// of 2^63 or `usize::MAX`) keep the exact ideal exact at
/// full grade, saturate the i64 closeness components at
/// `i64::MAX` / `-i64::MAX` instead of wrapping negative /
/// positive, and cap an overflowing penalty at `f64::MAX`
/// instead of `inf`. NOT verified: Kani was absent, and
/// CBMC bit-blasting `f64::MAX`-scale arithmetic may not be
/// tractable. Regression-tested in `scoring.rs`.
#[kani::proof]
#[kani::unwind(16)]
#[kani::stub(crate::scoring::check_weight, check_weight_stub)]
fn huge_consistent_counts_saturate() {
    let huge = if kani::any() {
        (i64::MAX as usize) + 1
    } else {
        usize::MAX
    };
    kani::cover!(huge == (i64::MAX as usize) + 1, "count at 2^63 reachable");
    kani::cover!(huge == usize::MAX, "count at usize::MAX reachable");
    let profile = ScoringProfile {
        name: "kani".into(),
        cell_weight: 1.0,
        rule_weight: 0.0,
        rule_kind_weights: BTreeMap::new(),
        form_weight: 0.0,
        form_kind_weights: BTreeMap::new(),
        semantic_weight: 0.0,
        count_form: true,
        ordering: Ordering::CellFirst,
        normalize: true,
    };
    // Exact ideal at huge matching: still exact, full grade,
    // closeness saturated (not wrapped negative).
    let ideal = Violations {
        cell_mismatches: 0,
        cells_total: huge,
        content_cells_matching: huge,
        rule_violations: BTreeMap::new(),
        rules_total: 0,
        contentful_rules_satisfied: 0,
        form_violations: BTreeMap::new(),
        form_issue_count: 0,
        form_denominator: 1,
        semantic_correct: None,
    };
    assert!(ideal.validate().is_ok());
    assert!(ideal.exact_ideal());
    let scored = score_violations(1.0, &ideal, &profile).unwrap();
    assert!(scored.exact_ideal && scored.relative_score == 1.0);
    assert!(scored.closeness_key.1 == i64::MAX);
    // Huge form count under a huge finite weight: closeness
    // saturated most-negative, penalty capped finite.
    let mut form_violations = BTreeMap::new();
    form_violations.insert("other".to_string(), huge);
    let flawed = Violations {
        form_violations,
        form_issue_count: huge,
        ..ideal
    };
    let heavy = ScoringProfile {
        form_weight: 1e308,
        normalize: false,
        ..profile
    };
    assert!(flawed.validate().is_ok());
    let scored = score_violations(0.0, &flawed, &heavy).unwrap();
    assert!(!scored.exact_ideal);
    assert!(scored.closeness_key.3 == -i64::MAX);
    assert!(scored.penalty == f64::MAX);
    assert!(scored.relative_score >= 0.0 && scored.relative_score <= NON_IDEAL_CAP);
}
