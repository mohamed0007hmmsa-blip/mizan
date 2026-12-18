//! Bounded model checking harnesses for Kani/CBMC.
//!
//! This module is compiled only under `cfg(kani)` (see `lib.rs`);
//! normal builds, tests, and clippy never see it. Run with:
//!
//! ```text
//! cargo kani -p engine-verify -Z stubbing
//! ```
//!
//! (`-Z stubbing` enables the one stub below: `check_weight`'s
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
//! proven. The four scoring harnesses below ARE verified. Within those bounds the inputs are
//! fully symbolic: Kani checks every combination, not samples.
//!
//! Map note: the two float harnesses use empty rule/form
//! violation maps (BTreeMap insert/iterate/drop in CBMC made
//! them exceed a 600 s timeout); rule/form map counts are
//! covered by `exact_ideal_characterisation` and by
//! `score_invariants_with_rule_and_form_entries`, where the
//! profile and totals are concrete so the maps stay tractable.
//!
//! Float note: the scoring harnesses do exercise the `f64`
//! penalty / relative-score arithmetic (CBMC bit-blasts it);
//! weights and rates are bounded as above, so this says nothing
//! about unbounded magnitudes, NaN/infinite weights (rejected by
//! `ScoringProfile::validate` before scoring), or counts beyond
//! the stated bounds.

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
/// `content_cells_matching = cells_total - cell_mismatches` and
/// `form_issue_count` equals the form-map count.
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

/// Violations with empty rule/form maps (see module docs):
/// form issues are carried by `form_issue_count` only, which is
/// what `exact_ideal` and the closeness key read; the per-kind
/// penalty terms are then zero.
fn violations_no_maps(
    cell_mismatches: usize,
    cells_total: usize,
    form_count: usize,
    form_denominator: usize,
    contentful_rules_satisfied: usize,
    semantic_correct: Option<bool>,
) -> Violations {
    Violations {
        cell_mismatches,
        cells_total,
        content_cells_matching: cells_total - cell_mismatches,
        rule_violations: BTreeMap::new(),
        rules_total: 4,
        contentful_rules_satisfied,
        form_violations: BTreeMap::new(),
        form_issue_count: form_count,
        form_denominator,
        semantic_correct,
    }
}

/// `exact_ideal` is exactly: no cell mismatch, no rule
/// violation, no form issue, not semantically wrong.
#[kani::proof]
#[kani::unwind(6)]
fn exact_ideal_characterisation() {
    let cell = bounded(8);
    let rule = bounded(2);
    let form = bounded(2);
    let sem = semantic();
    let v = violations(cell, 8, rule, 4, form, 4, 0, sem);
    let expected = cell == 0 && rule == 0 && form == 0 && sem != Some(false);
    assert!(v.exact_ideal() == expected);
    assert!(v.rule_violation_count() == rule);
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
    let v = violations_no_maps(
        cell,
        cells_total,
        form,
        form_denominator,
        contentful,
        semantic(),
    );
    let profile = profile();
    let verdict = if kani::any() { 1.0 } else { 0.0 };
    let scored = score_violations(verdict, &v, &profile).unwrap();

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

    let a = violations_no_maps(fewer, 8, 1, 4, 2, sem);
    let b = violations_no_maps(more, 8, 1, 4, 2, sem);
    let sa = score_violations(0.0, &a, &profile).unwrap();
    let sb = score_violations(0.0, &b, &profile).unwrap();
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
    let profile = ScoringProfile {
        name: "kani".into(),
        cell_weight: 1.0,
        rule_weight: 0.5,
        rule_kind_weights: BTreeMap::new(),
        form_weight: 0.25,
        form_kind_weights: BTreeMap::new(),
        semantic_weight: 2.0,
        count_form: true,
        ordering: Ordering::CellFirst,
        normalize: true,
    };
    let verdict = if kani::any() { 1.0 } else { 0.0 };
    let scored = score_violations(verdict, &v, &profile).unwrap();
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
    if let Ok(profile) = ScoringProfile::from_json(&text) {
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
    if let Ok(profile) = ScoringProfile::from_json(&text) {
        assert!(profile.validate().is_ok());
        assert!(profile.cell_weight.is_finite() && profile.cell_weight >= 0.0);
    }
}
